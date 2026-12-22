#!/usr/bin/env python3
"""
Personal Assistant: 100% rule-based. NO AI, NO API key, NO internet, NO pip install.
Sirf Python ki standard library use hoti hai.

Run:   python personal_assistant.py          (chat window / GUI)
       python personal_assistant.py --cli    (terminal mode)
Data:  assistant_data.json (isi folder mein; notes, todos, reminders sab yahin save hota hai)
"""
import ast, csv, difflib, json, math, operator, os, platform, queue, random, re
import secrets, shutil, string, subprocess, sys, threading, time, webbrowser
from datetime import datetime, timedelta
from urllib.parse import quote_plus

BASE = os.path.dirname(os.path.abspath(__file__))
DATA_FILE = os.environ.get("ASSISTANT_DATA", os.path.join(BASE, "assistant_data.json"))

DEFAULT = {"name": "Mantu", "facts": {}, "notes": [], "todos": [],
           "reminders": [], "taught": {"hello": "Namaste! Kaise help karu?"}}

# ----------------------------------------------------------------- storage
class Store:
    def __init__(self):
        self.lock = threading.RLock()
        self.d = json.loads(json.dumps(DEFAULT))
        if os.path.exists(DATA_FILE):
            try:
                with open(DATA_FILE, encoding="utf-8") as f:
                    self.d.update(json.load(f))
            except Exception:
                pass

    def save(self):
        with self.lock:
            with open(DATA_FILE, "w", encoding="utf-8") as f:
                json.dump(self.d, f, indent=2, ensure_ascii=False)

# ----------------------------------------------------------------- helpers
def now_str():
    return datetime.now().strftime("%d %b %Y, %I:%M %p")

def norm_q(s):
    s = re.sub(r"[?!.,]+", " ", s.lower())
    return re.sub(r"\s+", " ", s).strip()

def fmt(x):
    if isinstance(x, float) and abs(x - round(x)) < 1e-9:
        x = int(round(x))
    if isinstance(x, int):
        return str(x)
    return f"{x:.6f}".rstrip("0").rstrip(".")

# --- safe calculator (no eval) ---
OPS = {ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul,
       ast.Div: operator.truediv, ast.Pow: operator.pow, ast.Mod: operator.mod,
       ast.FloorDiv: operator.floordiv, ast.USub: operator.neg, ast.UAdd: operator.pos}
FUNCS = {"sqrt": math.sqrt, "sin": math.sin, "cos": math.cos, "tan": math.tan,
         "log": math.log, "log10": math.log10, "abs": abs, "round": round,
         "factorial": math.factorial, "floor": math.floor, "ceil": math.ceil}
CONSTS = {"pi": math.pi, "e": math.e}

def safe_eval(expr):
    def ev(n):
        if isinstance(n, ast.Expression):
            return ev(n.body)
        if isinstance(n, ast.Constant) and isinstance(n.value, (int, float)):
            return n.value
        if isinstance(n, ast.BinOp) and type(n.op) in OPS:
            l, r = ev(n.left), ev(n.right)
            if isinstance(n.op, ast.Pow) and abs(r) > 1000:
                raise ValueError("power bahut bada")
            return OPS[type(n.op)](l, r)
        if isinstance(n, ast.UnaryOp) and type(n.op) in OPS:
            return OPS[type(n.op)](ev(n.operand))
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in FUNCS:
            return FUNCS[n.func.id](*[ev(a) for a in n.args])
        if isinstance(n, ast.Name) and n.id in CONSTS:
            return CONSTS[n.id]
        raise ValueError("unsupported")
    return ev(ast.parse(expr, mode="eval"))

def to_expr(s):
    s = s.lower().replace(",", "")
    m = re.search(r"(\d+(?:\.\d+)?)\s*(?:%|percent)\s*of\s*(\d+(?:\.\d+)?)", s)
    if m:
        return f"{m.group(1)}/100*{m.group(2)}"
    for a, b in [(r"\bplus\b", "+"), (r"\bminus\b", "-"),
                 (r"\b(?:times|multiplied by|into)\b", "*"),
                 (r"\b(?:divided by|by)\b", "/"), (r"\bmod(?:ulo)?\b", "%"),
                 (r"\b(?:to the power of|power)\b", "**"),
                 (r"×", "*"), (r"÷", "/"), (r"\^", "**")]:
        s = re.sub(a, b, s)
    s = re.sub(r"(?<=[\d)])\s*x\s*(?=[\d(])", "*", s)
    s = re.sub(r"\b(?:hai|kya|equals?|is|what|the|of)\b", "", s)
    return s.strip()

# --- unit converter ---
LEN = {"mm": .001, "cm": .01, "m": 1, "meter": 1, "metre": 1, "km": 1000, "inch": .0254, "in": .0254,
       "ft": .3048, "feet": .3048, "foot": .3048, "yard": .9144, "yd": .9144, "mile": 1609.344, "mi": 1609.344}
MASS = {"mg": .001, "g": 1, "gram": 1, "kg": 1000, "lb": 453.592, "pound": 453.592, "oz": 28.3495, "ton": 1e6}
VOL = {"ml": .001, "l": 1, "liter": 1, "litre": 1, "gallon": 3.78541, "cup": .24}
DATA = {"b": 1, "kb": 1024, "mb": 1024 ** 2, "gb": 1024 ** 3, "tb": 1024 ** 4}
TIME = {"sec": 1, "second": 1, "min": 60, "minute": 60, "hr": 3600, "hour": 3600, "day": 86400}
TEMP = {"c": "c", "celsius": "c", "f": "f", "fahrenheit": "f", "k": "k", "kelvin": "k"}
TABLES = (LEN, MASS, VOL, DATA, TIME)

def unit_name(u):
    u = u.lower()
    known = set(TEMP).union(*[set(t) for t in TABLES])
    if u not in known and u.endswith("s"):
        u = u[:-1]
    return u

def convert(v, a, b):
    a, b = unit_name(a), unit_name(b)
    if a in TEMP and b in TEMP:
        a, b = TEMP[a], TEMP[b]
        c = v if a == "c" else (v - 32) * 5 / 9 if a == "f" else v - 273.15
        return c if b == "c" else c * 9 / 5 + 32 if b == "f" else c + 273.15
    for t in TABLES:
        if a in t and b in t:
            return v * t[a] / t[b]
    return None

# --- time parsing for reminders/timers ---
REL = re.compile(r"(?:\bin\s+|\bafter\s+)?(\d+(?:\.\d+)?)\s*(seconds?|secs?|minutes?|mins?|hours?|hrs?|ghant[ae]|din|days?)\b"
                 r"(?:\s*(?:baad|bad|later|mein|me|after))?", re.I)
ABS = re.compile(r"(\bat\s+)?\b(\d{1,2})(?::(\d{2}))?\s*(am|pm|baje)?\b", re.I)
UNIT = {"s": 1, "m": 60, "h": 3600, "g": 3600, "d": 86400}

def parse_when(text):
    now = datetime.now()
    rel = list(REL.finditer(text))
    if rel:
        secs = sum(float(m.group(1)) * UNIT[m.group(2)[0].lower()] for m in rel)
        return now + timedelta(seconds=secs), REL.sub(" ", text)
    for m in ABS.finditer(text):
        at, h, mi, suf = m.group(1), int(m.group(2)), m.group(3), (m.group(4) or "").lower()
        if not (at or mi or suf):
            continue
        mi = int(mi) if mi else 0
        if mi > 59 or h > 23:
            continue
        if suf == "pm":
            h = h % 12 + 12
        elif suf == "am":
            h = h % 12
        target = now.replace(hour=h, minute=mi, second=0, microsecond=0)
        rest = text[:m.start()] + " " + text[m.end():]
        if re.search(r"\b(tomorrow|kal)\b", rest, re.I):
            rest = re.sub(r"\b(tomorrow|kal)\b", " ", rest, flags=re.I)
            target += timedelta(days=1)
        elif target <= now:
            if not suf and h < 12 and target + timedelta(hours=12) > now:
                target += timedelta(hours=12)
            else:
                target += timedelta(days=1)
        return target, rest
    return None, text

def parse_date(s):
    s = s.strip()
    for f in ("%d-%m-%Y", "%d/%m/%Y", "%Y-%m-%d", "%d %B %Y", "%d %b %Y", "%d-%m-%y"):
        try:
            return datetime.strptime(s, f)
        except ValueError:
            pass
    return None

# --- text-to-speech using the OS's built-in voice (no library, no AI, offline) ---
def speak(text):
    clean = re.sub(r"[^\w\s.,:%/+\-]", " ", text)
    clean = re.sub(r"\s+", " ", clean).strip()[:300]
    if not clean:
        return

    def run():
        try:
            if sys.platform.startswith("win"):
                ps = ("Add-Type -AssemblyName System.Speech; "
                      "$s = New-Object System.Speech.Synthesis.SpeechSynthesizer; "
                      "$s.Speak([Console]::In.ReadToEnd())")
                subprocess.run(["powershell", "-NoProfile", "-Command", ps], input=clean,
                               text=True, creationflags=0x08000000, timeout=60)
            elif sys.platform == "darwin":
                subprocess.run(["say", clean], timeout=60)
            else:
                for cmd in ("espeak-ng", "espeak", "spd-say"):
                    if shutil.which(cmd):
                        subprocess.run([cmd, clean], timeout=60)
                        break
        except Exception:
            pass
    threading.Thread(target=run, daemon=True).start()

# ----------------------------------------------------------------- content
HELP = """📚 Main ye sab kar sakta hoon (offline, bina AI ke):

📝 Notes:     note: kal viva hai | notes | note delete 2 | search note viva
✅ To-do:     todo add DSA padhna | todos | done 1 | todo delete 1 | clear done
⏰ Reminder:  remind me to drink water in 10 minutes | remind me to call at 6:30 pm
              reminders | cancel reminder 1   (reminder ke liye program chalu rehna chahiye)
⏱️ Timer:     timer 5 minutes | stopwatch start | stopwatch stop
🧮 Calculator: calc 25*4+10 | 20% of 500 | 5 plus 3 | sqrt(144)
🔁 Converter: 10 km to miles | 100 c to f | 2 gb to mb | 5 kg to lb
🧠 Yaad rakhna: remember my favourite color is blue | my favourite color kya hai | call me Mantu
📅 Date/Time: time | date | days until 25-12-2026
🛠️ Tools:     password 16 | dice | coin | random 1 100 | reverse hello | palindrome madam
💻 System:    system info | find file report
🌐 Web:       open youtube | google python tutorial | youtube lofi   (browser kholta hai)
🎓 Seekhna:   teach: tera favourite khana = pizza | forget tera favourite khana
              import python_knowledge.csv   (file se hazaaron sawal-jawab ek saath)
😄 Fun:       joke | quote | fact
🔊 Voice:     voice on | voice off | bolo hello   (bot jawab bolkar sunata hai)
              bolkar likhne ke liye: Windows par Win+H, Mac par Fn Fn dabao
Chat window mein: clear | exit"""

JOKES = ["Programmers dark mode kyun use karte hain? Kyunki light se bugs aate hain.",
         "Mere code mein 0 errors the... kyunki maine usse run hi nahi kiya.",
         "There are 10 types of people: jo binary samajhte hain aur jo nahi.",
         "SQL query bar mein gayi, do tables dekhe, boli: 'Can I join you?'",
         "Semicolon bhoolna: compiler ka favourite khel."]
QUOTES = ["Chhote chhote steps roz lo, bade sapne apne aap paas aa jaate hain.",
          "Code likhna seekhna hai to code likho. Sirf dekhne se tairna nahi aata.",
          "Galti karna bug nahi, seekhne ka hissa hai. Bas same galti baar baar mat karo.",
          "Consistency talent ko bhi hara deti hai.",
          "Aaj ka 1% behtar hona, saal bhar mein 37 guna behtar bana deta hai."]
FACTS = ["Python mein indexing 0 se shuru hoti hai, isliye list[0] pehla element hota hai.",
         "Pehla computer bug ek asli patanga (moth) tha, jo 1947 mein Harvard Mark II mein mila.",
         "Git ko Linus Torvalds ne 2005 mein banaya tha.",
         "Binary mein sirf 0 aur 1 hote hain, aur computer sab kuch inhi se samajhta hai.",
         "Tip: roz 25 minute focus + 5 minute break (Pomodoro) se padhai zyada hoti hai."]
SITES = {"youtube": "https://www.youtube.com", "google": "https://www.google.com",
         "github": "https://github.com", "gmail": "https://mail.google.com",
         "whatsapp": "https://web.whatsapp.com", "linkedin": "https://www.linkedin.com",
         "leetcode": "https://leetcode.com", "geeksforgeeks": "https://www.geeksforgeeks.org",
         "stackoverflow": "https://stackoverflow.com", "maps": "https://maps.google.com"}

SMALL = [
    (r"\b(hello|hi|hii|hey|hlo|namaste|hola)\b", 5, ["Namaste {name}! 😊 Kya madad karu?", "Hey {name}! Bolo, kya karna hai?"]),
    (r"how are you|kaise ho|kya haal|kaisa hai", 8, ["Main badhiya hoon! Aap batao {name}?", "Ekdam mast, aapka kaam batao."]),
    (r"thank|shukriya|dhanyavaad|dhanyawad", 8, ["Koi baat nahi {name}! 😊", "Anytime! Aur kuch?"]),
    (r"who are you|tum kaun|aap kaun|your name|tera naam|tumhara naam", 8,
     ["Main {name} ka personal assistant hoon. Bina AI ke, sirf rules aur Python se bana hoon! 'help' likho."]),
    (r"what can you do|kya kar sakte|kya kar sakta|kya karte ho", 8, [HELP]),
    (r"good morning|suprabhat", 5, ["Good morning {name}! ☀️ Aaj ka plan 'todos' se dekh lo."]),
    (r"good night|shubh ratri", 5, ["Good night {name}! 🌙 Kal milte hain."]),
    (r"\b(bye|alvida|tata)\b", 5, ["Bye {name}! Phir milenge 👋"]),
]
COMMANDS = ["note", "notes", "todo", "todos", "task", "remind", "reminder", "reminders", "timer",
            "stopwatch", "calc", "convert", "time", "date", "password", "dice", "coin", "random",
            "joke", "quote", "fact", "open", "google", "youtube", "system", "find", "reverse",
            "palindrome", "teach", "forget", "remember", "help", "cancel", "done"]

# ----------------------------------------------------------------- brain
class Assistant:
    def __init__(self, store, notify):
        self.s, self.notify = store, notify
        self.pending, self.sw, self.voice = None, None, False
        R = lambda p, f: (re.compile(p, re.I), f)
        self.rules = [
            R(r"^(?:help|madad|commands|\?)$", lambda m, t: HELP),
            R(r"^(?:teach|seekho|sikho)\s*[:\-]?\s*(.+?)\s*(?:=>|->|=)\s*(.+)$", self.h_teach),
            R(r"^(?:forget|bhool ja(?:o)?)\s+(.+)$", self.h_forget),
            R(r"^import\s+(.+\.(?:csv|json|txt))$", self.h_import),
            R(r"^voice\s+(on|off)$", self.h_voice),
            R(r"^(?:bolo|say|speak)\s+(.+)$", self.h_say),
            # notes
            R(r"^(?:(?:delete|remove|hatao)\s+note\s+(\d+)|note\s+(?:delete|remove)\s+(\d+))$", self.h_note_del),
            R(r"^(?:search|find|dhundo)\s+notes?\s+(.+)$", self.h_note_search),
            R(r"^(?:show |meri |my |saare )?notes?(?: dikhao| list| show)?$", self.h_notes),
            R(r"^(?:note|add note|note add|note likho|likho)\b\s*[:\-]?\s*(.+)$", self.h_note_add),
            # todos
            R(r"^(?:(?:todo|task)\s+add\s+(.+)|add\s+(?:todo|task)\s+(.+)|todo\s*[:\-]\s*(.+))$", self.h_todo_add),
            R(r"^(?:(?:show |meri |my )?(?:todos?|tasks?|to-do(?: list)?)(?: list| dikhao| show)?)$", self.h_todos),
            R(r"^(?:done|complete|ho gaya)\s+(?:todo\s+|task\s+)?(\d+)$", self.h_todo_done),
            R(r"^(?:todo|task)\s+(?:delete|remove)\s+(\d+)$", self.h_todo_del),
            R(r"^clear\s+(?:done|completed)$", self.h_todo_clear),
            # reminders / timers
            R(r"^(?:show |my |meri )?reminders?(?: list| dikhao)?$", self.h_reminders),
            R(r"^cancel reminder\s+(\d+)$", self.h_rem_cancel),
            R(r"^timer\b", self.h_remind),
            R(r"\b(?:remind|reminder|yaad dila\w*|alarm)\b", self.h_remind),
            R(r"^stopwatch\s+(start|stop)$", self.h_stopwatch),
            # memory
            R(r"^(?:my name is|call me|mera naam)\s+(.+?)(?:\s+hai)?$", self.h_setname),
            R(r"^(?:remember|yaad rakh(?:o)?)(?: that)?\s+(?:my |mera |meri )?(.+?)\s+(?:is|hai)\s+(.+)$", self.h_remember),
            R(r"^(?:what(?:'s|s| is) my|mera|meri)\s+(.+?)(?:\s+kya hai|\s+batao|\s*\?)?$", self.h_recall),
            # math / convert
            R(r"^(?:calc(?:ulate)?|solve|hisab|kitna(?: hota hai)?)\b\s*:?\s*(.+)$", lambda m, t: self.h_calc(m, t, True)),
            R(r"^(?:(?=.*[\+\-\*/%\^×÷x])[\d\s\.\+\-\*/%\^\(\)x×÷]+"
              r"|\d+(?:\.\d+)?\s*(?:%|percent)\s*of\s*\d+(?:\.\d+)?"
              r"|\d+(?:\.\d+)?\s*(?:plus|minus|times|into|divided by|multiplied by|mod|power)\s*.+"
              r"|(?:sqrt|sin|cos|tan|log10|log|factorial|abs)\(.*\))$", lambda m, t: self.h_calc(m, t, False)),
            R(r"^(?:convert\s+)?(-?\d+(?:\.\d+)?)\s*([a-z°]+)\s+(?:to|in|se|into)\s+([a-z°]+)$", self.h_convert),
            # date & time
            R(r"(?:days?\s+(?:until|left|to|till)|kitne din(?: bache| baaki)?)\s+(.+)$", self.h_days_until),
            R(r"^(?:(?:what(?:'s| is) )?(?:the )?time(?: now)?|samay|time kya hai|abhi time kya hai|time batao|kitne baje(?: hain| hai)?)\??$",
              lambda m, t: "🕒 " + datetime.now().strftime("%I:%M:%S %p")),
            R(r"^(?:(?:what(?:'s| is) )?(?:the |today(?:'s)? )?date(?: today)?|aaj ki date|aaj kya date hai|date batao|today|day|aaj kaun sa din hai)\??$",
              lambda m, t: "📅 " + datetime.now().strftime("%A, %d %B %Y")),
            # tools
            R(r"^(?:generate )?(?:password|pass)(?:\s+(\d+))?$", self.h_password),
            R(r"^(?:roll )?(?:dice|pasa)$", lambda m, t: f"🎲 {random.randint(1, 6)}"),
            R(r"^(?:flip |toss )?(?:coin|sikka)$|^toss$", lambda m, t: "🪙 " + random.choice(["Heads (chit)", "Tails (pat)"])),
            R(r"^random(?: number)?\s+(\d+)\s+(?:to\s+)?(\d+)$", self.h_random),
            R(r"^(?:joke|chutkula|mazak)\b", lambda m, t: "😄 " + random.choice(JOKES)),
            R(r"^(?:quote|motivat\w*|suvichar)\b", lambda m, t: "💡 " + random.choice(QUOTES)),
            R(r"^(?:fact|tip)$", lambda m, t: "🧠 " + random.choice(FACTS)),
            R(r"^(reverse|upper|lower|title|count words|palindrome)\s+(.+)$", self.h_text),
            # system
            R(r"^(?:system|sys|pc|laptop)(?: info)?$", self.h_system),
            R(r"^(?:find|search|dhundo)\s+file\s+(.+)$", self.h_findfile),
            # web
            R(r"^(?:youtube|yt|play)\s+(.+)$", lambda m, t: self.web("https://www.youtube.com/results?search_query=" + quote_plus(m.group(1)), "YouTube")),
            R(r"^(?:google|search(?: google)?(?: for)?)\s+(.+)$", lambda m, t: self.web("https://www.google.com/search?q=" + quote_plus(m.group(1)), "Google")),
            R(r"^(?:open|kholo|khol)\s+(.+)$", self.h_open),
        ]
        self.started = False

    @property
    def d(self):
        return self.s.d

    def start(self):
        if not self.started:
            self.started = True
            threading.Thread(target=self._watch, daemon=True).start()

    def _watch(self):
        while True:
            time.sleep(1)
            now, fired = datetime.now(), []
            with self.s.lock:
                for r in self.d["reminders"]:
                    if not r["done"] and datetime.fromisoformat(r["when"]) <= now:
                        r["done"] = True
                        fired.append(r["text"])
                if fired:
                    self.s.save()
            for t in fired:
                self.notify("⏰ Reminder: " + t)
                if self.voice:
                    speak("Reminder. " + t)

    # ------------------------------------------------------------ main entry
    def respond(self, text):
        reply = self._respond(text)
        if self.voice and not reply.startswith(("📚", "🔊")):
            speak(reply)
        return reply

    def _respond(self, text):
        t = text.strip()
        if not t:
            return "Kuch likho to sahi 🙂"
        reply = self.route(t)
        if self.pending:
            q, self.pending = self.pending, None
            if reply is None:
                if norm_q(t) in ("skip", "cancel", "nahi", "no"):
                    return "Theek hai, skip kar diya."
                with self.s.lock:
                    self.d["taught"][q] = t
                    self.s.save()
                return "Seekh liya! ✅ Ab ye sawaal puchoge to yehi jawab dunga."
        if reply is not None:
            return reply
        return self.fallback(t)

    def route(self, t):
        for pat, fn in self.rules:
            m = pat.search(t)
            if m:
                r = fn(m, t)
                if r is not None:
                    return r
        return None

    STOP = {"kya", "hai", "hota", "hoti", "hote", "ka", "ki", "ke", "me", "mein", "se", "ko", "ye", "yeh",
            "aur", "tum", "mujhe", "batao", "bataiye", "what", "is", "the", "a", "an", "of", "in", "to",
            "kaise", "kaun", "kisne", "kyun", "ho", "hain", "bhi", "hi", "ek", "do", "explain", "define"}

    def overlap_match(self, q):
        qw = {w for w in q.split() if w not in self.STOP}
        best, score = None, 0.0
        if not qw:
            return None, 0.0
        for k in self.d["taught"]:
            kw = {w for w in k.split() if w not in self.STOP}
            if not kw:
                continue
            sc = len(qw & kw) / len(qw | kw)
            if sc > score:
                best, score = k, sc
        return (best, score) if score >= 0.5 else (None, 0.0)

    def fallback(self, t):
        q = norm_q(t)
        taught = self.d["taught"]
        hit = difflib.get_close_matches(q, taught.keys(), n=1, cutoff=0.75)
        if hit:
            return taught[hit[0]]
        best, score = self.overlap_match(q)
        if best:
            return taught[best]
        words = q.split()
        if len(words) <= 8:
            for pat, maxw, resp in SMALL:
                if len(words) <= maxw and re.search(pat, q):
                    return random.choice(resp).format(name=self.d["name"])
        first = words[0] if words else ""
        if len(first) >= 4 and first not in COMMANDS:
            c = difflib.get_close_matches(first, COMMANDS, n=1, cutoff=0.78)
            if c:
                return f"Kya aapka matlab '{c[0]}' tha? 'help' likho sab commands ke liye."
        self.pending = q
        return ("Hmm, ye mujhe nahi pata 🤔 Sahi jawab likh do, main yaad rakh lunga "
                "(ya 'skip' likho).")

    # ------------------------------------------------------------ teaching
    def h_teach(self, m, t):
        q, a = norm_q(m.group(1)), m.group(2).strip()
        with self.s.lock:
            self.d["taught"][q] = a
            self.s.save()
        return f"Seekh liya! ✅ '{q}' → {a}"

    def h_voice(self, m, t):
        self.voice = m.group(1).lower() == "on"
        return ("🔊 Voice ON: ab main jawab bolkar bhi sunaunga." if self.voice
                else "🔇 Voice OFF.")

    def h_say(self, m, t):
        speak(m.group(1))
        return "🔊 " + m.group(1)

    def h_import(self, m, t):
        path = m.group(1).strip().strip('"')
        if not os.path.isabs(path):
            path = os.path.join(BASE, path)
        if not os.path.exists(path):
            return "File nahi mili. Usse personal_assistant.py ke folder mein rakho."
        try:
            with open(path, encoding="utf-8") as f:
                if path.endswith(".json"):
                    data = json.load(f)
                    pairs = list(data.items()) if isinstance(data, dict) else [(x["q"], x["a"]) for x in data]
                else:
                    pairs = [(r[0], r[1]) for r in csv.reader(f) if len(r) >= 2]
        except Exception:
            return "File padh nahi paya. Format check karo: har line mein sawal,jawab"
        with self.s.lock:
            for q, a in pairs:
                self.d["taught"][norm_q(q)] = a.strip()
            self.s.save()
        return f"📥 {len(pairs)} sawal-jawab seekh liye!"

    def h_forget(self, m, t):
        q = norm_q(m.group(1))
        hit = difflib.get_close_matches(q, self.d["taught"].keys(), n=1, cutoff=0.8)
        if not hit:
            return None
        with self.s.lock:
            del self.d["taught"][hit[0]]
            self.s.save()
        return f"Bhool gaya: '{hit[0]}' 🗑️"

    # ------------------------------------------------------------ notes
    def h_note_add(self, m, t):
        with self.s.lock:
            self.d["notes"].append({"text": m.group(1).strip(), "at": now_str()})
            self.s.save()
            n = len(self.d["notes"])
        return f"📝 Note #{n} save ho gaya."

    def h_notes(self, m, t):
        n = self.d["notes"]
        if not n:
            return "Abhi koi note nahi hai. 'note: ...' likhkar banao."
        return "📝 Tumhare notes:\n" + "\n".join(f"{i}. {x['text']}   ({x['at']})" for i, x in enumerate(n, 1))

    def h_note_del(self, m, t):
        i = int(next(g for g in m.groups() if g))
        with self.s.lock:
            if 1 <= i <= len(self.d["notes"]):
                x = self.d["notes"].pop(i - 1)
                self.s.save()
                return f"🗑️ Note delete: {x['text']}"
        return "Is number ka note nahi mila."

    def h_note_search(self, m, t):
        k = m.group(1).lower()
        res = [f"{i}. {x['text']}" for i, x in enumerate(self.d["notes"], 1) if k in x["text"].lower()]
        return ("🔎 Mile:\n" + "\n".join(res)) if res else "Kuch nahi mila."

    # ------------------------------------------------------------ todos
    def h_todo_add(self, m, t):
        txt = next(g for g in m.groups() if g).strip()
        with self.s.lock:
            self.d["todos"].append({"text": txt, "done": False})
            self.s.save()
            n = len(self.d["todos"])
        return f"✅ Task #{n} add ho gaya: {txt}"

    def h_todos(self, m, t):
        td = self.d["todos"]
        if not td:
            return "To-do list khaali hai. 'todo add ...' se task daalo."
        done = sum(x["done"] for x in td)
        lines = [f"{i}. [{'x' if x['done'] else ' '}] {x['text']}" for i, x in enumerate(td, 1)]
        return f"✅ To-do ({done}/{len(td)} complete):\n" + "\n".join(lines)

    def h_todo_done(self, m, t):
        i = int(m.group(1))
        with self.s.lock:
            if 1 <= i <= len(self.d["todos"]):
                self.d["todos"][i - 1]["done"] = True
                self.s.save()
                return f"🎉 Shabash! Task #{i} complete."
        return "Is number ka task nahi mila."

    def h_todo_del(self, m, t):
        i = int(m.group(1))
        with self.s.lock:
            if 1 <= i <= len(self.d["todos"]):
                x = self.d["todos"].pop(i - 1)
                self.s.save()
                return f"🗑️ Task delete: {x['text']}"
        return "Is number ka task nahi mila."

    def h_todo_clear(self, m, t):
        with self.s.lock:
            before = len(self.d["todos"])
            self.d["todos"] = [x for x in self.d["todos"] if not x["done"]]
            self.s.save()
        return f"🧹 {before - len(self.d['todos'])} completed task hata diye."

    # ------------------------------------------------------------ reminders
    def h_remind(self, m, t):
        when, rest = parse_when(t)
        is_timer = t.lower().startswith("timer")
        if not when:
            return ("Time samajh nahi aaya. Aise likho: 'remind me to drink water in 10 minutes' "
                    "ya 'remind me to call at 6:30 pm'.")
        for _ in range(2):
            rest = re.sub(r"^\s*(?:please\s+)?(?:remind me(?: to| about)?|set (?:a )?(?:reminder|timer|alarm)(?: to| for)?|timer|reminder|mujhe|mujhko)\s*", "", rest, flags=re.I)
            rest = re.sub(r"\s*(?:yaad dila(?:o|na| do)?|yaad dilana)\s*$", "", rest, flags=re.I)
            rest = re.sub(r"^\s*(?:par|pe|ko|ki|to|about|for)\s+", "", rest, flags=re.I)
        rest = re.sub(r"\s+", " ", rest).strip(" ,.:-")
        text = rest or ("Timer khatam! ⏱️" if is_timer else "Reminder!")
        with self.s.lock:
            self.d["reminders"].append({"when": when.isoformat(), "text": text, "done": False})
            self.s.save()
        return f"⏰ Done! {when.strftime('%d %b, %I:%M:%S %p')} par yaad dilaunga: {text}"

    def pending_reminders(self):
        return sorted([r for r in self.d["reminders"] if not r["done"]], key=lambda r: r["when"])

    def h_reminders(self, m, t):
        p = self.pending_reminders()
        if not p:
            return "Koi pending reminder nahi hai."
        return "⏰ Pending reminders:\n" + "\n".join(
            f"{i}. {datetime.fromisoformat(r['when']).strftime('%d %b, %I:%M %p')} → {r['text']}"
            for i, r in enumerate(p, 1))

    def h_rem_cancel(self, m, t):
        i, p = int(m.group(1)), self.pending_reminders()
        if not 1 <= i <= len(p):
            return "Is number ka reminder nahi mila."
        with self.s.lock:
            self.d["reminders"].remove(p[i - 1])
            self.s.save()
        return "🗑️ Reminder cancel ho gaya."

    def h_stopwatch(self, m, t):
        if m.group(1).lower() == "start":
            self.sw = time.time()
            return "⏱️ Stopwatch shuru!"
        if self.sw is None:
            return "Pehle 'stopwatch start' likho."
        e, self.sw = int(time.time() - self.sw), None
        return f"⏱️ Time: {e // 3600:02d}:{e % 3600 // 60:02d}:{e % 60:02d}"

    # ------------------------------------------------------------ memory facts
    def h_setname(self, m, t):
        name = m.group(1).strip().title()
        with self.s.lock:
            self.d["name"] = name
            self.s.save()
        return f"Theek hai, ab main aapko {name} bulaunga 😊"

    def h_remember(self, m, t):
        k, v = norm_q(m.group(1)), m.group(2).strip()
        with self.s.lock:
            self.d["facts"][k] = v
            self.s.save()
        return f"🧠 Yaad rakh liya: {k} = {v}"

    def h_recall(self, m, t):
        k = norm_q(m.group(1))
        if k in ("name", "naam"):
            return f"Aapka naam {self.d['name']} hai."
        facts = self.d["facts"]
        hit = difflib.get_close_matches(k, facts.keys(), n=1, cutoff=0.7)
        if hit:
            return f"{hit[0]}: {facts[hit[0]]}"
        return None

    # ------------------------------------------------------------ math & units
    def h_calc(self, m, t, kw):
        src = m.group(1) if kw else t
        try:
            r = safe_eval(to_expr(src))
            return f"🧮 = {fmt(r)}"
        except ZeroDivisionError:
            return "Zero se divide nahi kar sakte 😅"
        except Exception:
            return "Ye calculate nahi ho paya. Aise likho: calc 25*4+10" if kw else None

    def h_convert(self, m, t):
        r = convert(float(m.group(1)), m.group(2), m.group(3))
        if r is None:
            return None
        return f"🔁 {m.group(1)} {m.group(2)} = {fmt(r)} {m.group(3)}"

    def h_days_until(self, m, t):
        d = parse_date(m.group(1))
        if not d:
            return "Date aise likho: 25-12-2026"
        n = (d.date() - datetime.now().date()).days
        if n > 0:
            return f"📆 {n} din baaki hain."
        return "📆 Wo date aaj hi hai!" if n == 0 else f"📆 Wo date {-n} din pehle thi."

    # ------------------------------------------------------------ tools
    def h_password(self, m, t):
        n = max(8, min(int(m.group(1) or 14), 64))
        chars = string.ascii_letters + string.digits + "!@#$%&*?"
        while True:
            p = "".join(secrets.choice(chars) for _ in range(n))
            if any(c.islower() for c in p) and any(c.isupper() for c in p) and any(c.isdigit() for c in p):
                return f"🔐 {p}"

    def h_random(self, m, t):
        a, b = sorted((int(m.group(1)), int(m.group(2))))
        return f"🎯 {random.randint(a, b)}"

    def h_text(self, m, t):
        op, s = m.group(1).lower(), m.group(2)
        if op == "reverse":
            return s[::-1]
        if op == "upper":
            return s.upper()
        if op == "lower":
            return s.lower()
        if op == "title":
            return s.title()
        if op == "count words":
            return f"{len(s.split())} words, {len(s)} characters"
        c = re.sub(r"[^a-z0-9]", "", s.lower())
        return "✅ Palindrome hai!" if c and c == c[::-1] else "❌ Palindrome nahi hai."

    def h_system(self, m, t):
        du = shutil.disk_usage(os.path.expanduser("~"))
        return (f"💻 OS: {platform.system()} {platform.release()}\n"
                f"Machine: {platform.machine()} | CPU cores: {os.cpu_count()}\n"
                f"Python: {platform.python_version()}\n"
                f"Disk: {du.free // 2**30} GB free / {du.total // 2**30} GB")

    def h_findfile(self, m, t):
        key, found, start = m.group(1).lower().strip(), [], time.time()
        for root, dirs, files in os.walk(os.path.expanduser("~")):
            dirs[:] = [d for d in dirs if not d.startswith(".")]
            for f in files:
                if key in f.lower():
                    found.append(os.path.join(root, f))
            if len(found) >= 15 or time.time() - start > 6:
                break
        return ("📂 Mili files:\n" + "\n".join(found)) if found else "Kuch nahi mila (home folder mein 6 second tak dhunda)."

    # ------------------------------------------------------------ web / apps
    def web(self, url, name):
        try:
            webbrowser.open(url)
            return f"🌐 {name} browser mein khol diya."
        except Exception:
            return "Browser nahi khul paya."

    def h_open(self, m, t):
        target = m.group(1).strip().lower()
        if target in SITES:
            return self.web(SITES[target], target.title())
        if "." in target and " " not in target:
            return self.web(target if target.startswith("http") else "https://" + target, target)
        try:
            if sys.platform.startswith("win"):
                apps = {"notepad": "notepad", "calculator": "calc", "calc": "calc",
                        "paint": "mspaint", "cmd": "cmd", "explorer": "explorer"}
                os.startfile(apps.get(target, target))
            elif sys.platform == "darwin":
                subprocess.Popen(["open", "-a", target])
            else:
                subprocess.Popen([target])
            return f"🖥️ {target} khol diya."
        except Exception:
            return f"'{target}' nahi khol paya."

# ----------------------------------------------------------------- interfaces
def run_cli(bot):
    try:
        sys.stdout.reconfigure(encoding="utf-8")
    except Exception:
        pass
    bot.notify = lambda m: print("\n" + m + "\nYou: ", end="", flush=True)
    bot.start()
    print(f"Namaste {bot.d['name']}! 'help' likho commands ke liye, 'exit' se band karo.")
    while True:
        try:
            q = input("You: ").strip()
        except (EOFError, KeyboardInterrupt):
            break
        if q.lower() in ("exit", "quit", "bye"):
            print("Bot: Bye! 👋")
            break
        print("Bot:", bot.respond(q), "\n")

def run_gui(bot):
    import tkinter as tk
    BG, PANEL, FG, ACC, USER = "#11151c", "#1a2030", "#e6e9ef", "#4cc2ff", "#2b6cff"
    q = queue.Queue()
    bot.notify = lambda m: q.put(m)
    root = tk.Tk()
    root.title("Personal Assistant (No AI)")
    root.geometry("760x680")
    root.configure(bg=BG)

    tk.Label(root, text="🤖 Personal Assistant", bg=BG, fg=ACC, font=("Segoe UI", 16, "bold")).pack(pady=(10, 0))
    tk.Label(root, text="100% rule-based • bina AI, API ya internet ke", bg=BG, fg="#8a93a6", font=("Segoe UI", 9)).pack()

    log = tk.Text(root, bg=PANEL, fg=FG, wrap="word", bd=0, padx=14, pady=10,
                  font=("Segoe UI", 11), state="disabled", spacing3=2)
    log.pack(fill="both", expand=True, padx=12, pady=10)
    log.tag_config("bot", foreground=FG)
    log.tag_config("user", foreground="#9ec5ff", justify="right")
    log.tag_config("meta", foreground="#667085", font=("Segoe UI", 8))
    log.tag_config("alert", foreground="#ffd166", font=("Segoe UI", 11, "bold"))

    def add(who, text):
        log.config(state="normal")
        stamp = datetime.now().strftime("%H:%M")
        log.insert("end", f"{'You' if who == 'user' else 'Bot'} · {stamp}\n", ("meta", "user" if who == "user" else "bot"))
        log.insert("end", text + "\n\n", (who,))
        log.config(state="disabled")
        log.see("end")

    hist, hi = [], [0]

    def send_text(text):
        text = text.strip()
        if not text:
            return
        hist.append(text)
        hi[0] = len(hist)
        if text.lower() in ("clear", "cls"):
            log.config(state="normal"); log.delete("1.0", "end"); log.config(state="disabled")
            return
        add("user", text)
        if text.lower() in ("exit", "quit"):
            add("bot", "Bye! 👋")
            root.after(700, root.destroy)
            return
        add("bot", bot.respond(text))

    def send(_=None):
        send_text(entry.get())
        entry.delete(0, "end")

    def up(_):
        if hist and hi[0] > 0:
            hi[0] -= 1
            entry.delete(0, "end"); entry.insert(0, hist[hi[0]])

    def down(_):
        entry.delete(0, "end")
        if hi[0] < len(hist) - 1:
            hi[0] += 1
            entry.insert(0, hist[hi[0]])
        else:
            hi[0] = len(hist)

    def poll():
        while not q.empty():
            add("alert", q.get())
            root.bell()
            root.deiconify(); root.lift()
        root.after(500, poll)

    quick = tk.Frame(root, bg=BG)
    quick.pack(fill="x", padx=12)
    for label, cmd in [("Notes", "notes"), ("To-do", "todos"), ("Reminders", "reminders"),
                       ("Time", "time"), ("Joke", "joke"), ("Help", "help")]:
        tk.Button(quick, text=label, command=lambda c=cmd: send_text(c), bg=PANEL, fg=FG, bd=0,
                  activebackground=ACC, padx=10, pady=4, cursor="hand2").pack(side="left", padx=3)

    tk.Button(quick, text="🔊 Voice", command=lambda: send_text("voice off" if bot.voice else "voice on"),
              bg=PANEL, fg=FG, bd=0, activebackground=ACC, padx=10, pady=4, cursor="hand2").pack(side="left", padx=3)

    row = tk.Frame(root, bg=BG)
    row.pack(fill="x", padx=12, pady=12)
    entry = tk.Entry(row, bg=PANEL, fg=FG, insertbackground=FG, bd=0, font=("Segoe UI", 12))
    entry.pack(side="left", fill="x", expand=True, ipady=8, padx=(0, 8))
    tk.Button(row, text="Send", command=send, bg=USER, fg="white", bd=0, padx=18, pady=6,
              font=("Segoe UI", 10, "bold"), cursor="hand2").pack(side="right")
    entry.bind("<Return>", send)
    entry.bind("<Up>", up)
    entry.bind("<Down>", down)
    entry.focus()

    add("bot", f"Namaste {bot.d['name']}! 😊 'help' likho ya neeche ke buttons dabao.")
    bot.start()
    poll()
    root.mainloop()

def main():
    bot = Assistant(Store(), print)
    if "--cli" in sys.argv:
        return run_cli(bot)
    try:
        import tkinter  # noqa: F401
    except ImportError:
        print("Tkinter nahi mila, terminal mode chal raha hai.")
        return run_cli(bot)
    run_gui(bot)

if __name__ == "__main__":
    main()