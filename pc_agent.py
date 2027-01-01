# -*- coding: utf-8 -*-
"""A2R PC — برنامج صغير على الكمبيوتر (ويندوز) علشان تطبيق A2R Home يتحكم فيه من الموبايل.

- بيظهر شباك فيه عنوان الكمبيوتر + كود ربط من 6 أرقام.
- الموبايل بيلاقيه لوحده على نفس الشبكة (UDP 47801) ويكلّمه على HTTP 47800.
- أي أمر لازم يكون معاه التوكن اللي اتاخد بالكود. 5 أكواد غلط = قفل دقيقة.
- بيقبل بس أجهزة من الشبكة الداخلية (192.168.x / 10.x / 172.16-31.x).
- الملفات اللي جاية من الموبايل بتتحفظ في Downloads\\A2R.
- v1.4: استهلاك النت لكل كارت شبكة في اليوم + المواقع (كاش DNS + تاريخ كروم/إيدج) لشاشة «استهلاك الأجهزة».
- v2.0: شكل جديد (PySide6) + ابعت أي ملف للموبايل بالسحب والإفلات أو «اختار ملف» (الصادر — A2R Home بيسحبه
  على واي فاي البيت) + الكود بيظهر مرة واحدة بس (بعد أول ربط بيستخبى، و«اربط موبايل جديد» بيفتحه) + التشغيل مع ويندوز
  بيتفعّل لوحده أول مرة.
- نقل Link: الكمبيوتر بيظهر في رادار A2R Link (موبايلات البيت) — استقبال وإرسال ملفات وفولدرات كاملة بطلب واحد وقبول واحد
  (شباك قبول/رفض جنب الساعة + «اقبل دايمًا من الجهاز ده»)، إلغاء من الطرفين، وكمّل من مكانه. الصادر لـ A2R Home زي ما هو.
- ملفات التلفونات (تاب رابع، PF1): الكمبيوتر يتصفح ملفات أي تلفون عليه Home (47812) أو Link (47810) بعد موافقة
  من التلفون أول مرة (التوكن محفوظ في pf.json)، وينسخ منها لـ Downloads\\A2R بيكمل من مكانه لو اتقطع.
- التحديث ما بيتحمّلش أوتوماتيك: يظهر إن فيه تحديث، ويتحمّل في فولدر التنزيلات بس لما يدوس «تحميل التحديث» زي باقي التطبيقات، ولا يُثبَّت إلا بالضغط على «ثبّت التحديث».

مكتبات: stdlib + mss + PySide6 (بيتجمعوا جوه الـ exe؛ صورة الشاشة بتتصغّر وتتحفظ JPEG بـ QtGui نفسه، من غير Pillow) + vgamepad اختياري لدراع اللعب.
- دراع لعب (A2R PAD): الموبايل بيبعت حالة أزرار بلايستيشن UDP 47820 بتوكن الربط نفسه،
  والكمبيوتر بيعرّف دراع Xbox افتراضي (ViGEmBus) تشوفه بيس — لحد أربعة لعيبة (أربع
  موبايلات) في نفس الوقت كل واحد دراع لوحده وخانة لاعب 1-4، واهتزاز اللعبة بيرجع
  لموبايل صاحب كل دراع، وping لقياس التأخير. ملف تثبيت تعريف ViGEmBus الرسمي 1.22.0
  مضمّن جوه الـexe وبيتثبت لوحده أول مرة لو مش موجود (موافقة ويندوز مرة واحدة)،
  ولو التثبيت فشل باقي البرنامج شغال عادي.
- ماوس وكيبورد من الموبايل على نفس UDP 47820 ونفس التوكن (padmouse/padkey/padtext):
  تحريك مؤشر وكليك وسكرول ومفاتيح وكتابة نص بـ SendInput — LAN وتوكن صحيح بس.
"""
import base64
import errno
import io
import ipaddress
import json
import mimetypes
import os
import queue
import re
import secrets
import shutil
import socket
import subprocess
import sys
import threading
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, urlparse, quote
import urllib.request

VERSION = "2.0.13"  # pc.yml بيكتب رقم البناء الحقيقي هنا (2.0.N) وقت البناء
HTTP_PORT = 47800
UDP_PORT = 47801
PAD_PORT = 47820  # دراع اللعب (A2R PAD): حالة الأزرار UDP
IS_WIN = sys.platform == "win32"
# حد حجم الملف 1 تيرا (كان 4 جيجا وبيقطع أي ملف أكبر فورًا بـ bad_size من غير ما يقول ليه —
# أيزو 8.43 جيجا اترفض عند 0 بايت). الحد الحقيقي عمليًا هو مساحة القرص، ودي بتتفحص قبل النقل
# ولو مش كفاية الرد بيبقى disk_full بسبب واضح. البايتات بتتكتب حتت حتت، مش في الرام.
MAX_UPLOAD = 1024 * 1024 * 1024 * 1024  # 1 تيرا

# ---------------------------------------------------------------- منطق صافي (عليه اختبارات)


def is_lan(ip):
    """بنقبل بس الشبكة الداخلية + الجهاز نفسه (ونرفض العنوان غير المحدد 0.0.0.0 / ::)."""
    try:
        a = ipaddress.ip_address(ip.split("%")[0])
        if a.version == 6 and a.ipv4_mapped:
            a = a.ipv4_mapped
        if a.is_unspecified:
            return False
        return a.is_private or a.is_loopback or a.is_link_local
    except ValueError:
        return False


_BAD = re.compile(r'[<>:"/\\|?*\x00-\x1f]')
_RESERVED = {"CON", "PRN", "AUX", "NUL"} | {"COM%d" % i for i in range(1, 10)} | {"LPT%d" % i for i in range(1, 10)}


def safe_name(name):
    """اسم ملف آمن على ويندوز (من غير مسارات)."""
    name = (name or "").replace("\\", "/").split("/")[-1]
    name = _BAD.sub("_", name).strip(" .")
    if not name:
        name = "file"
    stem = name.split(".")[0].upper()
    if stem in _RESERVED:
        name = "_" + name
    if len(name) > 180:  # نقص من الاسم مش من الامتداد (كان ممكن يطير .iso)
        stem2, ext = os.path.splitext(name)
        name = stem2[:180 - len(ext)] + ext if 0 < len(ext) < 20 else name[:180]
    return name


def unique_path(folder, name):
    """لو الاسم موجود: name (1).ext ، name (2).ext ..."""
    p = os.path.join(folder, name)
    if not os.path.exists(p) and not os.path.exists(p + ".part"):
        return p
    stem, ext = os.path.splitext(name)
    i = 1
    while True:
        p = os.path.join(folder, "%s (%d)%s" % (stem, i, ext))
        if not os.path.exists(p) and not os.path.exists(p + ".part"):
            return p
        i += 1


def free_space(path):
    """المساحة الفاضية على قرص فولدر الحفظ. None = معرفناش (ساعتها منمنعش النقل)."""
    p = os.path.abspath(path or ".")
    while not os.path.exists(p):
        parent = os.path.dirname(p)
        if parent == p:
            break
        p = parent
    try:
        return shutil.disk_usage(p).free
    except OSError:
        return None


def disk_full_body(need, path):
    """لو اللي فاضل من الملف مش هيكفيه القرص: جسم رد صادق بسبب واضح، وإلا None.
    need = البايتات اللي لسه هتتكتب فعلًا (بعد خصم اللي وصل قبل كده في الاستكمال)."""
    free = free_space(path)
    if free is None or need <= free:
        return None
    return {"error": "disk_full", "need": int(need), "free": int(free),
            "why": "مفيش مساحة كفاية على الكمبيوتر: محتاج %s والفاضي %s — فضّي مساحة وجرّب تاني"
                   % (fmt_size(need), fmt_size(free))}


def tune_data_socket(sock):
    """بفرات كبيرة + من غير تأخير Nagle على اتصال نقل الملفات."""
    try:
        sock.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 1024 * 1024)
        sock.setsockopt(socket.SOL_SOCKET, socket.SO_SNDBUF, 1024 * 1024)
        sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
    except OSError:
        pass


def write_error_body(e):
    """خطأ كتابة أثناء الاستقبال → (كود، جسم) بسبب يفهمه اللي بيبعت، مش save_failed صامتة."""
    if getattr(e, "errno", None) == errno.ENOSPC:
        return 507, {"error": "disk_full",
                     "why": "القرص اتملى أثناء النقل — فضّي مساحة وجرّب تاني (اللي وصل محفوظ وهيكمل من مكانه في نقل Link)"}
    if getattr(e, "errno", None) == errno.EFBIG:
        return 507, {"error": "file_too_large_for_disk",
                     "why": "القرص اللي بيتحفظ عليه مبيقبلش ملفات بالحجم ده (غالبًا FAT32 وحدّه 4 جيجا) — انقل فولدر الحفظ لقرص NTFS"}
    return 500, {"error": "save_failed", "why": "الكمبيوتر مقدرش يحفظ الملف: %s" % str(e)[:160]}


def inside(base, path):
    """المسار جوه فولدر المستخدم؟ (علشان محدش يقرا ملفات النظام)"""
    try:
        b = os.path.realpath(base)
        p = os.path.realpath(path)
        return os.path.commonpath([os.path.normcase(b), os.path.normcase(p)]) == os.path.normcase(b)
    except ValueError:
        return False


class Pairing:
    """كود الربط + القفل بعد 5 محاولات غلط."""

    def __init__(self, tokens=None, now=time.time, max_bad=5, lock_s=60):
        self.now = now
        self.max_bad = max_bad
        self.lock_s = lock_s
        self.tokens = dict(tokens or {})  # token -> اسم الجهاز
        self.bad = 0
        self.locked_until = 0.0
        self.open_until = 0.0  # v2.0: بعد أول ربط الكود بيتقفل إلا لو دوست «اربط موبايل جديد»
        self.lock = threading.Lock()
        self.new_code()

    def new_code(self):
        self.code = "%06d" % secrets.randbelow(1000000)
        return self.code

    def locked(self):
        return self.now() < self.locked_until

    def is_open(self):
        """الربط مفتوح؟ لو مفيش ولا موبايل مربوط: آه دايمًا. غير كده: بس بعد «اربط موبايل جديد» (10 دقايق)."""
        return not self.tokens or self.now() < self.open_until

    def open_new(self, seconds=600):
        with self.lock:
            self.open_until = self.now() + seconds
            self.bad = 0
            self.new_code()

    def close_new(self):
        with self.lock:
            self.open_until = 0.0

    def rename(self, token, name):
        """A2R Home بيبعت اسم الموبايل (مثلاً vivo V2529) — نحدّث الاسم اللي ظاهر في الشباك. بيرجع True لو اتغير."""
        name = re.sub(r"[\x00-\x1f]", "", str(name or "")).strip()[:60]
        if not name:
            return False
        with self.lock:
            if token in self.tokens and self.tokens[token] != name:
                self.tokens[token] = name
                return True
        return False

    def forget(self, token):
        with self.lock:
            self.tokens.pop(token, None)

    def pair(self, code, device):
        """بيرجع (token, error)"""
        with self.lock:
            if self.locked():
                return None, "locked:%d" % int(self.locked_until - self.now() + 1)
            if self.tokens and self.now() >= self.open_until:
                return None, "pair_closed"
            if not secrets.compare_digest(str(code).strip(), self.code):
                self.bad += 1
                if self.bad >= self.max_bad:
                    self.bad = 0
                    self.locked_until = self.now() + self.lock_s
                    self.new_code()
                    return None, "locked:%d" % self.lock_s
                return None, "bad_code"
            self.bad = 0
            t = secrets.token_hex(24)
            self.tokens[t] = (device or "phone")[:60]
            self.new_code()  # كل ربط بكود جديد
            self.open_until = 0.0  # v2.0: الكود بيستخبى بعد الربط
            return t, None

    def ok(self, token):
        if not token:
            return False
        with self.lock:
            return any(secrets.compare_digest(token, t) for t in self.tokens)

    def forget_all(self):
        with self.lock:
            self.tokens.clear()


class PadPair:
    """ربط A2R PAD من غير كود: الموبايل يطلب، والكمبيوتر يوافق مرة واحدة بس
    من شباك فيه اسم الموبايل، وبعدها نفس الموبايل (بهوية ثابتة محفوظة عنده)
    بياخد توكنه لوحده كل مرة من غير كود ولا موافقة تاني. شبكة داخلية بس،
    والتوكن نفسه بتاع الربط العادي وبيتلغي من «الغي ربطه» زي أي موبايل."""
    lock = threading.Lock()
    data = None          # {"approved": {device_id: {"token":..., "name":...}}}
    pending = {}         # device_id -> {"name","ip","state","at","until"}
    asks = queue.Queue()  # طلبات جديدة للشباك
    ASK_S = 120          # الموافقة بتستنى دقيقتين وبعدها رفض لوحدها
    REJECT_COOL_S = 60   # بعد الرفض ما يطلبش تاني قبل دقيقة

    @classmethod
    def _file(cls):
        return os.path.join(APP_DIR, "pad_pair.json")

    @classmethod
    def load(cls):
        if cls.data is None:
            try:
                with open(cls._file(), "r", encoding="utf-8") as f:
                    d = json.load(f)
            except Exception:
                d = {}
            if not isinstance(d, dict) or not isinstance(d.get("approved"), dict):
                d = {"approved": {}}
            cls.data = d
        return cls.data

    @classmethod
    def save(cls):
        try:
            os.makedirs(APP_DIR, exist_ok=True)
            tmp = cls._file() + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(cls.data, f, ensure_ascii=False)
            os.replace(tmp, cls._file())
        except Exception:
            pass

    @staticmethod
    def clean_id(v):
        v = str(v or "").strip()
        return v if re.fullmatch(r"[A-Za-z0-9_-]{8,64}", v) else ""

    @staticmethod
    def clean_name(v):
        n = re.sub(r"[\x00-\x1f]", "", str(v or "")).strip()[:60]
        return n or "موبايل A2R PAD"

    @classmethod
    def request(cls, dev_id, name, ip, now=None, ask=True):
        """بيرجع (state, token): approved+توكن / asking / rejected / bad_id"""
        now = time.time() if now is None else now
        dev_id = cls.clean_id(dev_id)
        if not dev_id:
            return "bad_id", None
        name = cls.clean_name(name)
        with cls.lock:
            ap = cls.load()["approved"].get(dev_id)
            if ap and State.pairing is not None and ap.get("token") in State.pairing.tokens:
                if ap.get("name") != name:
                    ap["name"] = name
                    cls.save()
                return "approved", ap["token"]
            p = cls.pending.get(dev_id)
            if p and p["state"] == "asking":
                # الطلب يفضل مستني مهما طال — الموبايل بيجدّد طلبه كل شويه
                p["name"], p["ip"], p["until"] = name, ip, now + cls.ASK_S
                return "asking", None
            if p and p["state"] == "rejected" and now - p["at"] < cls.REJECT_COOL_S:
                return "rejected", None
            if not ask:
                return "asking", None  # إعادة وصل سريعة: المعتمد بس، من غير طلب موافقة جديد
            cls.pending[dev_id] = {"name": name, "ip": ip, "state": "asking",
                                   "at": now, "until": now + cls.ASK_S}
            cls.asks.put(dev_id)
        log("طلب ربط دراع من «%s» (%s) — مستني موافقتك على الكمبيوتر" % (name, ip))
        State.show_req = True  # الشباك يطلع قدام، ما يستخباش ورا حاجة
        State.toasts.put(("طلب ربط A2R PAD", "«%s» عايز يتربط كدراع لعب — وافق من الشباك" % name))
        return "asking", None

    @classmethod
    def decide(cls, dev_id, yes, now=None):
        now = time.time() if now is None else now
        with cls.lock:
            p = cls.pending.get(dev_id)
            if not p or p["state"] != "asking":
                return False
            if not yes:
                p["state"], p["at"] = "rejected", now
                log("اترفض ربط دراع «%s»" % p["name"])
                return True
            tok = secrets.token_hex(24)
            State.pairing.tokens[tok] = p["name"]
            cls.load()["approved"][dev_id] = {"token": tok, "name": p["name"]}
            cls.save()
            save_tokens(State.pairing.tokens)
            p["state"], p["at"] = "approved", now
            log("اتربط دراع «%s» ✓ — بعد كده هيتربط لوحده من غير موافقة" % p["name"])
            return True

    @classmethod
    def asking(cls, now=None):
        """أول طلب مستني موافقة (لشباك القبول)؛ ما بيترفضش لوحده أبدًا،
        يفضل ظاهر لحد ما المستخدم يوافق أو يرفض بنفسه."""
        with cls.lock:
            for dev_id, p in list(cls.pending.items()):
                if p["state"] == "asking":
                    return dict(p, id=dev_id)
            return None

    @classmethod
    def asking_count(cls):
        """عدد طلبات الربط المستنية موافقة دلوقتي — كل موبايل طلب لوحده،
        والموافقة على واحد ما تلغيش الباقيين."""
        with cls.lock:
            return sum(1 for p in cls.pending.values() if p["state"] == "asking")

    @classmethod
    def forget_token(cls, tok):
        """«الغي ربطه» من الشباك بيلغي موافقة الدراع كمان، فيطلب موافقة جديدة."""
        with cls.lock:
            ap = cls.load()["approved"]
            gone = [k for k, v in ap.items() if v.get("token") == tok]
            for k in gone:
                ap.pop(k, None)
            if gone:
                cls.save()
            return bool(gone)


DISCOVER_MAGIC = b"A2R-PC?"
SHOW_MAGIC = b"A2R-PC-SHOW"


def discovery_reply(name, port=HTTP_PORT):
    return json.dumps({"a2r": "pc", "name": name, "port": port, "v": VERSION, "caps": "pad",
                       "pad_port": PAD_PORT, "pad_max": PAD_MAX_PLAYERS, "pad_input": True}).encode("utf-8")


def parse_input(d):
    """يتأكد من شكل أمر الماوس/الكيبورد قبل ما يتنفّذ. بيرجع dict نضيف أو يرمي ValueError."""
    if not isinstance(d, dict):
        raise ValueError("not an object")
    t = d.get("t")
    num = lambda k, lo, hi, dv=0: max(lo, min(hi, float(d.get(k, dv))))
    if t == "move":
        return {"t": t, "dx": int(num("dx", -5000, 5000)), "dy": int(num("dy", -5000, 5000))}
    if t == "abs":
        r = {"t": t, "x": num("x", 0, 1), "y": num("y", 0, 1)}
        if d.get("m") is not None:
            r["m"] = int(num("m", 1, 16, 1))  # رقم الشاشة (v1.3)؛ من غيره = الشاشة الأساسية
        return r
    if t in ("click", "down", "up"):
        b = d.get("b", "left")
        if b not in ("left", "right", "middle"):
            raise ValueError("button")
        return {"t": t, "b": b, "n": int(num("n", 1, 3, 1))}
    if t == "scroll":
        return {"t": t, "dy": int(num("dy", -50, 50)), "dx": int(num("dx", -50, 50))}
    if t == "text":
        s = str(d.get("s", ""))[:2000]
        return {"t": t, "s": s}
    if t == "key":
        k = str(d.get("k", "")).lower()
        if len(k) == 1 and not k.isascii() and k.isprintable():
            # حرف عربي (أو أي حرف مش إنجليزي): مالوش زرار VK — بنكتبه كنص يونيكود
            return {"t": "text", "s": k}
        if k not in VK and not (len(k) == 1 and k.isascii() and k.isalnum()):
            raise ValueError("key")
        mods = [m for m in d.get("mods", []) if m in ("ctrl", "alt", "shift", "win")]
        return {"t": t, "k": k, "mods": mods}
    if t in ("keydown", "keyup"):
        # ضغطة/رفعة لوحدها (الموبايل ماسك زرار: ctrl/shift/سهم...) — من غير mods
        k = str(d.get("k", "")).lower()
        if k not in VK and not (len(k) == 1 and k.isascii() and k.isalnum()):
            raise ValueError("key")
        return {"t": t, "k": k}
    if t == "media":
        k = str(d.get("k", ""))
        if k not in MEDIA:
            raise ValueError("media")
        return {"t": t, "k": k}
    raise ValueError("type")


def abs_to_virtual(x, y, mon, vs):
    """نسبة 0..1 جوه شاشة معيّنة → إحداثيات SendInput المطلقة (0..65535) على سطح المكتب الافتراضي كله.
    mon و vs = (left, top, width, height) بالبكسل الحقيقي."""
    ml, mt, mw, mh = mon
    vl, vt, vw, vh = vs
    px = ml + x * (mw - 1)
    py = mt + y * (mh - 1)
    nx = int(round((px - vl) * 65535.0 / max(1, vw - 1)))
    ny = int(round((py - vt) * 65535.0 / max(1, vh - 1)))
    return max(0, min(65535, nx)), max(0, min(65535, ny)), int(round(px)), int(round(py))


def pick_monitor(mons, m=None):
    """mons = قايمة {"i","x","y","w","h","primary"}. m = رقم الشاشة (1..)؛ من غيره = الأساسية."""
    if not mons:
        return None
    if m is not None:
        for d in mons:
            if d["i"] == m:
                return d
    for d in mons:
        if d.get("primary"):
            return d
    return mons[0]


def mons_from_mss(raw):
    """mss.monitors (أول عنصر = كل الشاشات) → قايمة شاشات؛ الأساسية هي اللي عند (0,0)."""
    out = []
    for i, d in enumerate(raw[1:], start=1):
        out.append({"i": i, "x": d["left"], "y": d["top"], "w": d["width"], "h": d["height"],
                    "primary": d["left"] == 0 and d["top"] == 0})
    if out and not any(d["primary"] for d in out):
        out[0]["primary"] = True
    return out


class InputBlocked(Exception):
    """ويندوز رفض الإدخال (شباك أدمن / شاشة القفل / UAC)."""


VK = {
    "enter": 0x0D, "backspace": 0x08, "tab": 0x09, "esc": 0x1B, "space": 0x20, "delete": 0x2E,
    "left": 0x25, "up": 0x26, "right": 0x27, "down": 0x28, "home": 0x24, "end": 0x23,
    "pageup": 0x21, "pagedown": 0x22, "win": 0x5B, "ctrl": 0x11, "alt": 0x12, "shift": 0x10,
    "printscreen": 0x2C, "insert": 0x2D,
    **{"f%d" % i: 0x6F + i for i in range(1, 13)},
}
MEDIA = {"play": 0xB3, "next": 0xB0, "prev": 0xB1, "stop": 0xB2, "volup": 0xAF, "voldown": 0xAE, "mute": 0xAD}
EXTENDED = {0x25, 0x26, 0x27, 0x28, 0x24, 0x23, 0x21, 0x22, 0x2E, 0x2D, 0x5B} | set(MEDIA.values())


def list_dir(path):
    """كل اللي في الفولدر (قراية بس): فولدرات الأول وبعدين ملفات، بالاسم.
    ملف مقفول/رابط بايظ بيظهر باسمه برضه (حجمه 0) بدل ما يختفي بصمت."""
    out = []
    with os.scandir(path) as it:
        for e in it:
            try:
                is_dir = e.is_dir()
            except OSError:
                is_dir = False
            size, mtime = 0, 0
            try:
                st = e.stat(follow_symlinks=False)
                size, mtime = (0 if is_dir else st.st_size), int(st.st_mtime)
            except OSError:
                pass
            out.append({"n": e.name, "d": is_dir, "s": size, "m": mtime})
    out.sort(key=lambda x: (not x["d"], x["n"].lower()))
    return out


def pc_drives():
    """بارتيشنات الكمبيوتر كلها (C: D: …) بالفاضي والكلي — نقطة بداية تصفح الملفات."""
    out = []
    if IS_WIN:
        for ch in "ABCDEFGHIJKLMNOPQRSTUVWXYZ":
            root = ch + ":\\"
            if not os.path.isdir(root):
                continue
            item = {"n": root, "d": True, "s": 0, "m": 0, "drive": True}
            try:
                du = shutil.disk_usage(root)
                item["free"], item["total"] = du.free, du.total
            except OSError:
                pass
            out.append(item)
    else:
        item = {"n": "/", "d": True, "s": 0, "m": 0, "drive": True}
        try:
            du = shutil.disk_usage("/")
            item["free"], item["total"] = du.free, du.total
        except OSError:
            pass
        out.append(item)
    return out


def pc_places():
    """اختصارات الأماكن المعتادة (لو موجودة) — علشان ميلفش في البارتيشنات كل مرة."""
    cand = [("سطح المكتب", os.path.join(HOME, "Desktop")),
            ("المستندات", os.path.join(HOME, "Documents")),
            ("التنزيلات", downloads_dir()),
            ("الصور", os.path.join(HOME, "Pictures")),
            ("الفيديو", os.path.join(HOME, "Videos")),
            ("الموسيقى", os.path.join(HOME, "Music")),
            ("اللي جاي من الموبايل", RECV_DIR),
            ("ملفاتي", HOME)]
    return [{"label": label, "path": path} for label, path in cand if os.path.isdir(path)]


def local_path_ok(path):
    """مسار محلي مطلق بس: بارتيشن ويندوز أو جذر لينكس. الشبكة (UNC) ممنوعة —
    بطيئة وممكن تسرّب بيانات دخول ويندوز لجهاز تاني."""
    if not isinstance(path, str) or not path or len(path) > 4096:
        return False
    if path.startswith("\\\\") or path.startswith("//"):
        return False
    if IS_WIN:
        return bool(re.match(r"^[A-Za-z]:[\\/]", path))
    return path.startswith("/")


def parse_range_full(h, size):
    """Range كامل للبث والتقديم: bytes=a-b / a- / -n.
    بيرجع (start, end) شاملين، أو None لو برة الملف، أو (0, size-1) من غير Range."""
    if size <= 0:
        return (0, -1)
    m = re.match(r"^\s*bytes=(\d*)-(\d*)\s*$", h or "")
    if not m or (not m.group(1) and not m.group(2)):
        return (0, size - 1)
    if not m.group(1):  # آخر n بايت
        n = int(m.group(2))
        if n <= 0:
            return None
        return (max(0, size - n), size - 1)
    start = int(m.group(1))
    if start >= size:
        return None
    end = int(m.group(2)) if m.group(2) else size - 1
    if end < start:
        return None
    return (start, min(end, size - 1))


_MIME_EXTRA = {".mkv": "video/x-matroska", ".m4v": "video/x-m4v", ".ts": "video/mp2t",
               ".m2ts": "video/mp2t", ".flac": "audio/flac", ".opus": "audio/opus",
               ".srt": "text/plain; charset=utf-8", ".ass": "text/plain; charset=utf-8"}


def mime_of(path):
    ext = os.path.splitext(path)[1].lower()
    return _MIME_EXTRA.get(ext) or mimetypes.guess_type(path)[0] or "application/octet-stream"


# ---------------------------------------------------------------- ويندوز (ماوس/كيبورد/شاشة)

# ---- v1.1: لينك، حافظة، مؤقت إطفاء، معلومات الجهاز ----


def validate_open_url(u):
    """بنفتح بس http/https — من غير أوامر أو ملفات."""
    if not isinstance(u, str) or not (1 <= len(u) <= 2000):
        raise ValueError("bad_url")
    if re.search(r"[\s\x00-\x1f\"<>^`|]", u):
        raise ValueError("bad_url")
    pu = urlparse(u)
    if pu.scheme not in ("http", "https") or not pu.netloc:
        raise ValueError("only_http")
    return u


def run_shutdown(args, cancel_only=False, runner=None):
    """أوامر shutdown.exe: بنلغي أي إطفاء متجدول الأول (لو في واحد ويندوز بيرفض الجديد — خطأ 1190)
    وبنتأكد إن الأمر اتقبل. cancel_only: إلغاء بس (1116 = مفيش حاجة متجدولة = تمام)."""
    run = runner or (lambda a: subprocess.run(["shutdown"] + a, capture_output=True, timeout=15,
                                              creationflags=0x08000000 if IS_WIN else 0).returncode)
    rc = run(["/a"])
    if cancel_only:
        if rc not in (0, 1116):
            raise RuntimeError("shutdown_failed")
        return
    rc = run(list(args))
    if rc != 0:
        raise RuntimeError("shutdown_failed")


def clamp_minutes(m):
    m = int(m)
    if not (1 <= m <= 1440):
        raise ValueError("minutes")
    return m


def parse_getmac(out):
    """من getmac /fo csv /nh → قايمة MAC (AA:BB:..) للكروت الحقيقية."""
    macs = []
    for line in out.splitlines():
        m = re.search(r"([0-9A-Fa-f]{2}(?:-[0-9A-Fa-f]{2}){5})", line)
        if m:
            mac = m.group(1).replace("-", ":").upper()
            if mac not in macs and mac != "00:00:00:00:00:00":
                macs.append(mac)
    return macs


def pc_macs():
    macs = []
    if IS_WIN:
        try:
            out = subprocess.run(["getmac", "/fo", "csv", "/nh"], capture_output=True, text=True, timeout=5,
                                 creationflags=0x08000000).stdout
            macs = parse_getmac(out)
        except Exception:
            pass
    if not macs:
        import uuid
        n = uuid.getnode()
        if not (n >> 40) & 1:  # مش عنوان عشوائي
            macs = [":".join("%02X" % ((n >> (8 * i)) & 0xFF) for i in reversed(range(6)))]
    return macs


if IS_WIN:
    import ctypes
    from ctypes import wintypes

    user32 = ctypes.windll.user32
    try:
        ctypes.windll.shcore.SetProcessDpiAwareness(2)  # علشان الإحداثيات تطابق الشاشة الحقيقية
    except Exception:
        try:
            user32.SetProcessDPIAware()
        except Exception:
            pass

    ULONG_PTR = ctypes.c_size_t

    class MOUSEINPUT(ctypes.Structure):
        _fields_ = [("dx", wintypes.LONG), ("dy", wintypes.LONG), ("mouseData", wintypes.DWORD),
                    ("dwFlags", wintypes.DWORD), ("time", wintypes.DWORD), ("dwExtraInfo", ULONG_PTR)]

    class KEYBDINPUT(ctypes.Structure):
        _fields_ = [("wVk", wintypes.WORD), ("wScan", wintypes.WORD), ("dwFlags", wintypes.DWORD),
                    ("time", wintypes.DWORD), ("dwExtraInfo", ULONG_PTR)]

    class HARDWAREINPUT(ctypes.Structure):
        _fields_ = [("uMsg", wintypes.DWORD), ("wParamL", wintypes.WORD), ("wParamH", wintypes.WORD)]

    class _U(ctypes.Union):
        _fields_ = [("mi", MOUSEINPUT), ("ki", KEYBDINPUT), ("hi", HARDWAREINPUT)]

    class INPUT(ctypes.Structure):
        _fields_ = [("type", wintypes.DWORD), ("u", _U)]

    user32.SendInput.argtypes = (wintypes.UINT, ctypes.POINTER(INPUT), ctypes.c_int)
    user32.SendInput.restype = wintypes.UINT

    M_MOVE, M_LD, M_LU, M_RD, M_RU, M_MD, M_MU, M_WHEEL, M_HWHEEL = 0x1, 0x2, 0x4, 0x8, 0x10, 0x20, 0x40, 0x800, 0x1000
    K_EXT, K_UP, K_UNI = 0x1, 0x2, 0x4

    M_ABS, M_VDESK = 0x8000, 0x4000

    def _send(*inputs):
        arr = (INPUT * len(inputs))(*inputs)
        n = user32.SendInput(len(inputs), arr, ctypes.sizeof(INPUT))
        if n != len(inputs):
            # ويندوز رفض (UIPI: شباك أدمن، شاشة القفل، UAC)
            raise InputBlocked("blocked")

    def _mouse(flags, dx=0, dy=0, data=0):
        i = INPUT(type=0)
        i.u.mi = MOUSEINPUT(dx, dy, data & 0xFFFFFFFF, flags, 0, 0)
        return i

    def _key(vk=0, scan=0, flags=0):
        i = INPUT(type=1)
        if vk in EXTENDED:
            flags |= K_EXT
        i.u.ki = KEYBDINPUT(vk, scan, flags, 0, 0)
        return i

    def screen_rect():
        # الشاشة الأساسية
        return 0, 0, user32.GetSystemMetrics(0), user32.GetSystemMetrics(1)

    def virtual_rect():
        # كل الشاشات مع بعض (SM_XVIRTUALSCREEN.. SM_CYVIRTUALSCREEN)
        return (user32.GetSystemMetrics(76), user32.GetSystemMetrics(77),
                max(1, user32.GetSystemMetrics(78)), max(1, user32.GetSystemMetrics(79)))

    _k32w = ctypes.windll.kernel32
    _adv = ctypes.windll.advapi32
    _k32w.OpenProcess.restype = wintypes.HANDLE
    _k32w.OpenProcess.argtypes = (wintypes.DWORD, wintypes.BOOL, wintypes.DWORD)
    _adv.OpenProcessToken.argtypes = (wintypes.HANDLE, wintypes.DWORD, ctypes.POINTER(wintypes.HANDLE))
    _adv.GetTokenInformation.argtypes = (wintypes.HANDLE, ctypes.c_int, ctypes.c_void_p, wintypes.DWORD, ctypes.POINTER(wintypes.DWORD))
    user32.GetForegroundWindow.restype = wintypes.HWND

    def _elevated_pid(pid):
        """True = البرنامج ده شغال أدمن (أو مقدرناش نقراه = غالبًا أدمن)."""
        h = _k32w.OpenProcess(0x1000, False, pid)  # PROCESS_QUERY_LIMITED_INFORMATION
        if not h:
            return True
        try:
            tok = wintypes.HANDLE()
            if not _adv.OpenProcessToken(h, 0x0008, ctypes.byref(tok)):  # TOKEN_QUERY
                return True
            try:
                el = wintypes.DWORD()
                ln = wintypes.DWORD()
                if not _adv.GetTokenInformation(tok, 20, ctypes.byref(el), 4, ctypes.byref(ln)):  # TokenElevation
                    return False
                return bool(el.value)
            finally:
                _k32w.CloseHandle(tok)
        finally:
            _k32w.CloseHandle(h)

    try:
        SELF_ADMIN = bool(ctypes.windll.shell32.IsUserAnAdmin())
    except Exception:
        SELF_ADMIN = False

    def input_warning():
        """قبل ما ننفّذ: الشباك اللي قدام شغال أدمن واحنا لأ؟ (ويندوز هيتجاهل الماوس والكيبورد فيه بصمت)"""
        if SELF_ADMIN:
            return None
        try:
            hw = user32.GetForegroundWindow()
            if not hw:
                return "locked"  # شاشة القفل / UAC
            pid = wintypes.DWORD()
            user32.GetWindowThreadProcessId(hw, ctypes.byref(pid))
            if pid.value and pid.value != os.getpid() and _elevated_pid(pid.value):
                return "admin"
        except Exception:
            pass
        return None

    def do_input(c):
        t = c["t"]
        if t == "move":
            _send(_mouse(M_MOVE, c["dx"], c["dy"]))
        elif t == "abs":
            mon = pick_monitor(GRAB.monitors(), c.get("m"))
            if mon is None:
                x0, y0, w, h = screen_rect()
                mon = {"x": x0, "y": y0, "w": w, "h": h}
            nx, ny, px, py = abs_to_virtual(c["x"], c["y"], (mon["x"], mon["y"], mon["w"], mon["h"]), virtual_rect())
            # حركة ماوس حقيقية (مش SetCursorPos) علشان كل البرامج تحس بيها
            try:
                _send(_mouse(M_MOVE | M_ABS | M_VDESK, nx, ny))
            except InputBlocked:
                user32.SetCursorPos(px, py)
                raise
        elif t in ("click", "down", "up"):
            dn, up = {"left": (M_LD, M_LU), "right": (M_RD, M_RU), "middle": (M_MD, M_MU)}[c["b"]]
            if t == "down":
                _send(_mouse(dn))
            elif t == "up":
                _send(_mouse(up))
            else:
                for _ in range(c["n"]):
                    _send(_mouse(dn), _mouse(up))
        elif t == "scroll":
            if c["dy"]:
                _send(_mouse(M_WHEEL, data=-c["dy"] * 40))
            if c["dx"]:
                _send(_mouse(M_HWHEEL, data=c["dx"] * 40))
        elif t == "text":
            seq = []
            for ch in c["s"].replace("\r\n", "\n"):
                if ch == "\n":
                    seq += [_key(0x0D), _key(0x0D, flags=K_UP)]
                    continue
                b = ch.encode("utf-16-le")
                for j in range(0, len(b), 2):
                    code = b[j] | (b[j + 1] << 8)
                    seq += [_key(0, code, K_UNI), _key(0, code, K_UNI | K_UP)]
            for j in range(0, len(seq), 64):
                _send(*seq[j:j + 64])
        elif t == "key":
            k = c["k"]
            vk = VK.get(k) or ord(k.upper())
            mods = [VK[m] for m in c["mods"]]
            seq = [_key(m) for m in mods] + [_key(vk), _key(vk, flags=K_UP)] + [_key(m, flags=K_UP) for m in reversed(mods)]
            _send(*seq)
        elif t in ("keydown", "keyup"):
            vk = VK.get(c["k"]) or ord(c["k"].upper())
            _send(_key(vk, flags=K_UP if t == "keyup" else 0))
        elif t == "media":
            vk = MEDIA[c["k"]]
            _send(_key(vk), _key(vk, flags=K_UP))

    def cursor_pos():
        p = wintypes.POINT()
        user32.GetCursorPos(ctypes.byref(p))
        return p.x, p.y

    def do_power(a):
        if a == "lock":
            user32.LockWorkStation()
        elif a == "sleep":
            # Sleep (مش Hibernate لو Hibernate مقفول)
            ctypes.windll.powrprof.SetSuspendState(0, 1, 0)
        elif a == "shutdown":
            run_shutdown(["/s", "/t", "5"])
        elif a == "restart":
            run_shutdown(["/r", "/t", "5"])
        elif a == "cancel":
            run_shutdown(["/a"], cancel_only=True)

    def downloads_dir():
        try:
            from ctypes import windll, c_wchar_p, byref
            import uuid
            fid = uuid.UUID("{374DE290-123F-4565-9164-39C4925E467B}")
            guid = (ctypes.c_byte * 16).from_buffer_copy(fid.bytes_le)
            p = c_wchar_p()
            if windll.shell32.SHGetKnownFolderPath(byref(guid), 0, None, byref(p)) == 0:
                r = p.value
                windll.ole32.CoTaskMemFree(p)
                return r
        except Exception:
            pass
        return os.path.join(os.path.expanduser("~"), "Downloads")
else:  # للاختبارات على لينكس بس
    SELF_ADMIN = False

    def do_input(c):
        pass

    def input_warning():
        return None

    def virtual_rect():
        return 0, 0, 1920, 1080

    def do_power(a):
        pass

    def cursor_pos():
        return 0, 0

    def screen_rect():
        return 0, 0, 1920, 1080

    def downloads_dir():
        return os.path.join(os.path.expanduser("~"), "Downloads")



if IS_WIN:
    import ctypes as _ct
    from ctypes import wintypes as _wt

    class _MEM(_ct.Structure):
        _fields_ = [("dwLength", _wt.DWORD), ("dwMemoryLoad", _wt.DWORD), ("ullTotalPhys", _ct.c_ulonglong),
                    ("ullAvailPhys", _ct.c_ulonglong), ("ullTotalPageFile", _ct.c_ulonglong), ("ullAvailPageFile", _ct.c_ulonglong),
                    ("ullTotalVirtual", _ct.c_ulonglong), ("ullAvailVirtual", _ct.c_ulonglong), ("ullAvailExtendedVirtual", _ct.c_ulonglong)]

    class _PWR(_ct.Structure):
        _fields_ = [("ACLineStatus", _ct.c_ubyte), ("BatteryFlag", _ct.c_ubyte), ("BatteryLifePercent", _ct.c_ubyte),
                    ("SystemStatusFlag", _ct.c_ubyte), ("BatteryLifeTime", _wt.DWORD), ("BatteryFullLifeTime", _wt.DWORD)]

    _k32 = _ct.windll.kernel32
    _u32 = _ct.windll.user32
    _k32.GetTickCount64.restype = _ct.c_ulonglong
    _k32.GlobalAlloc.restype = _wt.HGLOBAL
    _k32.GlobalAlloc.argtypes = [_wt.UINT, _ct.c_size_t]
    _k32.GlobalLock.restype = _wt.LPVOID
    _k32.GlobalLock.argtypes = [_wt.HGLOBAL]
    _k32.GlobalUnlock.argtypes = [_wt.HGLOBAL]
    _u32.GetClipboardData.restype = _wt.HANDLE
    _u32.SetClipboardData.restype = _wt.HANDLE
    _u32.SetClipboardData.argtypes = [_wt.UINT, _wt.HANDLE]

    def _cpu_times():
        i, k, u = _wt.FILETIME(), _wt.FILETIME(), _wt.FILETIME()
        _k32.GetSystemTimes(_ct.byref(i), _ct.byref(k), _ct.byref(u))
        f = lambda t: (t.dwHighDateTime << 32) | t.dwLowDateTime
        return f(i), f(k) + f(u)

    def cpu_percent():
        i1, t1 = _cpu_times()
        time.sleep(0.4)
        i2, t2 = _cpu_times()
        dt = t2 - t1
        return round(100.0 * (1 - (i2 - i1) / dt), 1) if dt > 0 else None

    def sysinfo_os():
        m = _MEM()
        m.dwLength = _ct.sizeof(_MEM)
        _k32.GlobalMemoryStatusEx(_ct.byref(m))
        p = _PWR()
        bat = None
        if _k32.GetSystemPowerStatus(_ct.byref(p)) and p.BatteryFlag != 128 and p.BatteryLifePercent != 255:
            bat = {"pct": int(p.BatteryLifePercent), "plugged": p.ACLineStatus == 1}
        return {"cpu": cpu_percent(), "ram_pct": int(m.dwMemoryLoad), "ram_total": int(m.ullTotalPhys),
                "uptime": int(_k32.GetTickCount64() // 1000), "battery": bat}

    def clip_get():
        if not _u32.OpenClipboard(None):
            raise RuntimeError("clipboard_busy")
        try:
            h = _u32.GetClipboardData(13)  # CF_UNICODETEXT
            if not h:
                return ""
            ptr = _k32.GlobalLock(h)
            try:
                return _ct.wstring_at(ptr) if ptr else ""
            finally:
                _k32.GlobalUnlock(h)
        finally:
            _u32.CloseClipboard()

    def clip_set(text):
        data = _ct.create_unicode_buffer(text)
        size = _ct.sizeof(data)
        if not _u32.OpenClipboard(None):
            raise RuntimeError("clipboard_busy")
        try:
            _u32.EmptyClipboard()
            h = _k32.GlobalAlloc(0x0002, size)  # GMEM_MOVEABLE
            ptr = _k32.GlobalLock(h)
            _ct.memmove(ptr, data, size)
            _k32.GlobalUnlock(h)
            if not _u32.SetClipboardData(13, h):
                raise RuntimeError("clipboard_set")
        finally:
            _u32.CloseClipboard()

    def open_url(u):
        os.startfile(u)

    def shutdown_in(minutes):
        run_shutdown(["/s", "/t", str(minutes * 60)])
else:  # للاختبارات
    _CLIP = {"t": ""}

    def sysinfo_os():
        return {"cpu": None, "ram_pct": None, "ram_total": None, "uptime": None, "battery": None}

    def clip_get():
        return _CLIP["t"]

    def clip_set(text):
        _CLIP["t"] = text

    def open_url(u):
        State.opened.append(u)

    def shutdown_in(minutes):
        State.opened.append("shutdown:%d" % minutes)


def sysinfo():
    import shutil
    d = sysinfo_os()
    root = os.environ.get("SystemDrive", "C:") + "\\" if IS_WIN else "/"
    try:
        du = shutil.disk_usage(root)
        d.update({"disk_path": root, "disk_total": du.total, "disk_free": du.free})
    except Exception:
        pass
    d.update({"name": socket.gethostname(), "macs": pc_macs(), "v": VERSION, "shutdown_at": State.shutdown_at})
    return d


# ---------------------------------------------------------------- العمليات (Task Manager)
PROTECTED = {"system", "system idle process", "registry", "smss.exe", "csrss.exe", "wininit.exe", "winlogon.exe",
             "services.exe", "lsass.exe", "svchost.exe", "dwm.exe", "fontdrvhost.exe", "memory compression"}


WARN_KILL = {"explorer.exe"}  # مش محمية بس لازم تحذير (شريط المهام وسطح المكتب)


def self_pids():
    """البرنامج نفسه: الـ exe بتاع PyInstaller بيشتغل كعمليتين (الأب بيفك الملفات والابن هو البرنامج)."""
    pids = {os.getpid()}
    try:
        pids.add(os.getppid())
    except Exception:
        pass
    return pids


def self_names():
    if getattr(sys, "frozen", False):
        return {os.path.basename(sys.executable).lower()}
    return set()


def parse_tasklist(out, extra_pids=(), extra_names=()):
    """يحوّل ناتج tasklist /fo csv /nh لقايمة {name,pid,mem_mb} مرتبة بالرامات."""
    import csv
    extra_pids = set(extra_pids)
    extra_names = {n.lower() for n in extra_names}
    rows = []
    for r in csv.reader(io.StringIO(out)):
        if len(r) < 5:
            continue
        try:
            pid = int(r[1])
            mem = int(re.sub(r"[^0-9]", "", r[4]) or 0) / 1024.0
        except ValueError:
            continue
        low = r[0].lower()
        rows.append({"name": r[0], "pid": pid, "mem_mb": round(mem, 1),
                     "protected": low in PROTECTED or pid <= 4 or pid in extra_pids or low in extra_names,
                     "self": pid in extra_pids or low in extra_names,
                     "warn": low in WARN_KILL})
    rows.sort(key=lambda x: -x["mem_mb"])
    return rows


def decode_console(b):
    """tasklist بيطبع بصفحة الـ OEM (مش ANSI) — علشان الأسامي العربي متطلعش رموز."""
    for enc in ("oem", "mbcs", "utf-8"):
        try:
            return b.decode(enc)
        except (LookupError, UnicodeDecodeError):
            continue
    return b.decode("utf-8", "replace")


def unicode_names():
    """pid → اسم البرنامج بيونيكود كامل (Toolhelp32) — أدق من tasklist للأسامي العربي."""
    names = {}
    if not IS_WIN:
        return names
    try:
        class PE(ctypes.Structure):
            _fields_ = [("dwSize", wintypes.DWORD), ("cntUsage", wintypes.DWORD), ("th32ProcessID", wintypes.DWORD),
                        ("th32DefaultHeapID", ctypes.c_size_t), ("th32ModuleID", wintypes.DWORD), ("cntThreads", wintypes.DWORD),
                        ("th32ParentProcessID", wintypes.DWORD), ("pcPriClassBase", wintypes.LONG), ("dwFlags", wintypes.DWORD),
                        ("szExeFile", ctypes.c_wchar * 260)]
        k = ctypes.windll.kernel32
        k.CreateToolhelp32Snapshot.restype = wintypes.HANDLE
        snap = k.CreateToolhelp32Snapshot(0x2, 0)
        if not snap or snap == wintypes.HANDLE(-1).value:
            return names
        try:
            e = PE()
            e.dwSize = ctypes.sizeof(PE)
            ok = k.Process32FirstW(snap, ctypes.byref(e))
            while ok:
                names[int(e.th32ProcessID)] = e.szExeFile
                ok = k.Process32NextW(snap, ctypes.byref(e))
        finally:
            k.CloseHandle(snap)
    except Exception:
        pass
    return names


def list_procs():
    if not IS_WIN:
        return []
    out = subprocess.run(["tasklist", "/fo", "csv", "/nh"], capture_output=True, creationflags=0x08000000, timeout=15).stdout
    rows = parse_tasklist(decode_console(out) if hasattr(out, "decode") else out, self_pids(), self_names())
    un = unicode_names()
    for r in rows:
        if r["pid"] in un and un[r["pid"]]:
            r["name"] = un[r["pid"]]
    return rows


def kill_proc(pid):
    pid = int(pid)
    if pid in self_pids() or pid <= 4:
        raise ValueError("protected")
    for p in list_procs():
        if p["pid"] == pid:
            if p["protected"]:
                raise ValueError("protected")
            break
    else:
        raise ValueError("no_such_pid")
    if IS_WIN:
        r = subprocess.run(["taskkill", "/PID", str(pid), "/F"], capture_output=True, creationflags=0x08000000, timeout=15)
        if r.returncode != 0:
            raise ValueError("kill_failed")


def frame_key(raw, cursor):
    """بصمة سريعة للصورة + مكان الماوس — لو متغيرتش منبعتش الصورة تاني (توفير نت ومعالج)."""
    import zlib
    return "%08x" % (zlib.crc32(bytes(raw[::61])) ^ (hash(cursor) & 0xFFFFFFFF))


def encode_frame_jpeg(bgra, src_w, src_h, width, quality, cursor=None):
    """بيانات BGRA من mss → (JPEG, العرض, الارتفاع) بـ QtGui الموجود أصلًا مع الواجهة،
    بدل Pillow (اللي كانت بتتجمع جوه الـ exe على الفاضي). نفس السلوك القديم بالظبط:
    العرض المطلوب محصور بين 320 وعرض الشاشة، الارتفاع بنفس النسبة (تقريب لتحت)،
    الجودة محصورة 20..95، والمؤشر مثلث أبيض بإطار أسود لو cursor=(cx, cy)
    بإحداثيات الشاشة الأصلية. Format_RGB32 على أجهزة little-endian ترتيبه في
    الذاكرة BGRA زي mss، وبايت X بيتم تجاهله زي ما Pillow BGRX كان بيعمل."""
    from PySide6 import QtCore, QtGui
    # copy() علشان رسم المؤشر ما يعدّلش بفر mss الأصلي
    img = QtGui.QImage(bytes(bgra), src_w, src_h, src_w * 4, QtGui.QImage.Format_RGB32).copy()
    if img.isNull():
        raise RuntimeError("تعذر تجهيز صورة الشاشة")
    width = max(320, min(int(width), img.width()))
    if width < img.width():
        img = img.scaled(width, max(1, int(img.height() * width / img.width())),
                         QtCore.Qt.IgnoreAspectRatio, QtCore.Qt.SmoothTransformation)
    if cursor is not None:
        sx = img.width() / float(src_w)
        px, py = cursor[0] * sx, cursor[1] * sx
        r = max(5, img.width() // 200)
        painter = QtGui.QPainter(img)
        try:
            painter.setPen(QtGui.QPen(QtGui.QColor(0, 0, 0), 1))
            painter.setBrush(QtGui.QColor(255, 255, 255))
            painter.drawPolygon([QtCore.QPointF(px, py), QtCore.QPointF(px, py + 3 * r),
                                 QtCore.QPointF(px + 2 * r, py + 2 * r)])
        finally:
            painter.end()
    buf = QtCore.QBuffer()
    buf.open(QtCore.QIODevice.WriteOnly)
    try:
        if not img.save(buf, "JPEG", max(20, min(95, int(quality)))):
            raise RuntimeError("تعذر حفظ صورة الشاشة بصيغة JPEG (إضافة Qt الخاصة بها غير متاحة)")
        return bytes(buf.data()), img.width(), img.height()
    finally:
        buf.close()


class Grabber:
    """تصوير الشاشة من thread واحد ثابت بنفس أداة mss (mss على ويندوز لازم يتصوّر من نفس الـ thread اللي فتحه)
    بدل ما نفتح أداة جديدة مع كل صورة."""

    def __init__(self):
        self.q = queue.Queue()
        self._t = None
        self._start = threading.Lock()
        self._mss = None
        self._mons = None
        self._mons_t = 0.0

    def _ensure(self):
        with self._start:
            if self._t is None or not self._t.is_alive():
                self._t = threading.Thread(target=self._run, daemon=True, name="a2r-grab")
                self._t.start()

    def _run(self):
        while True:
            fn, args, box, ev = self.q.get()
            try:
                box["r"] = fn(*args)
            except Exception as e:  # noqa
                box["e"] = e
            finally:
                ev.set()

    def _call(self, fn, *args, timeout=10):
        self._ensure()
        ev, box = threading.Event(), {}
        self.q.put((fn, args, box, ev))
        if not ev.wait(timeout):
            raise RuntimeError("grab_timeout")
        if "e" in box:
            raise box["e"]
        return box["r"]

    def _get(self):
        if self._mss is None:
            import mss
            self._mss = mss.mss()
        return self._mss

    def _reset(self):
        try:
            if self._mss is not None:
                self._mss.close()
        except Exception:
            pass
        self._mss = None
        self._mons = None

    def _monitors_w(self):
        now = time.time()
        if self._mons is not None and now - self._mons_t < 5:
            return self._mons
        try:
            self._mons = mons_from_mss(self._get().monitors)
        except Exception:
            x0, y0, w, h = screen_rect()
            self._mons = [{"i": 1, "x": x0, "y": y0, "w": w, "h": h, "primary": True}]
        self._mons_t = now
        return self._mons

    def monitors(self):
        try:
            return self._call(self._monitors_w, timeout=5)
        except Exception:
            x0, y0, w, h = screen_rect()
            return [{"i": 1, "x": x0, "y": y0, "w": w, "h": h, "primary": True}]

    def _grab_w(self, width, quality, m, draw_cursor, last):
        mon = pick_monitor(self._monitors_w(), m)
        try:
            raw = self._get().grab({"left": mon["x"], "top": mon["y"], "width": mon["w"], "height": mon["h"]})
        except Exception:
            # الشاشة اتغيرت (اتفصلت / دقة جديدة / قفل) — نبدأ من جديد مرة واحدة
            self._reset()
            mon = pick_monitor(self._monitors_w(), m)
            raw = self._get().grab({"left": mon["x"], "top": mon["y"], "width": mon["w"], "height": mon["h"]})
        cx, cy = cursor_pos()
        cx -= mon["x"]
        cy -= mon["y"]
        inside_ = 0 <= cx < raw.size[0] and 0 <= cy < raw.size[1]
        cur = (cx / max(1, mon["w"] - 1), cy / max(1, mon["h"] - 1)) if inside_ else None
        key = frame_key(raw.bgra, (cx, cy, bool(draw_cursor), int(width), int(quality), mon["i"]))
        if last and last == key:
            return None, mon["w"], mon["h"], 0, 0, key, cur, mon["i"]
        jpeg, iw, ih = encode_frame_jpeg(raw.bgra, raw.size[0], raw.size[1], width, quality,
                                         (cx, cy) if draw_cursor and inside_ else None)
        return jpeg, mon["w"], mon["h"], iw, ih, key, cur, mon["i"]

    def grab(self, width=1280, quality=60, m=None, draw_cursor=True, last=None):
        """بيرجع (jpeg أو None لو زي اللي قبلها, شاشة w, h, صورة w, h, key, مكان الماوس 0..1 أو None, رقم الشاشة)"""
        return self._call(self._grab_w, width, quality, m, draw_cursor, last)


GRAB = Grabber()


def grab_jpeg(width=1280, quality=60):
    """للتوافق مع الاختبارات/النسخ القديمة."""
    r = GRAB.grab(width, quality)
    return r[0], r[1], r[2]


# ---------------------------------------------------------------- السيرفر

APP_DIR = os.path.join(os.environ.get("APPDATA") or os.path.expanduser("~"), "A2R-PC")
TOKENS_FILE = os.path.join(APP_DIR, "tokens.json")
HOME = os.path.expanduser("~")
RECV_DIR = os.path.join(downloads_dir(), "A2R")


_DPAPI_PREFIX = "dpapi:"


def _dpapi_transform(data, encrypt=True):
    """تشفير/فك تشفير عبر Windows DPAPI (مربوط بحساب المستخدم الحالي)."""
    if not IS_WIN:
        return None
    import ctypes
    from ctypes import wintypes

    class DATA_BLOB(ctypes.Structure):
        _fields_ = [("cbData", wintypes.DWORD), ("pbData", ctypes.POINTER(ctypes.c_char))]

    crypt32 = ctypes.windll.crypt32
    kernel32 = ctypes.windll.kernel32
    buf = ctypes.create_string_buffer(data, len(data))
    in_blob = DATA_BLOB(len(data), buf)
    out_blob = DATA_BLOB()
    fn = crypt32.CryptProtectData if encrypt else crypt32.CryptUnprotectData
    ok = fn(ctypes.byref(in_blob), None, None, None, None, 0, ctypes.byref(out_blob))
    if not ok:
        return None
    try:
        return ctypes.string_at(out_blob.pbData, out_blob.cbData)
    finally:
        kernel32.LocalFree(out_blob.pbData)


def _read_secret_json(path):
    try:
        with open(path, "r", encoding="utf-8") as f:
            raw = f.read().strip()
        if raw.startswith(_DPAPI_PREFIX):
            enc = base64.b64decode(raw[len(_DPAPI_PREFIX):])
            dec = _dpapi_transform(enc, encrypt=False)
            if dec is None:
                return {}
            d = json.loads(dec.decode("utf-8"))
        else:
            d = json.loads(raw)
        return d if isinstance(d, dict) else {}
    except FileNotFoundError:
        return {}
    except Exception as e:
        log("مقدرتش أقرا ملف الأسرار (%s): %s" % (os.path.basename(path), e))
        return {}


def _write_secret_json(path, obj):
    try:
        parent = os.path.dirname(path) or APP_DIR
        os.makedirs(parent, exist_ok=True)
        payload = json.dumps(obj, ensure_ascii=False).encode("utf-8")
        enc = _dpapi_transform(payload, encrypt=True)
        text = (_DPAPI_PREFIX + base64.b64encode(enc).decode("ascii")) if enc is not None else payload.decode("utf-8")
        tmp = path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            f.write(text)
        try:
            os.chmod(tmp, 0o600)
        except OSError:
            pass
        os.replace(tmp, path)
    except Exception as e:
        log("مقدرتش أحفظ ملف الأسرار (%s): %s" % (os.path.basename(path), e))


def load_tokens():
    return _read_secret_json(TOKENS_FILE)


def save_tokens(t):
    _write_secret_json(TOKENS_FILE, t)



class Inbox:
    """اللي جاي من A2R Home بـ /upload — علشان الشباك يورّي تقدّم الاستقبال (اسم/%/سرعة/فاضل)
    بدل ما كان صامت لحد ما يخلص. آخر 6 بس."""

    def __init__(self, now=time.time):
        self.now = now
        self.lock = threading.Lock()
        self.items = []
        self.seq = 0
        self.changed = 0

    def start(self, name, size, frm, got=0):
        with self.lock:
            self.seq += 1
            it = {"id": self.seq, "name": name, "size": int(size), "got": int(got), "from": frm or "الموبايل",
                  "state": "receiving", "err": "", "t0": self.now(), "speed": 0.0,
                  "_lt": self.now(), "_lg": int(got), "done_at": 0.0}
            self.items.append(it)
            del self.items[:-6]
            self.changed += 1
            return it["id"]

    def _get(self, iid):
        return next((x for x in self.items if x["id"] == iid), None)

    def progress(self, iid, got):
        with self.lock:
            it = self._get(iid)
            if not it or it["state"] != "receiving":
                return
            it["got"] = int(got)
            now = self.now()
            if now - it["_lt"] < 0.25 and got < it["size"]:
                return  # تحديث الواجهة/السرعة 4 مرات في الثانية كفاية
            dt = now - it["_lt"]
            if dt >= 0.5:
                inst = max(0.0, (got - it["_lg"]) / dt)
                it["speed"] = inst if it["speed"] <= 0 else it["speed"] * 0.6 + inst * 0.4
                it["_lt"], it["_lg"] = now, got
            self.changed += 1

    def finish(self, iid, ok, err=""):
        with self.lock:
            it = self._get(iid)
            if not it:
                return
            it["state"] = "done" if ok else "failed"
            it["err"] = err
            if ok:
                it["got"] = it["size"]
            it["done_at"] = self.now()
            self.changed += 1

    def snapshot(self):
        with self.lock:
            out = []
            for it in reversed(self.items):
                d = {k: v for k, v in it.items() if not k.startswith("_")}
                d["eta"] = int((d["size"] - d["got"]) / d["speed"]) if d["speed"] > 1 and d["state"] == "receiving" else -1
                out.append(d)
            return out


_INBOX = None
_UPLOAD_LOCK = threading.Lock()  # حجز اسم الملف اللي بيترفع من A2R Home


def inbox():
    global _INBOX
    if _INBOX is None:
        _INBOX = Inbox()
    return _INBOX



# ---- استكمال رفع Home (/upload) زي Link: الجزء اللي وصل يفضل على القرص،
# والموبايل يسأل وصل قد إيه ويبعت الباقي بس. المفتاح بصمة أول حتة+الاسم+الحجم.
def home_part_path(name, size, fp):
    d = os.path.join(RECV_DIR, ".a2r_home_part")
    key = hashlib.sha1(("%s|%s|%s" % (fp or "", safe_name(name), int(size))).encode("utf-8", "ignore")).hexdigest()
    return os.path.join(d, key + ".part")

def home_part_have(name, size, fp):
    try:
        n = os.path.getsize(home_part_path(name, size, fp))
    except OSError:
        return 0
    return n if 0 <= n <= int(size) else 0

def home_part_cleanup(max_age=7 * 86400):
    d = os.path.join(RECV_DIR, ".a2r_home_part")
    try:
        now = time.time()
        for n in os.listdir(d):
            p = os.path.join(d, n)
            if n.endswith(".part") and now - os.path.getmtime(p) > max_age:
                os.remove(p)
    except OSError:
        pass

class State:
    pairing = None
    events = queue.Queue()  # رسايل للشباك
    log_lines = []  # آخر 200 سطر للوحة اللوج في الإعدادات
    shutdown_at = None  # وقت الإطفاء المتجدول (epoch)
    show_req = False
    opened = []  # للاختبارات
    outbox = None  # v2.0: الصادر للموبايل
    seen = {}  # token -> آخر مرة الموبايل كلّم الكمبيوتر (للنقطة الخضرا)
    toasts = queue.Queue()  # (عنوان، نص) لرسايل جنب الساعة
    clip_push = {"id": 0, "text": "", "at": 0.0}  # نص/رابط مبعتوت من الكمبيوتر للموبايل


_MEDIA_VKS = {
    "mute": 0xAD,
    "vol_down": 0xAE,
    "vol_up": 0xAF,
    "next": 0xB0,
    "prev": 0xB1,
    "stop": 0xB2,
    "play_pause": 0xB3,
}
_sleep_active = False


def media_key(action):
    """تنفيذ مفتاح صوت أو وسائط على ويندوز (SendInput بدون مكتبات خارجية)."""
    act = str(action or "").strip().lower()
    vk = _MEDIA_VKS.get(act)
    if not vk:
        raise ValueError("bad_action")
    if not IS_WIN:
        return True
    _send(_key(vk, 0, 0), _key(vk, 0, K_UP))
    return True


def prevent_sleep(active):
    """منع ويندوز من الدخول في وضع السكون أثناء نقل الملفات."""
    global _sleep_active
    want = bool(active)
    if want == _sleep_active:
        return
    _sleep_active = want
    if not IS_WIN:
        return
    try:
        import ctypes
        from ctypes import wintypes
        k32 = ctypes.windll.kernel32
        k32.SetThreadExecutionState.argtypes = (wintypes.DWORD,)
        k32.SetThreadExecutionState.restype = wintypes.DWORD
        ES_CONTINUOUS = 0x80000000
        ES_SYSTEM_REQUIRED = 0x00000001
        flags = (ES_CONTINUOUS | ES_SYSTEM_REQUIRED) if want else ES_CONTINUOUS
        k32.SetThreadExecutionState(flags)
    except Exception:
        pass


def _sync_x2_recv_dir(d):
    try:
        if X2.recv is not None and getattr(X2.recv, "store", None) is not None:
            X2.recv.store.base = d
            X2.recv.store.parts = os.path.join(d, ".a2r_part")
    except Exception:
        pass


def set_recv_dir(path):
    """تغيير فولدر استقبال الملفات runtime مع الحفاظ على RECV_DIR وX2 متزامنين."""
    global RECV_DIR
    d = str(path or "").strip()
    if d and os.path.isdir(d):
        RECV_DIR = d
        _sync_x2_recv_dir(d)
        return True
    if d:
        try:
            os.makedirs(d, exist_ok=True)
            RECV_DIR = d
            _sync_x2_recv_dir(d)
            return True
        except OSError:
            return False
    return False


def pair_uri(ip, port=HTTP_PORT, code=""):
    return "a2r://pair?ip=%s&port=%d&code=%s" % (quote(str(ip or "")), int(port), quote(str(code or "")))


# ---------------- Pure-Python QR Code (Byte mode, ECC-L, Versions 1..4) ----------------
_QR_SPEC = {
    # ver: (size, data_cw, ec_cw, align_centers)
    1: (21, 19, 7, []),
    2: (25, 34, 10, [6, 18]),
    3: (29, 55, 15, [6, 22]),
    4: (33, 80, 20, [6, 26]),
}
_QR_FMT_L = [
    0x77C4, 0x72F3, 0x7DAA, 0x789D, 0x662F, 0x6318, 0x6C41, 0x6976,
]


def _gf_init():
    exp = [0] * 512
    logt = [0] * 256
    x = 1
    for i in range(255):
        exp[i] = x
        logt[x] = i
        x <<= 1
        if x & 0x100:
            x ^= 0x11D
    for i in range(255, 512):
        exp[i] = exp[i - 255]
    return exp, logt


_GF_EXP, _GF_LOG = _gf_init()


def _gf_mul(a, b):
    return 0 if (a == 0 or b == 0) else _GF_EXP[_GF_LOG[a] + _GF_LOG[b]]


def _rs_gen(deg):
    p = [1]
    for i in range(deg):
        np = [0] * (len(p) + 1)
        a = _GF_EXP[i]
        for j, c in enumerate(p):
            np[j] ^= c
            np[j + 1] ^= _gf_mul(c, a)
        p = np
    return p


def _rs_encode(data, ec_len):
    gen = _rs_gen(ec_len)
    buf = list(data) + [0] * ec_len
    for i in range(len(data)):
        coef = buf[i]
        if coef != 0:
            for j in range(1, len(gen)):
                buf[i + j] ^= _gf_mul(gen[j], coef)
    return buf[len(data):]


def qr_matrix(text):
    """توليد مصفوفة QR (Bool) لنص قصير (حتى 78 بايت UTF-8) بدون مكتبات خارجية."""
    raw = text.encode("utf-8") if isinstance(text, str) else bytes(text)
    ver = None
    for v in (1, 2, 3, 4):
        cap = _QR_SPEC[v][1] - 2  # 4-bit mode + 8-bit len + 4-bit term
        if len(raw) <= cap:
            ver = v
            break
    if ver is None:
        return None
    size, data_cw, ec_cw, aligns = _QR_SPEC[ver]
    bits = []

    def push(val, n):
        for i in range(n - 1, -1, -1):
            bits.append((val >> i) & 1)

    push(0b0100, 4)  # Byte mode
    push(len(raw), 8)
    for b in raw:
        push(b, 8)
    max_bits = data_cw * 8
    push(0, min(4, max_bits - len(bits)))
    while len(bits) % 8:
        bits.append(0)
    cw = []
    for i in range(0, len(bits), 8):
        v8 = 0
        for j in range(8):
            v8 = (v8 << 1) | bits[i + j]
        cw.append(v8)
    pad = (0xEC, 0x11)
    pi = 0
    while len(cw) < data_cw:
        cw.append(pad[pi & 1])
        pi += 1
    full_cw = cw + _rs_encode(cw, ec_cw)

    mat = [[None] * size for _ in range(size)]
    func = [[False] * size for _ in range(size)]

    def setf(r, c, v):
        if 0 <= r < size and 0 <= c < size:
            mat[r][c] = bool(v)
            func[r][c] = True

    def finder(r0, c0):
        for dr in range(-1, 8):
            for dc in range(-1, 8):
                r, c = r0 + dr, c0 + dc
                if not (0 <= r < size and 0 <= c < size):
                    continue
                if 0 <= dr <= 6 and 0 <= dc <= 6:
                    on = (dr in (0, 6) or dc in (0, 6) or (2 <= dr <= 4 and 2 <= dc <= 4))
                else:
                    on = False
                setf(r, c, on)

    finder(0, 0)
    finder(0, size - 7)
    finder(size - 7, 0)
    for i in range(8, size - 8):
        setf(6, i, (i & 1) == 0)
        setf(i, 6, (i & 1) == 0)
    if aligns:
        for ar in aligns:
            for ac in aligns:
                if func[ar][ac]:
                    continue
                for dr in range(-2, 3):
                    for dc in range(-2, 3):
                        setf(ar + dr, ac + dc, max(abs(dr), abs(dc)) in (0, 2))
    setf(4 * ver + 9, 8, True)  # dark module
    # reserve format info
    for i in range(9):
        if not func[8][i]:
            setf(8, i, False)
        if not func[i][8]:
            setf(i, 8, False)
    for i in range(8):
        setf(8, size - 1 - i, False)
        if i < 7:
            setf(size - 1 - i, 8, False)

    # place data bits
    stream = []
    for byte in full_cw:
        for i in range(7, -1, -1):
            stream.append((byte >> i) & 1)
    idx = 0
    up = True
    col = size - 1
    while col > 0:
        if col == 6:
            col -= 1
        rows = range(size - 1, -1, -1) if up else range(size)
        for r in rows:
            for dc in (0, -1):
                c = col + dc
                if not func[r][c]:
                    bit = stream[idx] if idx < len(stream) else 0
                    idx += 1
                    mat[r][c] = bool(bit)
        up = not up
        col -= 2

    def apply_fmt(m, mask_id):
        fmt = _QR_FMT_L[mask_id]
        for i in range(6):
            m[8][i] = bool((fmt >> i) & 1)
        m[8][7] = bool((fmt >> 6) & 1)
        m[8][8] = bool((fmt >> 7) & 1)
        m[7][8] = bool((fmt >> 8) & 1)
        for i in range(9, 15):
            m[14 - i][8] = bool((fmt >> i) & 1)
        for i in range(8):
            m[size - 1 - i][8] = bool((fmt >> i) & 1)
        for i in range(8, 15):
            m[8][size - 15 + i] = bool((fmt >> i) & 1)

    def mask_fn(k, r, c):
        if k == 0:
            return (r + c) % 2 == 0
        if k == 1:
            return r % 2 == 0
        if k == 2:
            return c % 3 == 0
        if k == 3:
            return (r + c) % 3 == 0
        if k == 4:
            return (r // 2 + c // 3) % 2 == 0
        if k == 5:
            return (r * c) % 2 + (r * c) % 3 == 0
        if k == 6:
            return ((r * c) % 2 + (r * c) % 3) % 2 == 0
        return ((r + c) % 2 + (r * c) % 3) % 2 == 0

    best_pen, best_m = 10 ** 9, None
    for k in range(8):
        cand = [[(mat[r][c] ^ mask_fn(k, r, c)) if not func[r][c] else mat[r][c] for c in range(size)] for r in range(size)]
        apply_fmt(cand, k)
        # simple penalty score (runs + 2x2 blocks + balance)
        pen = 0
        for r in range(size):
            run = 1
            for c in range(1, size):
                if cand[r][c] == cand[r][c - 1]:
                    run += 1
                    if run == 5:
                        pen += 3
                    elif run > 5:
                        pen += 1
                else:
                    run = 1
        for c in range(size):
            run = 1
            for r in range(1, size):
                if cand[r][c] == cand[r - 1][c]:
                    run += 1
                    if run == 5:
                        pen += 3
                    elif run > 5:
                        pen += 1
                else:
                    run = 1
        for r in range(size - 1):
            for c in range(size - 1):
                if cand[r][c] == cand[r][c + 1] == cand[r + 1][c] == cand[r + 1][c + 1]:
                    pen += 3
        dark = sum(1 for r in range(size) for c in range(size) if cand[r][c])
        pen += abs(dark * 100 // (size * size) - 50) // 5 * 10
        if pen < best_pen:
            best_pen, best_m = pen, cand
    return best_m


LOG_FILE = os.path.join(APP_DIR, "a2r-pc.log")
_log_lock = threading.Lock()


def log_sanitize(msg):
    """اللوج يتبعت لتشخيص المشاكل، فمفيش توكنات ولا أسرار فيه أبدًا."""
    out = re.sub(r"\b[0-9a-fA-F]{32,}\b", "***", str(msg))
    out = re.sub(r"(?i)(x-a2r-token|authorization|token|nonce)\s*[:=]\s*[^\s,&}\"']+", r"\1=***", out)
    return out


def log(msg):
    """سجل زي Home: بيبان في الشباك وبيتكتب في ملف ثابت a2r-pc.log
    (آخر ~512KB) علشان نعرف المشكلة فين لو حصلت. من غير توكنات."""
    line = time.strftime("%Y-%m-%d %H:%M:%S ") + log_sanitize(msg)
    State.events.put(line[11:])
    State.log_lines.append(line[11:])
    if len(State.log_lines) > 200:
        del State.log_lines[:-200]
    try:
        with _log_lock:
            os.makedirs(APP_DIR, exist_ok=True)
            with open(LOG_FILE, "a", encoding="utf-8") as f:
                f.write(line + "\n")
            if os.path.getsize(LOG_FILE) > 512 * 1024:
                with open(LOG_FILE, "r", encoding="utf-8", errors="ignore") as f:
                    tail = f.read()[-256 * 1024:]
                with open(LOG_FILE, "w", encoding="utf-8") as f:
                    f.write(tail[tail.find("\n") + 1:])
    except Exception:
        pass


# ---------------------------------------------------------------- دراع اللعب (A2R PAD)
# الموبايل بيبعت حزمة JSON صغيرة UDP 47820 فيها توكن الربط الحالي + bitmask أزرار بلايستيشن
# + عصايتين وتريجرز أنالوج. من غير توكن صحيح أو من بره الشبكة الداخلية مفيش تنفيذ خالص.
# التنفيذ على دراع Xbox افتراضي (vgamepad/ViGEmBus) — استيراد اختياري: التعريف مش متثبت
# يبقى الحالة بتقول كده بالعربي وباقي A2R PC شغال زي ما هو.
# لحد أربعة لعيبة في نفس الوقت: كل موبايل (توكن+عنوان) خانة لاعب 1-4 ودراع افتراضي
# لوحده، والخامس بياخد رد padfull صريح، وفصل أي موبايل بيصفّر دراعه ويحرر خانته بس.
# وعلى نفس البورت والتوكن: ماوس وكيبورد من الموبايل (padmouse/padkey/padtext) بيتنفذوا
# بـ SendInput زي أوامر /input بالظبط — من غير ما ياخدوا خانة لاعب.
PAD_BITS = {"square": 0, "cross": 1, "circle": 2, "triangle": 3, "l1": 4, "r1": 5,
            "l2": 6, "r2": 7, "select": 8, "start": 9, "l3": 10, "r3": 11,
            "up": 12, "down": 13, "left": 14, "right": 15, "ps": 16}
# بلايستيشن -> Xbox اللي بيس بتشوفه (أسماء XUSB_BUTTON في vgamepad)
PAD_XBOX = {"square": "XUSB_GAMEPAD_X", "cross": "XUSB_GAMEPAD_A", "circle": "XUSB_GAMEPAD_B",
            "triangle": "XUSB_GAMEPAD_Y", "l1": "XUSB_GAMEPAD_LEFT_SHOULDER",
            "r1": "XUSB_GAMEPAD_RIGHT_SHOULDER", "select": "XUSB_GAMEPAD_BACK",
            "start": "XUSB_GAMEPAD_START", "l3": "XUSB_GAMEPAD_LEFT_THUMB",
            "r3": "XUSB_GAMEPAD_RIGHT_THUMB", "up": "XUSB_GAMEPAD_DPAD_UP",
            "down": "XUSB_GAMEPAD_DPAD_DOWN", "left": "XUSB_GAMEPAD_DPAD_LEFT",
            "right": "XUSB_GAMEPAD_DPAD_RIGHT", "ps": "XUSB_GAMEPAD_GUIDE"}
PAD_TIMEOUT = 0.6  # ثانية من غير حزمة = الموبايل فصل: صفّر كل حاجة فورًا
PAD_MAX_PLAYERS = 4  # أربعة لعيبة في نفس الوقت، كل موبايل دراع افتراضي لوحده (حد XInput نفسه)
# حدود أمان الماوس/الكيبورد من الموبايل (نفس البورت والتوكن):
PAD_MOUSE_MAX = 2000    # أقصى حركة مؤشر في الحزمة الواحدة (بكسل لكل محور)
PAD_WHEEL_MAX = 10      # أقصى سكرول في الحزمة الواحدة (نقرات عجلة، الموجب لفوق)
PAD_TEXT_MAX = 500      # أقصى طول نص في الحزمة الواحدة (حرف)
PAD_INPUT_TIMEOUT = 15.0  # سكوت كده والموبايل ماسك زرار/مفتاح = ارفع الكل (مفيش حاجة تعلّق)


def pad_zero():
    return {"b": 0, "lx": 0.0, "ly": 0.0, "rx": 0.0, "ry": 0.0, "lt": 0.0, "rt": 0.0}


def pad_parse(data):
    """حزمة دراع -> dict نضيف أو None. المحاور -1..1 (y لتحت موجب زي لمس الموبايل)، التريجرز 0..1.
    أنواع الحزم: pad (حالة) وpadping (قياس تأخير — الرد padpong برقم اللاعب)."""
    try:
        d = json.loads(data.decode("utf-8"))
    except Exception:
        return None
    if not isinstance(d, dict) or d.get("a2r") not in ("pad", "padping"):
        return None
    tok = d.get("tok")
    if not isinstance(tok, str) or not tok:
        return None
    def ax(k, lo, hi):
        try:
            return max(lo, min(hi, float(d.get(k, 0))))
        except (TypeError, ValueError):
            return 0.0
    try:
        b = int(d.get("b", 0)) & ((1 << 17) - 1)
    except (TypeError, ValueError):
        b = 0
    st = {"b": b, "lx": ax("lx", -1, 1), "ly": ax("ly", -1, 1),
          "rx": ax("rx", -1, 1), "ry": ax("ry", -1, 1),
          "lt": ax("lt", 0, 1), "rt": ax("rt", 0, 1)}
    # زرار L2/R2 الرقمي من غير قيمة أنالوج = تريجر مضغوط على الآخر
    if b >> PAD_BITS["l2"] & 1 and st["lt"] == 0:
        st["lt"] = 1.0
    if b >> PAD_BITS["r2"] & 1 and st["rt"] == 0:
        st["rt"] = 1.0
    return {"tok": tok, "seq": d.get("seq"), "bye": bool(d.get("bye")),
            "ping": d.get("a2r") == "padping", "t": d.get("t"), "state": st}


def pad_xbox_state(st):
    """حالة بلايستيشن -> {أزرار Xbox المضغوطة، محاور بصيغة XInput (y لفوق موجب)، تريجرز}."""
    btns = [PAD_XBOX[name] for name, bit in PAD_BITS.items()
            if name in PAD_XBOX and (st["b"] >> bit) & 1]
    return {"buttons": btns, "lx": st["lx"], "ly": -st["ly"],
            "rx": st["rx"], "ry": -st["ry"], "lt": st["lt"], "rt": st["rt"]}


def pad_rumble_packet(large, small, player):
    """حزمة اهتزاز اللعبة راجعة للموبايل (الموتور الكبير/الصغير 0..255 زي ما ViGEm بيبعت)."""
    def cl(v):
        try:
            return max(0, min(255, int(v)))
        except (TypeError, ValueError):
            return 0
    return {"a2r": "padrumble", "large": cl(large), "small": cl(small),
            "player": int(player)}


# ---------------------------------------------------------------- ماوس وكيبورد من الموبايل
# حزم على نفس UDP 47820 ونفس توكن الربط:
#   {"t":"padmouse","tok":...,"dx":num,"dy":num,"btn":0|1|2,"down":bool,"wheel":num}
#       dx/dy حركة مؤشر نسبية بالبكسل، btn: 0=شمال 1=يمين 2=وسط، down=مضغوط ولا اترفع،
#       wheel نقرات عجلة (1 = نقرة لفوق، -1 لتحت). أي جزء ناقص = مفيش الحدث ده.
#   {"t":"padkey","tok":...,"key":string,"down":bool}
#       key: enter/backspace/space/esc/tab/up/down/left/right/ctrl/alt/shift/win
#       (وكل مفاتيح VK التانية: delete/home/end/pageup/pagedown/insert/f1-f12)
#       أو حرف/رقم واحد. down ناقص = دوسة كاملة (ضغطة ورفعة).
#   {"t":"padtext","tok":...,"text":string}  كتابة نص (يونيكود، العربي شغال).
# التنفيذ نفسه بتاع /input (ctypes SendInput) — هنا بس فك الحزمة وحدود الأمان.
PAD_MOUSE_BUTTONS = {0: "left", 1: "right", 2: "middle"}
PAD_KEY_ALIASES = {"escape": "esc", "return": "enter", "del": "delete",
                   "control": "ctrl", "lwin": "win", "rwin": "win",
                   "pgup": "pageup", "pgdn": "pagedown"}


def _pad_num(v, lo, hi):
    """رقم نضيف مقصوص للحد، أو None لو مش رقم (bool وNaN وinf مرفوضين)."""
    if isinstance(v, bool) or not isinstance(v, (int, float)):
        return None
    v = float(v)
    if v != v or v in (float("inf"), float("-inf")):
        return None
    return max(lo, min(hi, v))


def pad_input_parse(data):
    """حزمة ماوس/كيبورد/نص -> dict نضيف أو None. التوكن بيتحقق منه اللي بينادي
    (زي حزمة الدراع بالظبط: LAN + توكن ربط صحيح، غير كده تجاهل كامل)."""
    try:
        d = json.loads(data.decode("utf-8"))
    except Exception:
        return None
    if not isinstance(d, dict):
        return None
    typ = d.get("t") or d.get("a2r")
    if typ not in ("padmouse", "padkey", "padtext"):
        return None
    tok = d.get("tok")
    if not isinstance(tok, str) or not tok:
        return None
    if typ == "padmouse":
        dx = _pad_num(d.get("dx", 0), -PAD_MOUSE_MAX, PAD_MOUSE_MAX)
        dy = _pad_num(d.get("dy", 0), -PAD_MOUSE_MAX, PAD_MOUSE_MAX)
        wheel = _pad_num(d.get("wheel", 0), -PAD_WHEEL_MAX, PAD_WHEEL_MAX)
        btn = d.get("btn")
        down = d.get("down")
        # حدث زرار بس لو btn رقم صحيح وdown بوليان صريح — حزمة حركة شايلة
        # btn/down افتراضيين مبتعملش كليك، والانتقال بس هو اللي بيتنفذ (في Pad)
        if isinstance(btn, bool) or btn not in (0, 1, 2) or not isinstance(down, bool):
            btn, down = None, None
        else:
            btn = int(btn)
        return {"tok": tok, "kind": "mouse",
                "dx": int(round(dx)) if dx is not None else 0,
                "dy": int(round(dy)) if dy is not None else 0,
                "wheel": wheel if wheel is not None else 0.0,
                "btn": PAD_MOUSE_BUTTONS[btn] if btn is not None else None,
                "down": down}
    if typ == "padkey":
        key = str(d.get("key") or "").strip().lower()
        key = PAD_KEY_ALIASES.get(key, key)
        if key not in VK and not (len(key) == 1 and key.isascii() and key.isalnum()):
            return None
        down = d.get("down")
        return {"tok": tok, "kind": "key", "key": key,
                "down": down if isinstance(down, bool) else None}
    text = d.get("text")
    if not isinstance(text, str):
        return None
    # قصّ الطول + شيل حروف التحكم (سطر جديد وتاب بس اللي يعدّوا)
    text = "".join(ch for ch in text[:PAD_TEXT_MAX]
                   if ch in "\n\t" or ord(ch) >= 0x20 and ord(ch) != 0x7F)
    return {"tok": tok, "kind": "text", "text": text}


# تعريف الدراع الافتراضي ViGEmBus 1.22.0 (Nefarius Software Solutions e.U.) مضمّن جوه
# الـexe: ملف التثبيت الرسمي + نص ترخيصه. الترخيص BSD-3-Clause بيسمح بإعادة التوزيع
# بشرط نص الحقوق والترخيص يفضل معاه (ViGEmBus-LICENSE.txt مضمّن جنبه في البناء).
VIGEM_INSTALLER = "ViGEmBus_1.22.0_x64_x86_arm64.exe"
VIGEM_SHA256 = "89220a7865076b342892f98865f3499fb7c4cfd673159e89d352c360fd014c6a"
VIGEM_PARAMS = "/exenoui /qn /norestart"  # تثبيت صامت من غير شبابيك (Advanced Installer)


def vigem_bundled_path(dirs=None):
    """مكان ملف تثبيت التعريف المضمّن (جوه exe PyInstaller أو جنب السكربت) أو None."""
    if dirs is None:
        dirs = [getattr(sys, "_MEIPASS", None),
                os.path.dirname(os.path.abspath(__file__)),
                os.path.dirname(os.path.abspath(sys.argv[0])) if sys.argv else None]
    for d in dirs:
        if d:
            cand = os.path.join(d, VIGEM_INSTALLER)
            if os.path.isfile(cand):
                return cand
    return None


def vigem_sha_ok(path):
    """التحقق من بصمة ملف التثبيت قبل تشغيله — ملف متغير ما يشتغلش أبدًا."""
    import hashlib
    try:
        h = hashlib.sha256()
        with open(path, "rb") as f:
            for chunk in iter(lambda: f.read(1024 * 1024), b""):
                h.update(chunk)
        return h.hexdigest() == VIGEM_SHA256
    except Exception:
        return False


def vigem_installed():
    """التعريف متثبت فعلًا؟ خدمة ViGEmBus في الريجستري أو ملف التعريف نفسه."""
    if not IS_WIN:
        return False
    try:
        import winreg
        with winreg.OpenKey(winreg.HKEY_LOCAL_MACHINE,
                            r"SYSTEM\CurrentControlSet\Services\ViGEmBus"):
            return True
    except Exception:
        pass
    root = os.environ.get("SystemRoot", r"C:\Windows")
    return os.path.isfile(os.path.join(root, "System32", "drivers", "ViGEmBus.sys"))


class Pad:
    """استقبال حالة الدراعات وتنفيذها على دراعات افتراضية — لحد أربعة لعيبة في نفس الوقت،
    كل موبايل (توكن+عنوان) خانة لاعب 1-4 وجلسة لوحده ودراع افتراضي لوحده وتصفير مستقل
    عند انقطاعه، والخامس بياخد رد padfull صريح. اهتزاز اللعبة بيرجع لموبايل صاحب كل
    دراع (vgamepad register_notification). وعلى نفس البورت ماوس وكيبورد من الموبايل
    (padmouse/padkey/padtext) من غير خانة لاعب. كل حاجة اختيارية ومحمية: أي عطل هنا
    مبيوقعش باقي A2R PC."""
    driver_ok = False
    driver_why = "لسه ما اتفحصش"
    last_at = 0.0       # آخر حزمة صحيحة من أي لاعب (epoch) — للتوافق والحالة العامة
    device = ""         # اسم آخر موبايل متصل
    _pads = [None] * PAD_MAX_PLAYERS   # دراع افتراضي لكل لاعب (index = player-1)
    _vg = None
    _sessions = {}      # (tok, ip) -> {player, device, last_at, addr, state, rumble, rumble_at}
    _input_sessions = {}  # (tok, ip) -> {device, last_at, buttons:set, keys:set} الممسوك دلوقتي
    _state = pad_zero()  # حالة لاعب 1 (للتوافق مع الاختبارات القديمة)
    _lock = threading.RLock()
    _warned = False
    _retry_at = 0.0
    _install_tried = False  # محاولة تثبيت التعريف مرة واحدة بس في كل تشغيل
    _installing = False
    _sock = None        # سوكيت الرد (pong/اهتزاز) — نفس سوكيت الاستقبال

    # ---------------------------------------------------------- الدراع الافتراضي
    @classmethod
    def _install_driver(cls):
        """يثبّت تعريف ViGEmBus المضمّن لوحده (خيط خلفي، مرة واحدة في التشغيل).
        موافقة ويندوز/الأدمن بتظهر مرة واحدة ودي طبيعية. أي فشل = رسالة عربية
        واضحة وباقي البرنامج شغال، ومفيش محاولات متكررة تزعج المستخدم."""
        with cls._lock:
            if cls._install_tried or cls._installing or not IS_WIN:
                return
            cls._install_tried = True
            cls._installing = True
        try:
            if vigem_installed():
                return
            src = vigem_bundled_path()
            if not src or not vigem_sha_ok(src):
                cls.driver_why = ("تعريف الدراع الافتراضي (ViGEmBus) مش متثبت، وملف "
                                  "تثبيته مش موجود جوه البرنامج — حدّث A2R PC لآخر نسخة.")
                log("دراع اللعب: " + cls.driver_why)
                return
            # نسخة في مجلد ثابت (مش Temp: الأنتي فايروس بيحجز الملفات التنفيذية هناك)
            dst_dir = os.path.join(APP_DIR, "driver")
            os.makedirs(dst_dir, exist_ok=True)
            dst = os.path.join(dst_dir, VIGEM_INSTALLER)
            shutil.copyfile(src, dst)
            if not vigem_sha_ok(dst):
                cls.driver_why = "ملف تثبيت تعريف الدراع ما عدّاش فحص السلامة، فما اتشغّلش."
                log("دراع اللعب: " + cls.driver_why)
                return
            cls.driver_why = ("بيتثبت تعريف الدراع الافتراضي (ViGEmBus) دلوقتي — "
                              "وافق على موافقة ويندوز لو ظهرت، مرة واحدة بس.")
            log("دراع اللعب: " + cls.driver_why)
            code = cls._run_elevated(dst, VIGEM_PARAMS)
            if code in (0, 3010, 1641) or vigem_installed():
                cls._retry_at = 0.0
                if code in (3010, 1641):
                    cls.driver_why = ("تعريف الدراع اتثبت ومحتاج إعادة تشغيل الكمبيوتر "
                                      "مرة واحدة علشان الدراع يشتغل.")
                    log("دراع اللعب: " + cls.driver_why)
                else:
                    log("دراع اللعب: تعريف ViGEmBus اتثبت ✓")
                cls._ensure_driver(1)
            elif code == 1223:  # المستخدم رفض موافقة ويندوز
                cls.driver_why = ("تثبيت تعريف الدراع الافتراضي (ViGEmBus) اتلغى عند "
                                  "موافقة ويندوز — اقفل A2R PC وافتحه تاني ووافق "
                                  "علشان الدراع يشتغل.")
                log("دراع اللعب: " + cls.driver_why)
            else:
                cls.driver_why = ("تثبيت تعريف الدراع الافتراضي (ViGEmBus) فشل "
                                  "(كود %s) — جرّب تقفل A2R PC وتفتحه تاني، وباقي "
                                  "البرنامج شغال عادي." % code)
                log("دراع اللعب: " + cls.driver_why)
        except Exception as e:
            cls.driver_why = ("تثبيت تعريف الدراع الافتراضي (ViGEmBus) فشل: %s — "
                              "باقي البرنامج شغال عادي." % str(e)[:100])
            log("دراع اللعب: " + cls.driver_why)
        finally:
            cls._installing = False

    @staticmethod
    def _run_elevated(path, params):
        """تشغيل ملف التثبيت بصلاحيات أدمن (ShellExecuteEx runas) واستنى يخلص.
        بيرجع كود الخروج، و1223 لو المستخدم رفض موافقة ويندوز."""
        import ctypes
        from ctypes import wintypes

        class SHELLEXECUTEINFOW(ctypes.Structure):
            _fields_ = [("cbSize", wintypes.DWORD), ("fMask", ctypes.c_ulong),
                        ("hwnd", wintypes.HWND), ("lpVerb", wintypes.LPCWSTR),
                        ("lpFile", wintypes.LPCWSTR), ("lpParameters", wintypes.LPCWSTR),
                        ("lpDirectory", wintypes.LPCWSTR), ("nShow", ctypes.c_int),
                        ("hInstApp", wintypes.HINSTANCE), ("lpIDList", ctypes.c_void_p),
                        ("lpClass", wintypes.LPCWSTR), ("hkeyClass", wintypes.HKEY),
                        ("dwHotKey", wintypes.DWORD), ("hIcon", wintypes.HANDLE),
                        ("hProcess", wintypes.HANDLE)]

        SEE_MASK_NOCLOSEPROCESS = 0x00000040
        info = SHELLEXECUTEINFOW()
        info.cbSize = ctypes.sizeof(info)
        info.fMask = SEE_MASK_NOCLOSEPROCESS
        info.lpVerb = "runas"
        info.lpFile = path
        info.lpParameters = params
        info.nShow = 0  # SW_HIDE: التثبيت صامت أصلًا، موافقة ويندوز بس اللي تظهر
        shell32 = ctypes.windll.shell32
        if not shell32.ShellExecuteExW(ctypes.byref(info)):
            err = ctypes.get_last_error()
            return err if err else -1
        kernel32 = ctypes.windll.kernel32
        kernel32.WaitForSingleObject(info.hProcess, 10 * 60 * 1000)
        code = wintypes.DWORD(0)
        kernel32.GetExitCodeProcess(info.hProcess, ctypes.byref(code))
        kernel32.CloseHandle(info.hProcess)
        return int(code.value)

    @classmethod
    def _ensure_driver(cls, player=1):
        """بيعمل الدراع الافتراضي للاعب أول ما يحتاجه، وبيحاول تاني كل 10 ثواني لو التعريف ناقص
        (علشان لو اتثبت والبرنامج شغال يشتغل من غير إعادة تشغيل)."""
        idx = player - 1
        if cls._pads[idx] is not None:
            return True
        if time.time() < cls._retry_at:
            return False
        try:
            import vgamepad as vg
            cls._vg = vg
            pad = vg.VX360Gamepad()
            cls._pads[idx] = pad
            # اهتزاز اللعبة: اللعبة تهز الدراع الافتراضي -> نبعت للموبايل صاحب الجلسة دي
            try:
                pad.register_notification(
                    callback_function=lambda client, target, large, small, led, user_data, p=player:
                        cls._on_rumble(p, large, small))
            except Exception:
                pass  # نسخة vgamepad من غير notification: اللعب شغال، الاهتزاز بس مش هيوصل
            cls.driver_ok = True
            cls.driver_why = ""
            log("دراع اللعب جاهز ✓ (دراع Xbox افتراضي للاعب %d)" % player)
            return True
        except Exception as e:
            cls._retry_at = time.time() + 10  # إعادة المحاولة بعد فشل بس (مش بعد نجاح لاعب تاني)
            cls._pads[idx] = None
            if not any(cls._pads):
                cls.driver_ok = False
            if IS_WIN and not vigem_installed() and not cls._install_tried:
                # أول مرة والتعريف مش موجود: البرنامج يثبته لوحده من الملف المضمّن
                cls.driver_why = ("تعريف الدراع الافتراضي (ViGEmBus) مش متثبت — "
                                  "A2R PC هيثبته لوحده دلوقتي، وافق على موافقة "
                                  "ويندوز لو ظهرت (مرة واحدة بس).")
                threading.Thread(target=cls._install_driver, daemon=True,
                                 name="a2r-vigem-install").start()
            elif not cls._installing:
                cls.driver_why = ("الدراع الافتراضي (ViGEmBus) مش جاهز دلوقتي (%s) — لو التعريف "
                                  "لسه بيتثبت استنى ثواني، وباقي البرنامج شغال عادي."
                                  % str(e)[:80])
            if not cls._warned:
                cls._warned = True
                log("دراع اللعب: " + cls.driver_why)
            return False

    @classmethod
    def _send(cls, addr, obj):
        """رد UDP للموبايل (pong/اهتزاز/اكتمل). من غير سوكيت (اختبارات) = تجاهل بهدوء."""
        if cls._sock is None or not addr:
            return False
        try:
            cls._sock.sendto(json.dumps(obj).encode("utf-8"), addr)
            return True
        except Exception:
            return False

    @classmethod
    def _session_for_player(cls, player):
        for s in cls._sessions.values():
            if s["player"] == player:
                return s
        return None

    @classmethod
    def _on_rumble(cls, player, large, small):
        """callback من vgamepad (خيط التعريف): ابعت الاهتزاز لموبايل اللاعب ده بس.
        بنخنق التكرار (نفس القيمة أو أسرع من 30ms) بس وقفة الاهتزاز (0,0) بتتبعت دايمًا."""
        try:
            pkt = pad_rumble_packet(large, small, player)
            with cls._lock:
                s = cls._session_for_player(player)
                if s is None:
                    return
                now = time.time()
                same = s.get("rumble") == (pkt["large"], pkt["small"])
                if same and (pkt["large"] or pkt["small"]):
                    if now - s.get("rumble_at", 0) < 0.25:
                        return  # نبضة تذكير كل ربع ثانية بس لو الاهتزاز مكمل
                elif now - s.get("rumble_at", 0) < 0.03 and (pkt["large"] or pkt["small"]):
                    return
                s["rumble"] = (pkt["large"], pkt["small"])
                s["rumble_at"] = now
                addr = s.get("addr")
            cls._send(addr, pkt)
        except Exception:
            pass

    # ---------------------------------------------------------- الجلسات
    @classmethod
    def _assign(cls, key, device, addr):
        """جلسة جديدة لأقل رقم لاعب فاضي، أو None لو اللاعبين اكتملوا."""
        used = {s["player"] for s in cls._sessions.values()}
        for player in range(1, PAD_MAX_PLAYERS + 1):
            if player not in used:
                cls._sessions[key] = {"player": player, "device": device,
                                      "last_at": time.time(), "addr": addr,
                                      "state": pad_zero(), "rumble": (0, 0),
                                      "rumble_at": 0.0}
                log("دراع اللعب: %s بقى لاعب %d" % (device, player))
                return cls._sessions[key]
        return None

    @classmethod
    def apply(cls, st, player=1):
        """ينفّذ الحالة على الدراع الافتراضي بتاع اللاعب. بيرجع True لو اتنفذت فعلًا."""
        with cls._lock:
            if player == 1:
                cls._state = dict(st)
            if not cls._ensure_driver(player):
                return False
            try:
                x = pad_xbox_state(st)
                pad, vg = cls._pads[player - 1], cls._vg
                pad.reset()
                for name in x["buttons"]:
                    pad.press_button(button=getattr(vg.XUSB_BUTTON, name))
                pad.left_joystick_float(x_value_float=x["lx"], y_value_float=x["ly"])
                pad.right_joystick_float(x_value_float=x["rx"], y_value_float=x["ry"])
                pad.left_trigger_float(value_float=x["lt"])
                pad.right_trigger_float(value_float=x["rt"])
                pad.update()
                return True
            except Exception as e:
                cls._pads[player - 1] = None
                if not any(cls._pads):
                    cls.driver_ok = False
                cls.driver_why = "الدراع الافتراضي وقف: %s" % str(e)[:120]
                return False

    @classmethod
    def _zero_pad(cls, player):
        pad = cls._pads[player - 1]
        if pad is not None:
            try:
                pad.reset()
                pad.update()
            except Exception:
                cls._pads[player - 1] = None
                if not any(cls._pads):
                    cls.driver_ok = False

    @classmethod
    def release_all(cls, player=None):
        """تصفير فوري: مفيش زرار يفضل معلّق بعد فصل الموبايل.
        player=None يصفّر الكل، ورقم لاعب يصفّر جلسته هو بس ويحرر مكانه."""
        with cls._lock:
            if player is None:
                for p in range(1, PAD_MAX_PLAYERS + 1):
                    cls._zero_pad(p)
                cls._sessions.clear()
                cls._state = pad_zero()
                cls.device = ""
                cls.last_at = 0.0
                for key in list(cls._input_sessions):
                    cls._release_input(key)
                return
            for key in [k for k, s in cls._sessions.items() if s["player"] == player]:
                del cls._sessions[key]
            cls._zero_pad(player)
            if player == 1:
                cls._state = pad_zero()
            if not cls._sessions:
                cls.device = ""
                cls.last_at = 0.0

    # ---------------------------------------------------------- ماوس وكيبورد
    @classmethod
    def _release_input(cls, key):
        """ارفع كل اللي الموبايل ده ماسكه (أزرار ماوس + مفاتيح) وامسح جلسته —
        فصل/سكوت طويل ميسيبش ctrl أو زرار ماوس معلّق على الكمبيوتر."""
        with cls._lock:
            s = cls._input_sessions.pop(key, None)
        if not s:
            return
        for b in sorted(s["buttons"]):
            try:
                do_input({"t": "up", "b": b, "n": 1})
            except Exception:
                pass
        for k in sorted(s["keys"]):
            try:
                do_input({"t": "keyup", "k": k})
            except Exception:
                pass

    @classmethod
    def _handle_input(cls, data, ip, port=None):
        """حزمة padmouse/padkey/padtext. نفس قاعدة الدراع: LAN + توكن ربط صحيح
        وإلا تجاهل كامل — ومن غير خانة لاعب (الماوس مش لاعب). بيرجع True لو اتنفذت.
        الانتقال بس بيتنفذ: حزمة مكررة أو حركة شايلة down=false من غير ضغطة قبلها
        مبتعملش كليك ولا بترفع زرار حد تاني ماسكه."""
        ev = pad_input_parse(data)
        if ev is None or State.pairing is None or not State.pairing.ok(ev["tok"]):
            return False
        key = (ev["tok"], ip)
        device = State.pairing.tokens.get(ev["tok"], "الموبايل")
        cmds, undo = [], []
        with cls._lock:
            s = cls._input_sessions.setdefault(
                key, {"device": device, "last_at": 0.0, "buttons": set(), "keys": set()})
            s["device"] = device
            s["last_at"] = time.time()
            State.seen[ev["tok"]] = s["last_at"]
            if ev["kind"] == "mouse":
                if ev["dx"] or ev["dy"]:
                    cmds.append({"t": "move", "dx": ev["dx"], "dy": ev["dy"]})
                if ev["btn"] is not None:
                    if ev["down"] and ev["btn"] not in s["buttons"]:
                        s["buttons"].add(ev["btn"])
                        cmds.append({"t": "down", "b": ev["btn"], "n": 1})
                        undo.append(("buttons", ev["btn"], True))
                    elif not ev["down"] and ev["btn"] in s["buttons"]:
                        s["buttons"].discard(ev["btn"])
                        cmds.append({"t": "up", "b": ev["btn"], "n": 1})
                        undo.append(("buttons", ev["btn"], False))
                if ev["wheel"]:
                    # نقرة العجلة = 120 وحدة ويندوز، وscroll عندنا بيضرب في 40
                    # والموجب عنده لتحت — فبنعكس الإشارة ونضرب في 3
                    dy = -int(round(ev["wheel"] * 3))
                    if dy:
                        cmds.append({"t": "scroll", "dy": dy, "dx": 0})
            elif ev["kind"] == "key":
                if ev["down"] is None:  # دوسة كاملة
                    cmds.append({"t": "keydown", "k": ev["key"]})
                    cmds.append({"t": "keyup", "k": ev["key"]})
                elif ev["down"] and ev["key"] not in s["keys"]:
                    s["keys"].add(ev["key"])
                    cmds.append({"t": "keydown", "k": ev["key"]})
                    undo.append(("keys", ev["key"], True))
                elif not ev["down"] and ev["key"] in s["keys"]:
                    s["keys"].discard(ev["key"])
                    cmds.append({"t": "keyup", "k": ev["key"]})
                    undo.append(("keys", ev["key"], False))
            elif ev["text"]:
                cmds.append({"t": "text", "s": ev["text"]})
        try:
            for c in cmds:
                do_input(c)
        except Exception:
            # ويندوز رفض الإدخال (شباك أدمن/قفل): رجّع حالة الممسوك زي ما كانت
            # علشان إعادة المحاولة بعد ما الشباك يتقفل تشتغل، ومتعلّقش حالة وهمية
            with cls._lock:
                s = cls._input_sessions.get(key)
                if s is not None:
                    for field, name, added in undo:
                        (s[field].discard if added else s[field].add)(name)
            return False
        return True

    @classmethod
    def handle(cls, data, ip, port=None):
        """حزمة واحدة من الشبكة. بيرجع True لو اتقبلت (LAN + توكن ربط صحيح + فيه مكان لاعب)."""
        if not is_lan(ip):
            return False
        pkt = pad_parse(data)
        if pkt is None:
            return cls._handle_input(data, ip, port)
        if State.pairing is None or not State.pairing.ok(pkt["tok"]):
            return False
        addr = (ip, port) if port else None
        device = State.pairing.tokens.get(pkt["tok"], "الموبايل")
        key = (pkt["tok"], ip)
        with cls._lock:
            s = cls._sessions.get(key)
            if s is None and not pkt["bye"]:
                s = cls._assign(key, device, addr)
                if s is None:
                    # الخانات اكتملت: بلّغ الموبايل الخامس صراحة بدل التجاهل الصامت
                    cls._send(addr, {"a2r": "padfull", "players": PAD_MAX_PLAYERS,
                                     "max": PAD_MAX_PLAYERS,
                                     "why": "اللاعبين اكتملوا (%d) — استنى حد يفصل وبعدين جرّب تاني"
                                            % PAD_MAX_PLAYERS})
                    return False
            if s is not None:
                s["last_at"] = time.time()
                s["device"] = device
                if addr:
                    s["addr"] = addr
                player = s["player"]
            else:
                player = 0
            cls.last_at = time.time()
            cls.device = device
            State.seen[pkt["tok"]] = cls.last_at
        if pkt["ping"]:
            cls._send(addr, {"a2r": "padpong", "t": pkt["t"], "player": player,
                             "players": len(cls._sessions), "max": PAD_MAX_PLAYERS,
                             "driver": cls.driver_ok})
            return True
        if pkt["bye"]:
            if player:
                cls.release_all(player)
            cls._release_input(key)  # فصل صريح: ارفع أي ماوس/مفاتيح الموبايل ماسكها كمان
            return True
        with cls._lock:
            s = cls._sessions.get(key)
            if s is not None:
                s["state"] = dict(pkt["state"])
        cls.apply(pkt["state"], player)
        return True

    @classmethod
    def status(cls, tok=None):
        now = time.time()
        with cls._lock:
            players = []
            for s in sorted(cls._sessions.values(), key=lambda x: x["player"]):
                ago = now - s["last_at"]
                players.append({"player": s["player"], "device": s["device"],
                                "connected": ago <= PAD_TIMEOUT,
                                "last_ago": round(ago, 1)})
            mine = 0
            if tok:
                for (t, _ip), s in cls._sessions.items():
                    if t == tok:
                        mine = s["player"]
                        break
            ago = now - cls.last_at if cls.last_at else None
            used = {p["player"] for p in players}
            inputs = [{"device": s["device"],
                       "last_ago": round(now - s["last_at"], 1),
                       "buttons": sorted(s["buttons"]), "keys": sorted(s["keys"])}
                      for s in cls._input_sessions.values()
                      if now - s["last_at"] <= PAD_INPUT_TIMEOUT]
            return {"pad": True, "port": PAD_PORT, "driver": cls.driver_ok,
                    "why": "" if cls.driver_ok else cls.driver_why,
                    "connected": any(p["connected"] for p in players),
                    "device": cls.device,
                    "last_ago": round(ago, 1) if ago is not None else None,
                    "players": len(players), "max_players": PAD_MAX_PLAYERS,
                    "player": mine, "sessions": players,
                    "free_slots": [p for p in range(1, PAD_MAX_PLAYERS + 1) if p not in used],
                    "input": True, "input_devices": inputs}

    @classmethod
    def _watchdog(cls):
        """كل جلسة ساكتة أكتر من PAD_TIMEOUT تتصفّر لوحدها وتحرر خانة اللاعب.
        وجلسة ماوس/كيبورد ساكتة أكتر من PAD_INPUT_TIMEOUT ترفع اللي ماسكاه."""
        now = time.time()
        stale = [s["player"] for s in list(cls._sessions.values())
                 if now - s["last_at"] > PAD_TIMEOUT]
        for player in stale:
            cls.release_all(player)
        for key in [k for k, s in list(cls._input_sessions.items())
                    if now - s["last_at"] > PAD_INPUT_TIMEOUT]:
            cls._release_input(key)

    @classmethod
    def loop(cls):
        while True:
            try:
                s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
                s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
                s.bind(("", PAD_PORT))
                s.settimeout(0.2)
                cls._sock = s
                while True:
                    try:
                        data, addr = s.recvfrom(4096)
                        cls.handle(data, addr[0], addr[1])
                    except socket.timeout:
                        pass
                    except Exception:
                        pass
                    cls._watchdog()
            except Exception:
                cls._sock = None
                time.sleep(2)

    @classmethod
    def start(cls):
        threading.Thread(target=cls.loop, daemon=True, name="a2r-pad").start()
        # فحص التعريف بدري في الخلفية علشان الحالة تبقى صادقة من أول /hello
        threading.Thread(target=cls._ensure_driver, daemon=True, name="a2r-pad-drv").start()


# ---------------------------------------------------------------- نقل Link: نقل الملفات مع A2R Link (بروتوكول 2 — نفس اللي في آخر A2R Link)
# الكمبيوتر بيظهر في رادار A2R Link (بيرد على «A2R-LINK?» على UDP 47811) وبيستقبل/يبعت بنفس البروتوكول:
#   POST /x2/offer {from, fid, files:[{n,r,s,fp}], tt?} → {id, pk, state}   (من غير توكن — شبكة البيت بس، والقبول من الشباك)
#   GET  /x2/status?id&pk → {state, pos, left, key?, have:[..], trust?}
#   POST /x2/data?id&key&i&off (البايتات من off) — «كمّل من مكانه»
#   POST /x2/cancel?id&pk
# «اقبل دايمًا» مربوطة بـ id الجهاز الثابت (fid) + سر بيتعمل وقت أول قبول — مش بالاسم ولا الـ IP.
# صادر A2R Home (/outbox) زي ما هو — ده طريق تاني منفصل.
import hashlib
import hmac

X2_XV = 2
X2_CAPS = "multi,cancel,resume,folder,trust,queue,pad,pad4,padinput"
LINK_UDP = 47811
LINK_HTTP = 47810
HOME_HTTP = 47812  # A2R Home (ملفات التلفون PF1)
X2_MAX_FILES = 2000
# حد حجم الملف 1 تيرا (كان 8 جيجا — أيزو 8.43 جيجا كان بيترفض في الـ offer قبل ما يظهر
# شباك القبول أصلًا، والموبايل يقول «اتقطع» عند 0 بايت). الحد العملي هو مساحة القرص.
X2_MAX_FILE = 1024 * 1024 * 1024 * 1024  # 1 تيرا
X2_MAX_BODY = 512 * 1024
X2_ASK_S = 300.0  # 5 دقايق لقبول الطلب (كانت 100 ثانية) — والعد التنازلي باين في الشباك، وانتهاؤه بيطلع إشعار
X2_QUEUE_S = 600.0
X2_IDLE_S = 1800.0
X2_GONE_S = 30.0
X2_KEEP_S = 180.0
X2_MAX_WAITING = 12
LINK_MAGIC = b"A2R-LINK?"

_X2BAD = re.compile(r'[\x00-\x1f\x7f"*:|<>?\\/]')


def x2_hex(n):
    return secrets.token_hex(n)


def x2_sha1(s):
    return hashlib.sha1(s.encode("utf-8")).hexdigest()


def x2_sha256(s):
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def x2_eq(a, b):
    return hmac.compare_digest((a or "").encode("utf-8"), (b or "").encode("utf-8"))


def _win_ok(seg):
    stem = seg.split(".")[0].upper()
    return ("_" + seg) if stem in _RESERVED else seg


def x2_name(n0):
    """اسم ملف آمن (من غير مسار) — نفس قواعد Link + أسامي ويندوز الممنوعة"""
    n = (n0 or "").replace("\\", "/").split("/")[-1]
    n = _X2BAD.sub("", n).strip().strip(".").strip()
    if not n:
        n = "file"
    if len(n) > 90:
        dot = n.rfind(".")
        n = (n[:90 - (len(n) - dot)] + n[dot:]) if (dot > 0 and len(n) - dot < 12) else n[:90]
    return _win_ok(n)


def x2_rel(r0):
    """فولدر جوه Downloads\\A2R: «..» = مرفوض (None)، 8 مستويات و200 حرف بالكتير"""
    if not r0:
        return ""
    if len(r0) > 1000:
        return None
    out = []
    for raw in r0.replace("\\", "/").split("/"):
        t = raw.strip()
        if not t or t == ".":
            continue
        if ".." in t and set(t.replace(" ", "")) == {"."}:
            return None
        s = _X2BAD.sub("", t).strip().strip(".").strip()
        if not s:
            continue
        s = s[:60].strip()
        out.append(_win_ok(s))
    if len(out) > 8:
        return None
    j = "/".join(out)
    return None if len(j) > 200 else j


def x2_from(s):
    t = re.sub(r"[\x00-\x1f\x7f]", " ", s or "").strip()[:30]
    return t or "جهاز"


def x2_id(s):
    t = (s or "").strip()
    return t if re.fullmatch(r"[0-9A-Za-z_-]{4,64}", t) else ""


def x2_part_key(fid, rel, name, size, fp):
    return x2_sha1("%s|%s|%s|%d|%s" % (fid, rel, name, size, fp))


class X2File:
    def __init__(self, n, r, s, fp):
        self.n, self.r, self.s, self.fp = n, r, s, fp
        self.pk = ""
        self.have = 0
        self.done = False
        self.saved = ""
        self.path = ""


class X2In:
    def __init__(self, oid, pk, key, fid, frm, ip, files, created):
        self.id, self.pk, self.key, self.fid, self.frm, self.ip = oid, pk, key, fid, frm, ip
        self.files = files
        self.created = created
        self.state = "queued"
        self.ask_at = 0.0
        self.last_seen = created
        self.trust_tok = None
        self.auto = False
        self.busy = False
        self.cancel_flag = False
        self.end_at = 0.0
        self.why = ""
        self.start_at = 0.0
        self.speed = 0.0
        self._lb = -1
        self._lt = 0.0
        self.total = sum(f.s for f in files)
        self.ev = threading.Event()

    def got(self):
        return sum(min(f.have, f.s) for f in self.files)

    def done_count(self):
        return sum(1 for f in self.files if f.done)

    def deadline(self):
        return self.ask_at + X2_ASK_S

    def waiting(self):
        return self.state in ("queued", "asking")

    def ended(self):
        return self.state not in ("queued", "asking", "accepted")

    def rate(self, now):
        g = self.got()
        if self._lb < 0:
            self._lb, self._lt = g, now
            return
        dt = now - self._lt
        if dt >= 0.5:
            inst = (g - self._lb) / dt
            self.speed = inst if self.speed <= 0 else self.speed * 0.6 + inst * 0.4
            self._lb, self._lt = g, now

    def eta(self):
        return -1 if self.speed <= 1 else int((self.total - self.got()) / self.speed)


class X2DirStore:
    """الأجزاء الناقصة في <فولدر>\\.a2r_part — الملف الكامل بيتنقل لـ Downloads\\A2R\\<فولدر>\\<اسم>"""

    def __init__(self, base):
        self.base = base
        self.parts = os.path.join(base, ".a2r_part")
        self.lock = threading.Lock()

    def _pp(self, pk):
        if not re.fullmatch(r"[0-9a-f]{40}", pk):
            raise ValueError("bad_pk")
        return os.path.join(self.parts, pk + ".part")

    def part_size(self, pk):
        try:
            return os.path.getsize(self._pp(pk))
        except (OSError, ValueError):
            return -1

    def open(self, pk, f, off):
        os.makedirs(self.parts, exist_ok=True)
        if IS_WIN:
            try:
                ctypes.windll.kernel32.SetFileAttributesW(self.parts, 0x2)  # مستخبي
            except Exception:
                pass
        p = self._pp(pk)
        fh = open(p, "r+b" if os.path.exists(p) else "w+b", buffering=1024 * 1024)
        fh.truncate(off)
        fh.seek(off)
        return fh

    def finish(self, pk, f):
        with self.lock:
            d = os.path.join(self.base, *f.r.split("/")) if f.r else self.base
            if not inside(self.base, d):
                raise ValueError("outside")
            os.makedirs(d, exist_ok=True)
            dst = unique_path(d, f.n)
            if not inside(self.base, dst):
                raise ValueError("outside")
            os.replace(self._pp(pk), dst)
            return os.path.basename(dst), dst

    def drop(self, pk):
        try:
            os.remove(self._pp(pk))
        except (OSError, ValueError):
            pass

    def can_write(self):
        try:
            os.makedirs(self.base, exist_ok=True)
            return os.access(self.base, os.W_OK)
        except OSError:
            return False

    def purge(self, max_age=2 * 86400, now=None):
        now = now or time.time()
        try:
            for n in os.listdir(self.parts):
                p = os.path.join(self.parts, n)
                if n.endswith(".part") and now - os.path.getmtime(p) > max_age:
                    os.remove(p)
        except OSError:
            pass


class X2Recv:
    """المستقبل: الطابور + القرار + البايتات (نفس XRecv في Link)"""

    def __init__(self, store, now=time.time, trusted_get=None, trusted_set=None, on_ask=None, on_done=None, on_change=None):
        self.store = store
        self.now = now
        self.lock = threading.RLock()
        self.list = []
        self.trusted_get = trusted_get or (lambda: {})
        self.trusted_set = trusted_set or (lambda d: None)
        self.on_ask = on_ask or (lambda o: None)
        self.on_done = on_done or (lambda o: None)
        self.on_change = on_change or (lambda: None)

    def snapshot(self):
        with self.lock:
            return list(self.list)

    def asking(self):
        with self.lock:
            return next((o for o in self.list if o.state == "asking"), None)

    def get(self, oid):
        with self.lock:
            return next((o for o in self.list if o.id == oid), None)

    def queued_count(self):
        with self.lock:
            return sum(1 for o in self.list if o.state == "queued")

    def offer(self, j, ip):
        fa = j.get("files") if isinstance(j, dict) else None
        if not isinstance(fa, list) or not fa or len(fa) > X2_MAX_FILES:
            return 400, {"error": "bad_files"}
        fid = x2_id(str(j.get("fid") or ""))
        files, seen = [], set()
        for f in fa:
            if not isinstance(f, dict):
                return 400, {"error": "bad_files"}
            try:
                s = int(f.get("s", -1))
            except (TypeError, ValueError):
                return 400, {"error": "bad_size"}
            if s < 0 or s > X2_MAX_FILE:
                return 400, {"error": "bad_size",
                             "why": "حجم الملف أكبر من الحد المسموح (1 تيرا)" if s > X2_MAX_FILE else "حجم ملف غلط في الطلب"}
            r = x2_rel(str(f.get("r") or ""))
            if r is None:
                return 400, {"error": "bad_path"}
            n = x2_name(str(f.get("n") or ""))
            xf = X2File(n, r, s, str(f.get("fp") or "")[:64])
            pk = x2_part_key(fid or ("anon-" + ip), r, n, s, xf.fp)
            if not fid:
                pk = x2_sha1(pk + x2_hex(4))
            while pk in seen:
                pk = x2_sha1(pk + "#")
            seen.add(pk)
            xf.pk = pk
            files.append(xf)
        # مساحة القرص قبل شباك القبول: لو مش هتكفي نقولها صريحة بدل ما النقل يبدأ ويتقطع في النص.
        # اللي وصل قبل كده (.part) مش بيتحسب — الاستكمال محتاج اللي فاضل بس.
        need = sum(max(0, f.s - min(f.s, max(0, self.store.part_size(f.pk)))) for f in files)
        full = disk_full_body(need, getattr(self.store, "base", RECV_DIR))
        if full:
            return 507, full
        now = self.now()
        o = X2In(x2_hex(6), x2_hex(12), x2_hex(16), fid, x2_from(str(j.get("from") or "")), ip, files, now)
        tt = str(j.get("tt") or "")
        tr = self.trusted_get().get(fid) if fid else None
        if isinstance(tr, dict) and len(tt) >= 16 and x2_eq(tr.get("h", ""), x2_sha256(tt)):
            o.auto = True
            self._accept(o, now)
        with self.lock:
            if not o.auto and sum(1 for x in self.list if x.waiting()) >= X2_MAX_WAITING:
                return 503, {"error": "queue_full"}
            self.list.append(o)
        self.tick()
        if o.auto:
            self.on_change()
        return 200, {"id": o.id, "pk": o.pk, "state": o.state, "xv": X2_XV}

    def _accept(self, o, now):
        for f in o.files:
            ps = self.store.part_size(f.pk)
            if ps > f.s:
                self.store.drop(f.pk)
                f.have = 0
            else:
                f.have = max(0, ps)
            if f.s == 0 and not f.done:  # ملف فاضي: مفيش بايتات هتيجي
                try:
                    self.store.open(f.pk, f, 0).close()
                    f.saved, f.path = self.store.finish(f.pk, f)
                    f.done = True
                except Exception:
                    pass
        o.state = "accepted"
        o.last_seen = now

    def decide(self, oid, yes, trust=False):
        o = self.get(oid)
        if not o:
            return False
        now = self.now()
        with self.lock:
            if o.state not in ("asking", "queued"):
                return False
            if yes:
                self._accept(o, now)
                if trust and o.fid:
                    tok = x2_hex(24)
                    t = dict(self.trusted_get())
                    t[o.fid] = {"n": o.frm, "h": x2_sha256(tok), "at": int(now * 1000)}
                    self.trusted_set(t)
                    o.trust_tok = tok
            else:
                o.state = "rejected"
                o.end_at = now
        o.ev.set()
        if not yes:
            self.on_done(o)
        self.tick()
        self.on_change()
        return True

    def status(self, oid, pk, ip):
        o = self.get(oid)
        if not o:
            return 404, {"error": "gone"}
        if not x2_eq(o.pk, pk) or o.ip != ip:
            return 403, {"error": "bad_key"}
        o.last_seen = self.now()
        self.tick()
        r = {"state": o.state}
        if o.state == "queued":
            with self.lock:
                r["pos"] = [x for x in self.list if x.waiting()].index(o) if o in self.list else 0
        if o.state == "asking":
            r["left"] = int(max(0.0, o.deadline() - self.now()) * 1000)
        if o.state in ("accepted", "done"):
            r["key"] = o.key
            r["have"] = [f.s if f.done else f.have for f in o.files]
            if o.trust_tok:
                r["trust"] = o.trust_tok
            if o.auto:
                r["auto"] = True
        if o.why:
            r["why"] = o.why
        return 200, r

    def data(self, oid, key, i, off, ip, rfile, length):
        o = self.get(oid)
        if not o:
            return 404, {"error": "gone"}
        if o.ip != ip or not x2_eq(o.key, key):
            return 403, {"error": "no_offer"}
        if o.state != "accepted":
            return 409, {"error": "state", "state": o.state}
        if i < 0 or i >= len(o.files):
            return 400, {"error": "bad_index"}
        f = o.files[i]
        if f.done:
            return 200, {"ok": True, "have": f.s, "done": True}
        if off != f.have:
            return 409, {"error": "offset", "have": f.have}
        if length < 0 or off + length > f.s:
            return 400, {"error": "bad_length"}
        if not self.store.can_write():
            return 403, {"error": "no_storage_perm", "why": "الكمبيوتر مقدرش يكتب في فولدر الحفظ"}
        full = disk_full_body(length, getattr(self.store, "base", RECV_DIR))
        if full:
            o.why = "disk_full"
            full["have"] = f.have
            return 507, full
        with self.lock:
            if o.busy:
                return 409, {"error": "busy"}
            o.busy = True
        out = None
        try:
            t0 = self.now()
            if not o.start_at:
                o.start_at = t0
            o.last_seen = t0
            o.trust_tok = None
            out = self.store.open(f.pk, f, off)
            got, last_p = 0, 0.0
            while got < length:
                if o.cancel_flag:
                    raise IOError("cancelled")
                b = rfile.read(min(1024 * 1024, length - got))
                if not b:
                    break
                out.write(b)
                got += len(b)
                f.have = off + got
                t = self.now()
                o.last_seen = t
                if t - last_p >= 0.3:
                    last_p = t
                    o.rate(t)
            out.close()
            out = None
            if got < length:
                return 400, {"error": "short", "have": f.have,
                             "why": "النقل اتقطع — وصل %s من %s وهيكمل من مكانه" % (fmt_size(f.have), fmt_size(f.s))}
            if f.have == f.s:
                if self.store.part_size(f.pk) != f.s:
                    return 500, {"error": "save_failed", "have": f.have,
                                 "why": "الحجم اللي على القرص مش زي اللي اتبعت — جرّب تاني"}
                nm, p = self.store.finish(f.pk, f)
                f.saved, f.path, f.done = nm, p, True
                if all(x.done for x in o.files):
                    o.state = "done"
                    o.end_at = self.now()
                    self.on_done(o)
            o.rate(self.now())
            return 200, {"ok": True, "have": f.have, "done": f.done, "name": f.saved}
        except Exception as e:
            try:
                if out:
                    out.close()
            except Exception:
                pass
            if o.cancel_flag:
                return 409, {"error": "state", "state": "cancelled"}
            # خطأ كتابة (قرص اتملى مثلًا): الـ .part يفضل زي ما هو علشان الاستكمال، والسبب يرجع صريح
            code, body = write_error_body(e)
            if code == 507:
                o.why = body["error"]
            body["have"] = f.have
            return code, body
        finally:
            o.busy = False
            if o.cancel_flag:
                self._drop(o)
            self.on_change()

    def _drop(self, o):
        for f in o.files:
            if not f.done:
                self.store.drop(f.pk)
                f.have = 0

    def cancel(self, oid, by, pk=None, ip=None):
        o = self.get(oid)
        if not o:
            return 404, {"error": "gone"}
        if pk is not None and (not x2_eq(o.pk, pk) or o.ip != ip):
            return 403, {"error": "bad_key"}
        if not o.ended():
            o.cancel_flag = True
            o.state, o.why, o.end_at = "cancelled", by, self.now()
            o.ev.set()
            if not o.busy:
                self._drop(o)
            self.on_done(o)
        self.tick()
        self.on_change()
        return 200, {"ok": True, "state": o.state}

    def tick(self):
        now = self.now()
        new_ask, ended = None, []
        with self.lock:
            for o in self.list:
                if o.state == "queued":
                    if now - o.last_seen > X2_GONE_S:
                        o.state, o.why = "cancelled", "sender_gone"
                    elif now - o.created > X2_QUEUE_S:
                        o.state = "expired"
                elif o.state == "asking":
                    if now - o.last_seen > X2_GONE_S:
                        o.state, o.why = "cancelled", "sender_gone"
                    elif now >= o.deadline():
                        o.state, o.why = "expired", "no_answer"
                elif o.state == "accepted":
                    if not o.busy and all(f.done for f in o.files):
                        o.state = "done"
                    elif not o.busy and now - o.last_seen > X2_IDLE_S:
                        o.state, o.why = "expired", "idle"
                if o.ended() and not o.end_at:
                    o.end_at = now
                    o.ev.set()
                    ended.append(o)
            self.list = [o for o in self.list if not (o.ended() and now - o.end_at > X2_KEEP_S)]
            if not any(o.state == "asking" for o in self.list):
                q = next((o for o in self.list if o.state == "queued"), None)
                if q:
                    q.state, q.ask_at, new_ask = "asking", now, q
        for o in ended:
            self.on_done(o)
        if new_ask:
            self.on_ask(new_ask)
            self.on_change()
        elif ended:
            self.on_change()


def x2_route(rx, method, path, q, length, rfile, ip):
    """/x2/* → (كود، رد). None = مش مسار نقل."""
    if path == "/x2/offer":
        if method != "POST":
            return 405, {"error": "method"}
        if length <= 0 or length > X2_MAX_BODY:
            return 413, {"error": "too_big"}
        try:
            j = json.loads(rfile.read(length).decode("utf-8"))
        except Exception:
            return 400, {"error": "bad_json"}
        return rx.offer(j, ip)
    if path == "/x2/status":
        return rx.status(q.get("id", ""), q.get("pk", ""), ip)
    if path == "/x2/cancel":
        if length > 0:
            rfile.read(min(length, 4096))
        return rx.cancel(q.get("id", ""), "sender", q.get("pk", ""), ip)
    if path == "/x2/data":
        try:
            i, off = int(q.get("i", "-1")), int(q.get("off", "-1"))
        except ValueError:
            i, off = -1, -1
        if method != "POST" or i < 0 or off < 0:
            return 400, {"error": "bad_req"}
        return rx.data(q.get("id", ""), q.get("key", ""), i, off, ip, rfile, length)
    return None


# ---------- المرسل (الكمبيوتر ← موبايل عليه A2R Link) — الجديد بطلب واحد، والقديم (1.6.x) ملف ملف
class X2Src:
    def __init__(self, path, n, r, s, fp):
        self.path, self.n, self.r, self.s, self.fp = path, n, r, s, fp

    def open(self):
        return open(self.path, "rb")


def x2_sources(paths, max_files=X2_MAX_FILES):
    """ملفات + فولدرات كاملة (بفولدراتها) → قايمة X2Src"""
    out = []
    for p in paths:
        p = os.path.abspath(p)
        if os.path.isfile(p):
            st = os.stat(p)
            out.append(X2Src(p, x2_name(os.path.basename(p)), "", st.st_size, "m%d" % int(st.st_mtime)))
        elif os.path.isdir(p):
            root_name = os.path.basename(p.rstrip("\\/")) or "Folder"
            for dp, dns, fns in os.walk(p):
                dns[:] = sorted(d for d in dns if not d.startswith("."))
                relp = os.path.relpath(dp, p)
                depth = 0 if relp == "." else relp.count(os.sep) + 1
                if depth > 7:
                    dns[:] = []
                    continue
                rel = x2_rel(root_name + ("" if relp == "." else "/" + relp.replace(os.sep, "/")))
                if rel is None:
                    continue
                for fn in sorted(fns):
                    fpth = os.path.join(dp, fn)
                    try:
                        st = os.stat(fpth)
                    except OSError:
                        continue
                    out.append(X2Src(fpth, x2_name(fn), rel, st.st_size, "m%d" % int(st.st_mtime)))
                    if len(out) >= max_files:
                        return out
        if len(out) >= max_files:
            break
    return out


class X2Job:
    def __init__(self, peer, src, my_id, my_name, trust_tok=None, now=time.time, poll=1.0, retry_waits=(1, 2, 3, 4, 5)):
        self.peer = peer  # {host, port, xv, id, name}
        self.src = src
        self.my_id, self.my_name, self.trust_tok = my_id, my_name, trust_tok
        self.now = now
        self.poll = poll
        self.retry_waits = retry_waits
        self.id = x2_hex(5)
        self.state = "new"
        self.pos = -1
        self.left = 0
        self.speed = 0.0
        self.err = ""
        self.why = ""
        self.new_trust = None
        self.auto = False
        self.v1 = False
        self.sent = [0] * len(src)
        self.ok = [False] * len(src)
        self.ferr = [None] * len(src)
        self.total = sum(s.s for s in src)
        self._cancel = False
        self._oid = self._opk = self._okey = ""
        self._lb, self._lt = -1, 0.0
        self.on_change = None

    def got(self):
        return sum(self.sent)

    def done_count(self):
        return sum(1 for x in self.ok if x)

    def active(self):
        return self.state in ("new", "offering", "waiting", "sending")

    def eta(self):
        return -1 if self.speed <= 1 else int((self.total - self.got()) / self.speed)

    def cancel(self):
        self._cancel = True

    def _ping(self):
        t = self.now()
        g = self.got()
        if self._lb < 0:
            self._lb, self._lt = g, t
        elif t - self._lt >= 0.5:
            inst = (g - self._lb) / (t - self._lt)
            self.speed = inst if self.speed <= 0 else self.speed * 0.6 + inst * 0.4
            self._lb, self._lt = g, t
        if self.on_change:
            try:
                self.on_change(self)
            except Exception:
                pass

    def _conn(self, timeout):
        import http.client
        return http.client.HTTPConnection(self.peer["host"], int(self.peer.get("port") or LINK_HTTP), timeout=timeout)

    def _http(self, method, path, body=None, timeout=15):
        c = None
        try:
            c = self._conn(timeout)
            hdr = {"Content-Type": "application/json; charset=utf-8"} if body is not None else {}
            c.request(method, path, body=body, headers=hdr)
            r = c.getresponse()
            txt = r.read()
            try:
                j = json.loads(txt.decode("utf-8") or "{}")
            except Exception:
                j = {}
            return r.status, (j if isinstance(j, dict) else {})
        except Exception:
            return None
        finally:
            try:
                c and c.close()
            except Exception:
                pass

    def _sleep(self, s):
        t = 0.0
        while t < s and not self._cancel:
            time.sleep(min(0.1, s - t))
            t += 0.1

    def run(self):
        try:
            if int(self.peer.get("xv") or 0) >= 2:
                self._v2()
            else:
                self._v1()
        except Exception as e:
            self.state = "cancelled" if self._cancel else "failed"
            self.err = self.err or str(e)
        if self._cancel and self.state != "done":
            self.state = "cancelled"
        self._ping()

    def _v2(self):
        self.state = "offering"
        self._ping()
        body = {"from": self.my_name, "fid": self.my_id, "xv": X2_XV,
                "files": [{"n": s.n, "r": s.r, "s": s.s, "fp": s.fp} for s in self.src]}
        if self.trust_tok:
            body["tt"] = self.trust_tok
        r = self._http("POST", "/x2/offer", json.dumps(body, ensure_ascii=False).encode("utf-8"), 15)
        if self._cancel:
            self.state = "cancelled"
            return
        if r is None:
            self.state, self.err = "failed", "no_reply"
            return
        if r[0] == 404 and r[1].get("error") == "no_route":
            self.v1 = True
            return self._v1()
        if r[0] != 200:
            self.state = "failed"
            self.err = r[1].get("why") or r[1].get("error") or ("queue_full" if r[0] == 503 else "offer_%d" % r[0])
            return
        self._oid, self._opk = r[1].get("id", ""), r[1].get("pk", "")
        self.state = "waiting"
        self._ping()
        have = self._wait()
        if have is None:
            return
        self.state = "sending"
        for i, s in enumerate(self.src):
            self.sent[i] = min(int(have[i]) if i < len(have) else 0, s.s)
        self._ping()
        for i, s in enumerate(self.src):
            if self._cancel:
                break
            if self.sent[i] >= s.s and i < len(have) and have[i] >= s.s:
                self.ok[i] = True
                continue
            if not self._send_file(i):
                break
        if self._cancel:
            self._send_cancel()
            self.state = "cancelled"
            return
        if self.state == "sending":
            self.state = "done" if all(self.ok) else "failed"

    def _status(self):
        r = self._http("GET", "/x2/status?id=%s&pk=%s" % (self._oid, self._opk), None, 10)
        if r is None:
            return None
        if r[0] == 404:
            return {"state": "gone"}
        return r[1] if r[0] == 200 else None

    def _send_cancel(self):
        if self._oid:
            self._http("POST", "/x2/cancel?id=%s&pk=%s" % (self._oid, self._opk), b"", 5)

    def _wait(self):
        fails = 0
        while True:
            if self._cancel:
                self._send_cancel()
                self.state = "cancelled"
                return None
            s = self._status()
            if s is None:
                fails += 1
                if fails >= 12:
                    self.state, self.err = "failed", "no_reply"
                    return None
            else:
                fails = 0
                st = s.get("state")
                if st == "queued":
                    self.pos, self.left = int(s.get("pos", 0)), 0
                elif st == "asking":
                    self.pos, self.left = 0, int(s.get("left", 0))
                elif st in ("accepted", "done"):
                    self._okey = s.get("key", "")
                    self.auto = bool(s.get("auto"))
                    if s.get("trust"):
                        self.new_trust = s["trust"]
                    return [int(x) for x in (s.get("have") or [])]
                elif st == "rejected":
                    self.state = "rejected"
                    return None
                elif st == "expired":
                    self.state, self.why = "expired", s.get("why", "")
                    return None
                elif st == "cancelled":
                    self.state, self.why = "cancelled", "receiver"
                    return None
                else:
                    self.state, self.err = "failed", st or "gone"
                    return None
                self._ping()
            self._sleep(self.poll)

    def _send_file(self, i):
        tries = 0
        while not self._cancel:
            before = self.sent[i]
            res = self._post(i, self.sent[i])
            if res == "ok":
                self.ok[i] = True
                self._ping()
                return True
            if res == "cancelled":
                self.state, self.why = "cancelled", "receiver"
                return False
            if res == "fatal":
                self.state = "failed"
                return False
            if self._cancel:
                return False
            if self.sent[i] > before:
                tries = 0
            if tries >= len(self.retry_waits):
                self.state, self.err = "failed", self.err or "net"
                return False
            self._sleep(self.retry_waits[tries])
            tries += 1
            s = self._status()
            if s is None:
                continue
            st = s.get("state")
            if st == "accepted":
                h = s.get("have") or []
                self.sent[i] = min(int(h[i]) if i < len(h) else 0, self.src[i].s)
            elif st == "done":
                self.ok[i] = True
                return True
            elif st == "cancelled":
                self.state, self.why = "cancelled", "receiver"
                return False
            elif st in ("gone", "expired", "failed"):
                self.state, self.err = "failed", "gone"
                return False
        return False

    def _post(self, i, off):
        s = self.src[i]
        n = s.s - off
        c = None
        try:
            fh = s.open()
        except OSError:
            self.err = self.ferr[i] = "no_source"
            return "fatal"
        try:
            fh.seek(off)
            c = self._conn(60)
            c.putrequest("POST", "/x2/data?id=%s&key=%s&i=%d&off=%d" % (self._oid, self._okey, i, off))
            c.putheader("Content-Type", "application/octet-stream")
            c.putheader("Content-Length", str(n))
            c.endheaders()
            if c.sock:
                tune_data_socket(c.sock)
            left = n
            while left > 0:
                if self._cancel:
                    raise IOError("cancelled")
                b = fh.read(min(1024 * 1024, left))
                if not b:
                    self.err = "file_changed"
                    return "fatal"
                c.send(b)
                left -= len(b)
                self.sent[i] = off + (n - left)
                self._ping()
            r = c.getresponse()
            try:
                j = json.loads(r.read().decode("utf-8") or "{}")
            except Exception:
                j = {}
            if r.status == 200:
                self.sent[i] = s.s
                return "ok"
            if r.status == 409 and j.get("state") == "cancelled":
                return "cancelled"
            if r.status == 409 and "have" in j:
                self.sent[i] = min(int(j["have"]), s.s)
                return "retry"
            if r.status == 409:
                return "retry"
            if r.status == 507 or j.get("error") in ("disk_full", "file_too_large_for_disk"):
                self.err = self.ferr[i] = j.get("why") or "disk_full"
                return "fatal"
            if r.status == 403 and j.get("error") == "no_storage_perm":
                self.err = self.ferr[i] = "no_storage_perm"
                return "fatal"
            if r.status in (403, 404):
                self.err = "gone"
                return "fatal"
            return "retry"
        except Exception:
            return "retry"
        finally:
            fh.close()
            try:
                c and c.close()
            except Exception:
                pass

    def _v1(self):
        """A2R Link قديم (1.6.x): طلب لكل ملف (قبول/رفض لكل واحد)، والفولدرات ملفات جنب بعض"""
        self.v1 = True
        any_ok = any_rej = False
        for i, s in enumerate(self.src):
            if self._cancel:
                break
            if s.s <= 0:
                self.ferr[i] = "empty"
                continue
            self.state = "waiting"
            self._ping()
            r = self._http("POST", "/file/offer", json.dumps({"name": s.n, "size": s.s, "from": self.my_name}, ensure_ascii=False).encode("utf-8"), 130)
            if self._cancel:
                break
            if r is None:
                self.ferr[i] = self.err = "no_reply"
                break
            if r[0] == 409:
                self.ferr[i] = self.err = "busy"
                continue
            if r[0] != 200:
                self.ferr[i] = "http_%d" % r[0]
                continue
            if not r[1].get("accept"):
                self.ferr[i] = "rejected"
                any_rej = True
                continue
            self.state = "sending"
            c = None
            try:
                c = self._conn(120)
                c.putrequest("POST", "/file?id=%s&key=%s&name=%s" % (r[1].get("id", ""), r[1].get("key", ""), quote(s.n)))
                c.putheader("Content-Type", "application/octet-stream")
                c.putheader("Content-Length", str(s.s))
                c.endheaders()
                with s.open() as fh:
                    tot = 0
                    while tot < s.s:
                        if self._cancel:
                            raise IOError("cancelled")
                        b = fh.read(min(1024 * 1024, s.s - tot))
                        if not b:
                            raise IOError("file_shrank")
                        c.send(b)
                        tot += len(b)
                        self.sent[i] = tot
                        self._ping()
                rr = c.getresponse()
                rr.read()
                if rr.status == 200:
                    self.ok[i], any_ok, self.sent[i] = True, True, s.s
                else:
                    self.ferr[i] = "http_%d" % rr.status
            except Exception:
                self.ferr[i] = "cancelled" if self._cancel else "net"
            finally:
                try:
                    c and c.close()
                except Exception:
                    pass
            self._ping()
        if self._cancel:
            self.state = "cancelled"
        elif all(self.ok):
            self.state = "done"
        elif not any_ok and any_rej and all(e in (None, "rejected") for e in self.ferr):
            self.state = "rejected"
        elif any_ok:
            self.state = "partial"
        else:
            self.state = "failed"


def _pf_capable(j):
    """التلفون بيعلن PF1؟ pf صريحة (1/true/"pf1") أو caps فيها pf — أشكال الإعلان
    ممكن تختلف بين Home وLink، فبنقبل أي شكل واضح منهم."""
    pf = j.get("pf")
    if pf is True or (isinstance(pf, (int, float)) and pf >= 1):
        return True
    if isinstance(pf, str) and pf.strip().lower() in ("1", "true", "yes", "pf", "pf1"):
        return True
    if isinstance(pf, dict) and pf:
        return True
    caps = j.get("caps")
    if isinstance(caps, str):
        toks = [t.strip().lower() for t in re.split(r"[,;| ]+", caps) if t.strip()]
        return any(t in ("pf", "pf1", "phonefiles", "phone-files") for t in toks)
    if isinstance(caps, (list, tuple)):
        return any(str(t).strip().lower() in ("pf", "pf1", "phonefiles", "phone-files") for t in caps)
    if isinstance(caps, dict):
        return bool(caps.get("pf") or caps.get("pf1"))
    return False


def x2_peer(j, host, my_id):
    """رد UDP/hello → جهاز (A2R Link أو A2R Home أو كمبيوتر تاني عليه A2R PC الجديد).
    Home/Link اللي من غير pf بيظهروا برضه (علشان الشباك يقول «حدّث التطبيق») بس pf=False."""
    if not isinstance(j, dict):
        return None
    a = j.get("a2r")
    if a not in ("link", "home", "pc"):
        return None
    pid = str(j.get("id") or "")
    if not pid or pid == my_id:
        return None
    try:
        xv = int(j.get("xv") or 0)
    except (TypeError, ValueError):
        xv = 0
    if a == "pc" and xv < 2:
        return None
    default_port = {"link": LINK_HTTP, "home": HOME_HTTP}.get(a, HTTP_PORT)
    try:
        port = int(j.get("port") or default_port)
    except (TypeError, ValueError):
        port = default_port
    if not 1 <= port <= 65535:
        port = default_port
    return {"id": pid, "name": str(j.get("name") or "جهاز")[:40], "host": host, "port": port,
            "xv": xv, "kind": a, "pf": _pf_capable(j), "caps": j.get("caps")}


# ---------- الحالة (ID ثابت + «اقبل دايمًا» + سجل) — في APP_DIR
X2_FILE = os.path.join(APP_DIR, "x2.json")


class X2:
    lock = threading.Lock()
    data = None
    recv = None
    jobs = []
    asks = queue.Queue()  # طلبات جديدة للشباك
    changed = 0

    @classmethod
    def load(cls):
        if cls.data is None:
            try:
                with open(X2_FILE, "r", encoding="utf-8") as f:
                    d = json.load(f)
            except Exception:
                d = {}
            if not isinstance(d, dict):
                d = {}
            if not x2_id(d.get("id", "")):
                d["id"] = "pc" + x2_hex(8)
            d.setdefault("trusted", {})
            d.setdefault("out", {})
            d.setdefault("log", [])
            cls.data = d
            cls.save()
        return cls.data

    @classmethod
    def save(cls):
        try:
            os.makedirs(APP_DIR, exist_ok=True)
            tmp = X2_FILE + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(cls.data, f, ensure_ascii=False)
            os.replace(tmp, X2_FILE)
        except Exception:
            pass

    @classmethod
    def my_id(cls):
        return cls.load()["id"]

    @classmethod
    def trusted(cls):
        return dict(cls.load()["trusted"])

    @classmethod
    def set_trusted(cls, t):
        with cls.lock:
            cls.load()["trusted"] = t
            cls.save()
        cls.changed += 1

    @classmethod
    def revoke(cls, fid):
        t = cls.trusted()
        t.pop(fid, None)
        cls.set_trusted(t)

    @classmethod
    def add_log(cls, d, name, size, other, st="ok", path=""):
        with cls.lock:
            lg = cls.load()["log"]
            lg.append({"t": int(time.time() * 1000), "d": d, "n": name, "s": size, "o": other, "st": st, "p": path})
            del lg[:-200]
            cls.save()
        cls.changed += 1

    @classmethod
    def start(cls):
        cls.load()

        def on_ask(o):
            cls.asks.put(o.id)
            State.toasts.put(("طلب نقل ملفات", "«%s» عايز يبعتلك %d ملف (%s) — افتح الشباك واقبل" % (o.frm, len(o.files), fmt_size(o.total))))

        def on_done(o):
            n = o.done_count()
            for f in o.files:
                if f.done:
                    cls.add_log("in", (f.r + "/" if f.r else "") + f.saved, f.s, o.frm, "ok", f.path)
            if o.state == "done":
                log("وصل %d ملف من «%s» ✓" % (n, o.frm))
                State.toasts.put(("وصل من «%s»" % o.frm, "%d ملف في Downloads\\A2R" % n))
            elif o.state == "expired" and not o.start_at:
                # طلب القبول خلص من غير رد (أو اللي بيبعت مشي) — مكانش بيطلع أي تنبيه قبل كده
                why = "محدش رد على طلب القبول" if o.why == "no_answer" else "الجهاز اللي بيبعت مبقاش بيرد"
                log("طلب نقل من «%s» انتهى: %s (%s)" % (o.frm, why, fmt_size(o.total)))
                State.toasts.put(("طلب نقل من «%s» انتهى" % o.frm, why + " — خليه يبعت تاني واقبل من الشباك"))
            elif o.state in ("cancelled", "failed", "expired") and o.start_at:
                log("النقل من «%s» وقف (%s) — وصل %d من %d" % (o.frm, o.state, n, len(o.files)))
                State.toasts.put(("النقل من «%s» مكمّلش" % o.frm, "وصل %d من %d ملف" % (n, len(o.files))))
            cls.changed += 1

        def on_change():
            cls.changed += 1

        cls.recv = X2Recv(X2DirStore(RECV_DIR), trusted_get=cls.trusted, trusted_set=cls.set_trusted,
                          on_ask=on_ask, on_done=on_done, on_change=on_change)

        def ticker():
            k = 0
            while True:
                time.sleep(1)
                try:
                    cls.recv.tick()
                    k += 1
                    if k % 3600 == 1:
                        cls.recv.store.purge()
                except Exception:
                    pass
        threading.Thread(target=ticker, daemon=True, name="a2r-x2").start()
        threading.Thread(target=x2_udp_loop, daemon=True, name="a2r-x2udp").start()

    @classmethod
    def send(cls, peer, paths):
        src = x2_sources(paths)
        if not src:
            return None
        tok = cls.load()["out"].get(peer["id"])
        j = X2Job(peer, src, cls.my_id(), socket.gethostname(), tok)
        cls.jobs.append(j)
        del cls.jobs[:-20]

        def work():
            j.run()
            if j.new_trust:
                with cls.lock:
                    cls.load()["out"][peer["id"]] = j.new_trust
                    cls.save()
            for i, s in enumerate(j.src):
                if j.ok[i]:
                    cls.add_log("out", (s.r + "/" if s.r else "") + s.n, s.s, peer["name"])
            msg = {"done": "اتبعت ✓", "rejected": "رفض", "expired": "مردّش", "cancelled": "اتلغى", "partial": "اتبعت جزء"}.get(j.state, "النقل اتقطع")
            log("لـ «%s»: %s (%d من %d)" % (peer["name"], msg, j.done_count(), len(j.src)))
            cls.changed += 1
        threading.Thread(target=work, daemon=True, name="a2r-x2send").start()
        return j


def x2_hello():
    return {"a2r": "pc", "name": socket.gethostname(), "id": X2.my_id(), "port": HTTP_PORT, "v": VERSION, "xv": X2_XV, "caps": X2_CAPS, "pad": Pad.status()}


PF_SEEN = {}  # id -> (peer, وقت آخر إعلان) — إعلانات Home/Link الدورية على 47811


def x2_udp_loop():
    """بيرد على رادار A2R Link («A2R-LINK?» على 47811) + بيعلن عن نفسه كل 5 ثواني (broadcast)
    علشان Link يسجّله حتى لو طلب البحث اتفلتر في الطريق — شبكة البيت بس."""
    while True:
        try:
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            s.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
            s.bind(("", LINK_UDP))
            s.settimeout(1.0)
            last_ann = 0.0
            while True:
                if time.time() - last_ann >= 5.0:
                    last_ann = time.time()
                    msg = json.dumps(x2_hello(), ensure_ascii=False).encode("utf-8")
                    targets = {"255.255.255.255"}
                    for ip in local_ips():
                        q = ip.split(".")
                        if len(q) == 4:
                            targets.add(".".join(q[:3]) + ".255")
                    for t in targets:
                        try:
                            s.sendto(msg, (t, LINK_UDP))
                        except OSError:
                            pass
                try:
                    data, addr = s.recvfrom(256)
                except socket.timeout:
                    continue
                if data.strip() == LINK_MAGIC and is_lan(addr[0]):
                    s.sendto(json.dumps(x2_hello(), ensure_ascii=False).encode("utf-8"), addr)
                elif data.lstrip().startswith(b"{") and is_lan(addr[0]):
                    # إعلان دوري من Home أو Link: نسجّله علشان يظهر في «ملفات التلفونات»
                    # حتى لو رد البحث اتفلتر أو التطبيقين على نفس التلفون ونفس بورت UDP
                    try:
                        peer = x2_peer(json.loads(data.decode("utf-8")), addr[0], X2.my_id())
                    except Exception:
                        peer = None
                    if peer and peer.get("kind") in ("home", "link"):
                        PF_SEEN[peer["id"]] = (peer, time.time())
        except Exception:
            time.sleep(3)


def x2_scan(wait=1.5):
    """بيدوّر على موبايلات عليها A2R Link أو A2R Home (وأجهزة A2R PC تانية) على نفس الشبكة"""
    out = {}
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        s.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
        s.settimeout(0.3)
        targets = {"255.255.255.255"}
        for ip in local_ips():
            p = ip.split(".")
            if len(p) == 4:
                targets.add(".".join(p[:3]) + ".255")
        for t in targets:
            for _ in range(2):
                try:
                    s.sendto(LINK_MAGIC, (t, LINK_UDP))
                except OSError:
                    pass
        end = time.time() + wait
        while time.time() < end:
            try:
                data, addr = s.recvfrom(2048)
            except socket.timeout:
                continue
            except OSError:
                break
            if not is_lan(addr[0]):
                continue
            try:
                p = x2_peer(json.loads(data.decode("utf-8")), addr[0], X2.my_id())
            except Exception:
                p = None
            if p:
                out[p["id"]] = p
    finally:
        s.close()
    return list(out.values())


def x2_hello_ip(ip):
    """«الجهاز مش ظاهر؟» — بيسأل العنوان على طول"""
    try:
        if not is_lan(ip):
            return None
    except Exception:
        return None
    import http.client
    for port in (LINK_HTTP, HTTP_PORT):
        try:
            c = http.client.HTTPConnection(ip, port, timeout=3)
            c.request("GET", "/hello")
            r = c.getresponse()
            j = json.loads(r.read().decode("utf-8") or "{}")
            c.close()
            p = x2_peer(j, ip, X2.my_id())
            if p:
                return p
        except Exception:
            pass
    return None


# ---------------------------------------------------------------- ملفات التلفونات (PF1)
# الكمبيوتر يتصفح ملفات أي تلفون عليه A2R Home (47812) أو A2R Link (47810) وينسخ منها:
#   POST /pf/ask {id, name} كل ثانيتين لحد 120 ثانية → asking / approved+token / rejected
#   GET  /pf/files[?path=]  (هيدر X-A2R-PF-Token) → من غير path: جذور واختصارات وallFiles،
#        وبـpath: فولدرات وملفات {n,d,s,m}
#   GET  /pf/file?path=     (نفس الهيدر + Range) → النسخ بيكمل من .part في Downloads\A2R
# التوكن بيتحفظ في APP_DIR/pf.json مربوط بـid التلفون؛ 401 بيمسحه وبيطلب موافقة من جديد.
# كل ده منطق صافي من غير Qt (بيتجرّب بسيرفر وهمي) — الشباك بيناديه على ثريدات.
import http.client as _http_client

PF_FILE = os.path.join(APP_DIR, "pf.json")
PF_ASK_S = 120.0
PF_ASK_EVERY = 2.0
_pf_lock = threading.Lock()


class PfError(Exception):
    """خطأ برسالة عربي جاهزة للشباك. kind: net|auth|rejected|cancelled|perm|space|old|proto"""
    def __init__(self, msg, kind="net"):
        super().__init__(msg)
        self.kind = kind


# ---------- التوكن المحفوظ (pf.json — مربوط بـid التلفون، مش بالاسم ولا الـIP)
def _pf_load():
    return _read_secret_json(PF_FILE)


def _pf_save(d):
    _write_secret_json(PF_FILE, d)


def pf_token_for(pid):
    e = _pf_load().get(str(pid or ""))
    if isinstance(e, dict):
        return str(e.get("token") or "")
    return str(e or "")


def pf_save_token(pid, token, name=""):
    if not pid or not token:
        return
    with _pf_lock:
        d = _pf_load()
        d[str(pid)] = {"token": str(token), "name": str(name or "")[:40], "t": int(time.time())}
        _pf_save(d)


def pf_clear_token(pid):
    with _pf_lock:
        d = _pf_load()
        if d.pop(str(pid or ""), None) is not None:
            _pf_save(d)


# ---------- HTTP صغير للتلفون (شبكة البيت بس)
def _pf_request(peer, method, path, token="", body=None, range_start=None, timeout=15):
    """بيرجع (conn, resp) واللي بينادي يقفل conn. الأخطاء PfError بالعربي."""
    host = str((peer or {}).get("host") or "")
    try:
        port = int((peer or {}).get("port") or 0)
    except (TypeError, ValueError):
        port = 0
    if not host or not 1 <= port <= 65535 or not is_lan(host):
        raise PfError("عنوان التلفون مش على شبكة البيت — اتأكد إنه على نفس الواي فاي.", "net")
    headers = {"Accept": "application/json", "User-Agent": "A2R-PC/" + VERSION}
    if token:
        headers["X-A2R-PF-Token"] = token
    if range_start:
        headers["Range"] = "bytes=%d-" % int(range_start)
    data = None
    if body is not None:
        data = json.dumps(body, ensure_ascii=False).encode("utf-8")
        headers["Content-Type"] = "application/json"
        headers["Content-Length"] = str(len(data))
    conn = _http_client.HTTPConnection(host, port, timeout=timeout)
    try:
        conn.request(method, path, body=data, headers=headers)
        return conn, conn.getresponse()
    except Exception:
        try:
            conn.close()
        except Exception:
            pass
        raise PfError("التلفون مش بيرد — اتأكد إنه على نفس الواي فاي وإن التطبيق فاتح عليه.", "net")


def _pf_json(peer, method, path, token="", body=None, timeout=15):
    """طلب JSON → (status, dict). 401/403/404 بيترجموا في اللي بينادي حسب السياق."""
    conn, resp = _pf_request(peer, method, path, token=token, body=body, timeout=timeout)
    try:
        raw = resp.read(4 * 1024 * 1024)
        status = resp.status
    except Exception:
        raise PfError("التلفون قطع الاتصال وهو بيرد — جرّب تاني.", "net")
    finally:
        conn.close()
    try:
        j = json.loads(raw.decode("utf-8") or "{}")
    except Exception:
        j = {}
    return status, j if isinstance(j, dict) else {"items": j}


def _pf_auth_or_raise(peer, status, what="التلفون"):
    """401 = التوكن مات: نمسح المحفوظ ونطلب موافقة من جديد. بيرجع True لو عدى."""
    if status == 401:
        pf_clear_token((peer or {}).get("id"))
        raise PfError("الموافقة اللي كانت محفوظة مبقتش شغالة — هنطلب موافقة من التلفون من جديد.", "auth")
    if status == 403:
        raise PfError("%s رفض الوصول — يمكن الصلاحية اتشالت من التلفون، فعّلها من التطبيق وجرّب تاني." % what, "perm")
    if status == 404:
        raise PfError("اللي طلبته مش موجود على التلفون (يمكن اتنقل أو اتمسح) — حدّث القايمة وجرّب تاني.", "proto")
    if status >= 400:
        raise PfError("التلفون رد بخطأ (%d) — جرّب تاني، ولو فضل كده حدّث التطبيق على التلفون." % status, "proto")
    return True


def pf_hello_all(ip):
    """بيسأل العنوان على البورتين (Link 47810 وHome 47812) ويرجع كل اللي رد —
    التطبيقين ممكن يكونوا على نفس التلفون، ورد UDP واحد منهم بس اللي يوصل
    لأنهم بيشاركوا بورت الاكتشاف، فالسؤال المباشر هو اللي بيبين الاتنين."""
    ip = str(ip or "").strip()
    if not ip or not is_lan(ip):
        return []
    out = []
    for port in (LINK_HTTP, HOME_HTTP):
        kind = "link" if port == LINK_HTTP else "home"
        here = None
        for path in ("/hello", "/pf/hello"):
            try:
                conn = _http_client.HTTPConnection(ip, port, timeout=3)
                conn.request("GET", path, headers={"User-Agent": "A2R-PC/" + VERSION})
                resp = conn.getresponse()
                raw = resp.read(256 * 1024)
                conn.close()
                if resp.status >= 400:
                    continue
                j = json.loads(raw.decode("utf-8") or "{}")
            except Exception:
                continue
            if not isinstance(j, dict):
                continue
            peer = x2_peer(j, ip, X2.my_id())
            if peer is None and path == "/pf/hello" and (j.get("id") or here):
                jj = dict(j)
                jj.setdefault("a2r", kind)
                if here:
                    jj.setdefault("id", here["id"])
                    jj.setdefault("name", here["name"])
                jj.setdefault("port", port)
                if "pf" not in jj and "caps" not in jj:
                    jj["pf"] = 1  # رد على /pf/hello أصلًا = بيدعم PF1
                peer = x2_peer(jj, ip, X2.my_id())
            if peer and peer["kind"] in ("link", "home"):
                if not j.get("port"):
                    peer["port"] = port
                if here and peer["id"] == here["id"]:
                    here["pf"] = here["pf"] or peer["pf"]
                    here["caps"] = peer.get("caps") or here.get("caps")
                else:
                    here = peer
                if here["pf"]:
                    break
        if here:
            out.append(here)
    return out


def pf_hello_ip(ip):
    """عنوان يدوي: بنفضّل اللي بيعلن pf (وLink قبل Home لو الاتنين)،
    ولو مفيش بنرجّع أول تلفون رد (علشان يظهر «حدّث التطبيق»)."""
    found = pf_hello_all(ip)
    for peer in found:
        if peer.get("pf"):
            return peer
    return found[0] if found else None


# ---------- الموافقة: POST /pf/ask كل ثانيتين لحد 120 ثانية
def pf_ask_once(peer, my_id=None, my_name=None, nonce=None):
    """مرة واحدة → {state: asking|approved|rejected, token}"""
    body = {"id": my_id or X2.my_id(), "name": my_name or socket.gethostname()}
    if nonce:
        body["nonce"] = str(nonce)
    status, j = _pf_json(peer, "POST", "/pf/ask", body=body, timeout=5)
    if status == 404:
        raise PfError("نسخة التطبيق على التلفون قديمة ومفيهاش ملفات التلفونات — حدّث التطبيق على التلفون.", "old")
    if status in (401, 403):
        return {"state": "rejected", "token": ""}
    if status >= 400:
        raise PfError("التلفون رد بخطأ (%d) على طلب الموافقة — جرّب تاني." % status, "proto")
    state = str(j.get("state") or j.get("status") or j.get("result") or "").strip().lower()
    token = str(j.get("token") or j.get("pf_token") or "")
    if state in ("approved", "accepted", "allowed", "ok", "granted") or (token and j.get("ok") is True):
        if not token:
            raise PfError("التلفون وافق بس مبعتش توكن — حدّث التطبيق على التلفون وجرّب تاني.", "proto")
        return {"state": "approved", "token": token}
    if state in ("rejected", "denied", "refused", "blocked") or j.get("ok") is False and state not in ("asking", "pending", "waiting"):
        return {"state": "rejected", "token": ""}
    return {"state": "asking", "token": ""}


def pf_ask(peer, cancel=None, on_state=None, timeout_s=PF_ASK_S, every=PF_ASK_EVERY):
    """بيكرر /pf/ask كل ثانيتين لحد الموافقة/الرفض/الإلغاء/120 ثانية.
    on_state(state, msg) للشباك («وافق من التلفون…»). النجاح: التوكن يتحفظ ويرجع."""
    cancel = cancel or threading.Event()
    nonce = secrets.token_hex(16)
    deadline = time.time() + timeout_s
    last_err = ""
    while True:
        if cancel.is_set():
            raise PfError("اتلغى طلب الموافقة.", "cancelled")
        try:
            r = pf_ask_once(peer, nonce=nonce)
            last_err = ""
        except PfError as e:
            if e.kind in ("old", "proto"):
                raise
            r, last_err = {"state": "asking", "token": ""}, str(e)  # مش بيرد: نكمّل لحد آخر الوقت
        if r["state"] == "approved":
            pf_save_token(peer.get("id"), r["token"], peer.get("name"))
            if on_state:
                on_state("approved", "التلفون وافق ✓")
            return r["token"]
        if r["state"] == "rejected":
            raise PfError("التلفون رفض طلب الوصول لملفاته — لو ده غلط، دوس على التلفون تاني ووافق من عليه.", "rejected")
        if time.time() >= deadline:
            raise PfError(last_err or "خلص وقت الموافقة ومحدش وافق من التلفون — جرّب تاني ووافق من التلفون.", "net")
        if on_state:
            on_state("asking", last_err or "وافق من التلفون…")
        if cancel.wait(max(0.05, min(every, deadline - time.time()))):
            raise PfError("اتلغى طلب الموافقة.", "cancelled")


# ---------- التصفح: GET /pf/files
def _pf_entry(e, parent="", default_dir=False):
    if isinstance(e, str):
        e = {"n": e.rsplit("/", 1)[-1] or e, "p": e, "d": True}
    if not isinstance(e, dict):
        return None
    path = str(e.get("p") or e.get("path") or e.get("full") or "")
    name = str(e.get("n") or e.get("name") or e.get("label") or e.get("title") or (path.rstrip("/").rsplit("/", 1)[-1] if path else ""))
    if not name and not path:
        return None
    if not path:
        path = (parent.rstrip("/") + "/" + name) if parent else name
    d = e.get("d", e.get("dir", e.get("isDir", e.get("folder", default_dir))))
    try:
        _sz = e.get("s", e.get("size"))
        size = None if _sz is None else max(0, int(_sz))
    except (TypeError, ValueError):
        size = None
    try:
        mtime = int(e.get("m", e.get("mtime", e.get("modified", 0))) or 0)
    except (TypeError, ValueError):
        mtime = 0
    out = {"n": name or path, "p": path, "d": bool(d), "s": size, "m": mtime}
    if e.get("root"):
        out["root"] = True
    for k in ("free", "total"):
        try:
            if e.get(k) is not None:
                out[k] = max(0, int(e[k]))
        except (TypeError, ValueError):
            pass
    return out


def pf_files(peer, path=None, token=None):
    """من غير path: جذور التخزين والاختصارات وallFiles. بـpath: اللي جوه الفولدر.
    بيرجع {path, allFiles, roots, shortcuts, items} — items جاهزة للعرض على طول."""
    tok = pf_token_for(peer.get("id")) if token is None else token
    if not tok:
        raise PfError("محتاج موافقة من التلفون الأول.", "auth")
    q = "/pf/files" if not path else "/pf/files?path=" + quote(str(path), safe="")
    status, j = _pf_json(peer, "GET", q, token=tok, timeout=30)
    _pf_auth_or_raise(peer, status)
    parent = str(j.get("path") or path or "")
    def entries(key, default_dir):
        raw = j.get(key)
        if not isinstance(raw, list):
            return []
        return [x for x in (_pf_entry(e, parent, default_dir) for e in raw) if x]
    roots = entries("roots", True) or entries("storages", True)
    shortcuts = entries("shortcuts", True) or entries("places", True) or entries("quick", True)
    items = []
    for key in ("items", "entries", "files", "list", "children"):
        items = entries(key, False)
        if items:
            break
    if not path:
        # Home/Link بيبعتوا الجذور جوه items بعلم root والاختصارات في places،
        # وroots نفسها boolean — نطلّع الجذور من items علشان الكارت يبان باسمه
        if not roots:
            roots = [e for e in items if e.get("root")]
        for e in roots:
            e["root"] = True
        for e in shortcuts:
            e["shortcut"] = True
        seen = {e["p"] for e in roots + shortcuts}
        items = roots + shortcuts + [e for e in items if e["p"] not in seen]
    all_files = j.get("allFiles", j.get("all_files", j.get("hasAllFiles")))
    return {"path": parent, "allFiles": None if all_files is None else bool(all_files),
            "roots": roots, "shortcuts": shortcuts, "items": items}


def pf_parent(path):
    """اللي فوقه: /a/b/c → /a/b، و/a → '' (الجذور)."""
    p = str(path or "").rstrip("/")
    if "/" not in p:
        return ""
    return p.rsplit("/", 1)[0]


# ---------- النسخ: GET /pf/file مع Range واستكمال من .part
def _pf_dest(dest_dir, name, size):
    """مكان الحفظ: ملف موجود بنفس الاسم والحجم = هو نفسه (already)؛ حجم مختلف =
    اسم برقم «name (1).ext»؛ و.part موجودة = نكمّل عليها. بيرجع (path, already)."""
    stem, ext = os.path.splitext(name)
    cands = [os.path.join(dest_dir, name)] + [
        os.path.join(dest_dir, "%s (%d)%s" % (stem, i, ext)) for i in range(1, 100)]
    if size is not None:
        for p in cands:
            try:
                if os.path.isfile(p) and os.path.getsize(p) == size:
                    return p, True
            except OSError:
                pass
    for p in cands:  # استكمال قبل ما نفتح اسم جديد
        if not os.path.exists(p) and os.path.exists(p + ".part"):
            return p, False
    for p in cands:
        if not os.path.exists(p):
            return p, False
    return cands[-1], False


def pf_download(peer, remote_path, name=None, size=None, dest_dir=None, token=None,
                cancel=None, on_progress=None):
    """ينسخ ملف من التلفون لـ Downloads\\A2R (RECV_DIR) بيكمل من .part لو اتقطع.
    on_progress(got, total, speed, eta). بيرجع {path, size, resumed, already}.
    الإلغاء/القطع بيسيب .part علشان النسخ الجاي يكمّل من مكانه."""
    cancel = cancel or threading.Event()
    dest_dir = dest_dir or RECV_DIR
    safe = x2_name(name or str(remote_path or "").rstrip("/").rsplit("/", 1)[-1])
    try:
        size = None if size is None else max(0, int(size))
    except (TypeError, ValueError):
        size = None
    os.makedirs(dest_dir, exist_ok=True)
    final, already = _pf_dest(dest_dir, safe, size)
    if already:
        return {"path": final, "size": size, "resumed": 0, "already": True}
    part = final + ".part"
    have = os.path.getsize(part) if os.path.exists(part) else 0
    if size is not None and have > size:
        try:
            os.remove(part)
        except OSError:
            pass
        have = 0
    if size is not None and have == size and (size > 0 or os.path.exists(part)):
        os.replace(part, final)  # كان كامل واتقطع قبل ما يتسمى باسمه النهائي
        return {"path": final, "size": size, "resumed": have, "already": False}
    if size is not None:
        free = free_space(dest_dir)
        if free is not None and size - have > free:
            raise PfError("مفيش مساحة كفاية على الكمبيوتر: الملف %s والفاضي %s — فضّي مساحة وجرّب تاني."
                          % (fmt_size(size - have), fmt_size(free)), "space")
    tok = pf_token_for(peer.get("id")) if token is None else token
    if not tok:
        raise PfError("محتاج موافقة من التلفون الأول.", "auth")
    resumed = have
    for attempt in (0, 1):  # محاولة تانية واحدة لو الـRange اترفض (416) أو البداية غلط
        if cancel.is_set():
            raise PfError("اتلغى النسخ — اللي وصل محفوظ وهيكمل من مكانه لو نسخت تاني.", "cancelled")
        q = "/pf/file?path=" + quote(str(remote_path), safe="")
        conn, resp = _pf_request(peer, "GET", q, token=tok, range_start=have or None, timeout=30)
        try:
            status = resp.status
            if status == 416 and have and attempt == 0:
                resp.read()
                conn.close()
                try:
                    os.remove(part)
                except OSError:
                    pass
                have = resumed = 0
                continue
            _pf_auth_or_raise(peer, status)
            total = size
            cr = resp.getheader("Content-Range") or ""
            m = re.match(r"bytes (\d+)-(\d+)/(\d+|\*)", cr)
            if status == 206 and m:
                if int(m.group(1)) != have:
                    if attempt == 0 and have:
                        resp.read()
                        conn.close()
                        have = resumed = 0
                        continue
                    raise PfError("التلفون بعت من مكان غلط — جرّب النسخ تاني وهيكمل من مكانه.", "proto")
                if m.group(3) != "*":
                    total = int(m.group(3))
            elif have and status == 200:
                have = resumed = 0  # التلفون تجاهل الـRange: نبدأ من الأول
            if total is None:
                try:
                    total = have + int(resp.getheader("Content-Length") or 0) or None
                except (TypeError, ValueError):
                    total = None
            if total is not None:
                free = free_space(dest_dir)
                if free is not None and total - have > free:
                    raise PfError("مفيش مساحة كفاية على الكمبيوتر: اللي فاضل %s والفاضي %s — فضّي مساحة وجرّب تاني."
                                  % (fmt_size(total - have), fmt_size(free)), "space")
            got, lt, lg, speed = have, time.time(), have, 0.0
            try:
                with open(part, "ab" if have else "wb") as f:
                    while True:
                        if cancel.is_set():
                            raise PfError("اتلغى النسخ — اللي وصل محفوظ وهيكمل من مكانه لو نسخت تاني.", "cancelled")
                        try:
                            chunk = resp.read(256 * 1024)
                        except Exception:
                            raise PfError("الاتصال اتقطع وانت بتنسخ — اللي وصل محفوظ، انسخ تاني وهيكمل من مكانه.", "net")
                        if not chunk:
                            break
                        f.write(chunk)
                        got += len(chunk)
                        now = time.time()
                        if on_progress and now - lt >= 0.25:
                            inst = (got - lg) / max(0.01, now - lt)
                            speed = inst if speed <= 0 else speed * 0.6 + inst * 0.4
                            eta = int((total - got) / speed) if total and speed > 1 else -1
                            on_progress(got, total or 0, speed, eta)
                            lt, lg = now, got
            except OSError as e:
                if e.errno == errno.ENOSPC:
                    raise PfError("القرص اتملى وانت بتنسخ — فضّي مساحة وانسخ تاني وهيكمل من مكانه.", "space")
                raise PfError("مقدرتش أكتب على الكمبيوتر (%s) — اتأكد من المساحة والصلاحية وجرّب تاني." % e, "space")
            if on_progress:
                on_progress(got, total or got, speed, 0)
            if total is not None and got != total:
                raise PfError("النسخ مكمّلش (%s من %s) — اللي وصل محفوظ، انسخ تاني وهيكمل من مكانه."
                              % (fmt_size(got), fmt_size(total)), "net")
            # الحجم اتأكد: نسميه باسمه النهائي من غير ما نكتب فوق ملف مختلف ظهر في النص
            if os.path.exists(final):
                if total is not None and os.path.getsize(final) == total:
                    try:
                        os.remove(part)
                    except OSError:
                        pass
                    return {"path": final, "size": total, "resumed": resumed, "already": True}
                final, _a = _pf_dest(dest_dir, safe, total)
                if os.path.exists(final):
                    final = unique_path(dest_dir, safe)
            os.replace(part, final)
            return {"path": final, "size": total if total is not None else got,
                    "resumed": resumed, "already": False}
        finally:
            try:
                conn.close()
            except Exception:
                pass
    raise PfError("مقدرتش أنسخ الملف من التلفون — جرّب تاني.", "net")


# ---------------------------------------------------------------- v2.0: ابعت للموبايل (صندوق صادر — الموبايل هو اللي بيسحب)
# الموبايل مفيهوش سيرفر، فالكمبيوتر بيحط الملف في «الصادر» وA2R Home بيسأل (/outbox) وينزّله (/outbox/file)
# ويقول وصل (/outbox/done). كله على شبكة البيت بس وبنفس توكن الربط.
OUTBOX_FILE = os.path.join(APP_DIR, "outbox.json")
OUTBOX_TMP = os.path.join(APP_DIR, "outbox_tmp")
OUTBOX_KEEP = 60
OPEN_STATES = ("queued", "sending")


def fmt_size(n):
    n = float(n or 0)
    for u in ("B", "KB", "MB", "GB"):
        if n < 1024 or u == "GB":
            return ("%d %s" % (n, u)) if u == "B" else ("%.1f %s" % (n, u))
        n /= 1024.0
    return "%d B" % n


def parse_range(h, size):
    """Range: bytes=N-  → N (أو 0). بيرجع None لو البداية بعد آخر الملف."""
    m = re.match(r"^\s*bytes=(\d+)-\s*$", h or "")
    if not m:
        return 0
    s = int(m.group(1))
    return s if s <= size else None


class Outbox:
    def __init__(self, path=None, now=time.time):
        self.path = path
        self.now = now
        self.items = []
        self.cond = threading.Condition()
        self.changed = 0  # بيزيد مع أي تغيير (للشباك)
        self.load()

    # ---- حفظ
    def load(self):
        if not self.path:
            return
        try:
            with open(self.path, "r", encoding="utf-8") as f:
                d = json.load(f)
            self.items = [x for x in d if isinstance(x, dict) and x.get("id")] if isinstance(d, list) else []
            for x in self.items:
                if x.get("state") in ("sending", "preparing"):
                    x["state"] = "queued" if x.get("path") else "failed"
        except Exception:
            self.items = []

    def save(self):
        if not self.path:
            return
        try:
            os.makedirs(os.path.dirname(self.path), exist_ok=True)
            tmp = self.path + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(self.items, f, ensure_ascii=False)
            os.replace(tmp, self.path)
        except Exception:
            pass

    def _touch(self):
        self.changed += 1
        self.cond.notify_all()
        self.save()

    # ---- إضافة
    def add(self, path, target="*", name=None, tmp=False):
        st = os.stat(path)
        it = {"id": secrets.token_hex(8), "path": path, "name": name or os.path.basename(path), "size": st.st_size,
              "mtime": int(st.st_mtime), "target": target or "*", "got": [], "state": "queued", "sent": 0,
              "created": int(self.now()), "done_at": 0, "err": "", "tmp": bool(tmp)}
        with self.cond:
            self.items.insert(0, it)
            self._trim()
            self._touch()
        return it

    def add_placeholder(self, name, target="*"):
        """فولدر بيتضغط — بيظهر «بيتجهز» لحد ما الـ zip يخلص"""
        it = {"id": secrets.token_hex(8), "path": "", "name": name, "size": 0, "mtime": 0, "target": target or "*",
              "got": [], "state": "preparing", "sent": 0, "created": int(self.now()), "done_at": 0, "err": "", "tmp": True}
        with self.cond:
            self.items.insert(0, it)
            self._trim()
            self._touch()
        return it

    def ready(self, iid, path):
        with self.cond:
            it = self._get(iid)
            if not it:
                return
            if it["state"] == "cancelled":
                _rm_quiet(path)
                return
            st = os.stat(path)
            it.update(path=path, size=st.st_size, mtime=int(st.st_mtime), state="queued")
            self._touch()

    def fail(self, iid, err):
        with self.cond:
            it = self._get(iid)
            if it and it["state"] not in ("done", "cancelled"):
                it.update(state="failed", err=err)
                self._cleanup(it)
                self._touch()

    def _trim(self):
        keep, old = [], []
        for x in self.items:
            (keep if (x["state"] in OPEN_STATES + ("preparing",) or len(keep) < OUTBOX_KEEP) else old).append(x)
        for x in old:
            self._cleanup(x)
        self.items = keep

    def _cleanup(self, it):
        if it.get("tmp") and it.get("path"):
            _rm_quiet(it["path"])

    def _get(self, iid):
        for x in self.items:
            if x["id"] == iid:
                return x
        return None

    def get(self, iid):
        with self.cond:
            x = self._get(iid)
            return dict(x) if x else None

    def snapshot(self):
        with self.cond:
            return [dict(x) for x in self.items]

    # ---- الموبايل
    def _valid(self, it):
        """الملف لسه موجود وزي ما كان؟ (لو اتغير بعد ما اتحط بنوقفه بدل ما نبعت نسخة غلط)"""
        p = it.get("path") or ""
        try:
            st = os.stat(p)
        except OSError:
            it.update(state="failed", err="الملف اتمسح أو اتنقل من مكانه")
            return False
        if st.st_size != it["size"] or int(st.st_mtime) != it["mtime"]:
            it.update(state="failed", err="الملف اتغير بعد ما اتحط — حطه تاني")
            return False
        return True

    def pending_for(self, token):
        out, bad = [], False
        with self.cond:
            for it in reversed(self.items):  # الأقدم الأول
                if it["state"] not in OPEN_STATES or token in it["got"]:
                    continue
                if it["target"] not in ("*", token):
                    continue
                if not self._valid(it):
                    bad = True
                    continue
                out.append({"id": it["id"], "name": it["name"], "size": it["size"], "mtime": it["mtime"]})
            if bad:
                self._touch()
        return out

    def wait_for(self, token, wait_s):
        end = self.now() + max(0.0, min(float(wait_s), 30.0))
        while True:
            p = self.pending_for(token)
            left = end - self.now()
            if p or left <= 0:
                return p
            with self.cond:
                self.cond.wait(min(left, 5.0))

    def for_token(self, iid, token):
        with self.cond:
            it = self._get(iid)
            if not it or it["state"] not in OPEN_STATES or it["target"] not in ("*", token) or token in it["got"]:
                return None
            if not self._valid(it):
                self._touch()
                return None
            return dict(it)

    def progress(self, iid, sent, sending=True):
        with self.cond:
            it = self._get(iid)
            if not it or it["state"] not in OPEN_STATES:
                return
            it["sent"] = int(sent)
            it["state"] = "sending" if sending else "queued"
            self.changed += 1  # من غير حفظ كل شوية

    def done(self, iid, token, ok=True, err="", tokens=()):
        with self.cond:
            it = self._get(iid)
            if not it:
                return False
            if not ok:
                if it["state"] in OPEN_STATES:
                    it.update(state="failed", err=(err or "الموبايل مقدرش يحفظه")[:120])
                    self._cleanup(it)
                    self._touch()
                return True
            if token not in it["got"]:
                it["got"].append(token)
            if not it.get("done_at"):
                it["done_at"] = int(self.now())  # وصل لموبايل فعلًا — الكارت يقول «وصل» حتى لو ربط قديم لسه ما سحبش
            all_tok = set(tokens) or {token}
            if it["target"] == token or (it["target"] == "*" and all_tok <= set(it["got"])) or it["target"] not in all_tok | {"*"}:
                it.update(state="done", sent=it["size"], done_at=int(self.now()))
                self._cleanup(it)
            else:
                it["state"] = "queued"
            self._touch()
            return True

    # ---- من الشباك
    def cancel(self, iid):
        with self.cond:
            it = self._get(iid)
            if it and it["state"] in OPEN_STATES + ("preparing",):
                it["state"] = "cancelled"
                self._cleanup(it)
                self._touch()

    def remove(self, iid):
        """يمسح الكارت بس (بعد الوصول) — من غير ما يبقى «اتلغى»."""
        with self.cond:
            it = self._get(iid)
            if it:
                self.items = [x for x in self.items if x["id"] != iid]
                self._cleanup(it)
                self._touch()
                return True
            return False

    def retry(self, iid):
        with self.cond:
            it = self._get(iid)
            if it and it["state"] in ("failed", "cancelled") and it.get("path") and os.path.exists(it["path"]):
                st = os.stat(it["path"])
                it.update(state="queued", err="", sent=0, got=[], done_at=0, size=st.st_size, mtime=int(st.st_mtime))
                self._touch()
                return True
            return False

    def clear_finished(self):
        with self.cond:
            keep = []
            for x in self.items:
                if x["state"] in OPEN_STATES + ("preparing",) and not x.get("got"):
                    keep.append(x)
                else:
                    self._cleanup(x)
            self.items = keep
            self._touch()


def _rm_quiet(p):
    try:
        if p and os.path.isfile(p):
            os.remove(p)
    except OSError:
        pass


def zip_folder(folder, dst_dir=None):
    """فولدر → ملف zip واحد (في فولدر مؤقت بتاع البرنامج) علشان يتبعت مرة واحدة"""
    import zipfile
    dst_dir = dst_dir or OUTBOX_TMP
    os.makedirs(dst_dir, exist_ok=True)
    base = safe_name(os.path.basename(os.path.normpath(folder)) or "folder")
    dst = unique_path(dst_dir, base + ".zip")
    root = os.path.dirname(os.path.normpath(folder))
    with zipfile.ZipFile(dst, "w", zipfile.ZIP_DEFLATED, allowZip64=True) as z:
        for d, _dirs, files in os.walk(folder):
            for fn in files:
                full = os.path.join(d, fn)
                try:
                    z.write(full, os.path.relpath(full, root))
                except OSError:
                    pass
    return dst


def queue_paths(outbox, paths, target="*", on_err=None):
    """ملفات/فولدرات اتسحبت على الشباك أو اتختارت → الصادر. الفولدر بيتضغط في الخلفية."""
    n = 0
    for p in paths:
        p = os.path.normpath(p)
        if os.path.isfile(p):
            outbox.add(p, target)
            n += 1
        elif os.path.isdir(p):
            ph = outbox.add_placeholder(os.path.basename(p) + ".zip", target)
            n += 1

            def work(src=p, iid=ph["id"]):
                try:
                    outbox.ready(iid, zip_folder(src))
                except Exception as e:
                    outbox.fail(iid, "مقدرتش أضغط الفولدر: %s" % e)
                    if on_err:
                        on_err(str(e))

            threading.Thread(target=work, daemon=True).start()
    return n


_AUTH_LOCK = threading.Lock()
_AUTH_FAILS = {}  # ip -> [timestamps]
_AUTH_MAX_FAILS = 15
_AUTH_WINDOW_S = 60


def _auth_rate_limited(ip):
    now = time.time()
    with _AUTH_LOCK:
        hits = [t for t in _AUTH_FAILS.get(ip, []) if now - t < _AUTH_WINDOW_S]
        _AUTH_FAILS[ip] = hits
        return len(hits) >= _AUTH_MAX_FAILS


def _record_auth_fail(ip):
    now = time.time()
    with _AUTH_LOCK:
        hits = [t for t in _AUTH_FAILS.get(ip, []) if now - t < _AUTH_WINDOW_S]
        hits.append(now)
        _AUTH_FAILS[ip] = hits


def _clear_auth_fail(ip):
    with _AUTH_LOCK:
        _AUTH_FAILS.pop(ip, None)


class Handler(BaseHTTPRequestHandler):
    server_version = "A2R-PC/" + VERSION
    protocol_version = "HTTP/1.1"
    rbufsize = 1024 * 1024  # الافتراضي 8 كيلو — بيخنق استقبال الملفات الكبيرة
    wbufsize = 1024 * 1024

    def log_message(self, fmt, *args):
        pass

    def _json(self, code, obj):
        b = json.dumps(obj, ensure_ascii=False).encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(b)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Referrer-Policy", "no-referrer")
        if code >= 400:
            # ممكن جسم الطلب لسه متقراش (رفض بدري) — نقفل الاتصال علشان باقيه ميتقريش كأنه طلب جديد
            self.send_header("Connection", "close")
            self.close_connection = True
        self.end_headers()
        self.wfile.write(b)

    def _body(self, limit=1 << 20):
        # تطبيق الموبايل (Dart HttpClient) بيبعت الجسم مجزأ (chunked) لو طوله
        # مش متحدد — من غير قراية التجزئة الجسم بيبان فاضي والطلب بيترفض
        # من غير ما يتسجل (ده اللي حصل في طلب ربط الدراع: الاكتشاف يوصل
        # والربط لأ). نقرا الشكلين.
        if "chunked" in (self.headers.get("Transfer-Encoding") or "").lower():
            out = b""
            while True:
                line = self.rfile.readline(64).strip()
                try:
                    n = int(line.split(b";")[0] or b"0", 16)
                except ValueError:
                    raise ValueError("bad chunk")
                if n == 0:
                    # آخر جزء: نقرا أي ترويسات أخيرة لحد سطر فاضي
                    while True:
                        t = self.rfile.readline(4096)
                        if t in (b"\r\n", b"\n", b""):
                            break
                    break
                if len(out) + n > limit:
                    raise ValueError("too big")
                out += self.rfile.read(n)
                self.rfile.read(2)  # CRLF بعد كل جزء
            return out
        n = int(self.headers.get("Content-Length") or 0)
        if n > limit:
            raise ValueError("too big")
        return self.rfile.read(n) if n else b""

    def _guard(self):
        ip = self.client_address[0]
        if not is_lan(ip):
            self._json(403, {"error": "not_lan"})
            return False
        if self.path.startswith("/pair") or self.path.startswith("/hello") or self.path.startswith("/pad/pair"):
            return True
        if _auth_rate_limited(ip):
            self._json(429, {"error": "rate_limited"})
            return False
        tok = self.headers.get("X-A2R-Token", "")
        if not State.pairing.ok(tok):
            _record_auth_fail(ip)
            self._json(401, {"error": "need_pair"})
            return False
        _clear_auth_fail(ip)
        State.seen[tok] = time.time()
        dev = self.headers.get("X-A2R-Device", "")
        if dev and State.pairing.rename(tok, dev):
            save_tokens(State.pairing.tokens)
        return True

    def _tok(self):
        return self.headers.get("X-A2R-Token", "")

    def _x2(self):
        """نقل Link: نقل الملفات مع A2R Link — من غير توكن، شبكة البيت بس، والقبول من الشباك"""
        u = urlparse(self.path)
        if not u.path.startswith("/x2/"):
            return False
        ip = self.client_address[0]
        if not is_lan(ip):
            self._json(403, {"error": "not_lan"})
            return True
        if X2.recv is None:
            self._json(503, {"error": "not_ready"})
            return True
        q = {k: v[0] for k, v in parse_qs(u.query).items()}
        try:
            n = int(self.headers.get("Content-Length") or 0)
        except ValueError:
            n = -1
        if u.path == "/x2/data":
            try:
                self.connection.settimeout(60)
            except Exception:
                pass
            tune_data_socket(self.connection)
        try:
            r = x2_route(X2.recv, self.command, u.path, q, n, self.rfile, ip)
        except Exception:
            r = (500, {"error": "server"})
        if r is None:
            self._json(404, {"error": "no_route"})
        else:
            if r[0] >= 400 and u.path in ("/x2/offer", "/x2/data") and r[1].get("why"):
                # الرفض مكانش بيبان على الكمبيوتر خالص — الموبايل بس يقول «اتقطع»
                log("نقل Link اترفض/وقف: " + str(r[1]["why"]))
                State.toasts.put(("النقل مكمّلش", str(r[1]["why"])))
            self._json(r[0], r[1])
        return True

    def _serve_file(self, q, head=False):
        """ملف من أي بارتيشن: بث بتشغيل فوري (Range للتقديم والتأخير) أو نسخ بيكمّل.
        قراية بس — مفيش مسح ولا تعديل من الموبايل."""
        p = q.get("path", "")
        if not local_path_ok(p) or not os.path.isfile(p):
            return self._json(404, {"error": "not_found"})
        size = os.path.getsize(p)
        rng = parse_range_full(self.headers.get("Range"), size)
        if rng is None:
            self.send_response(416)
            self.send_header("Content-Range", "bytes */%d" % size)
            self.send_header("Content-Length", "0")
            self.end_headers()
            return None
        start, end = rng
        length = max(0, end - start + 1)
        partial = bool(self.headers.get("Range")) and (start > 0 or end < size - 1)
        self.send_response(206 if partial else 200)
        self.send_header("Content-Type", mime_of(p))
        self.send_header("Content-Length", str(length))
        self.send_header("Accept-Ranges", "bytes")
        if partial:
            self.send_header("Content-Range", "bytes %d-%d/%d" % (start, end, size))
        disp = "inline" if q.get("stream") == "1" else "attachment"
        self.send_header("Content-Disposition", "%s; filename*=UTF-8''%s" % (disp, quote(os.path.basename(p))))
        self.send_header("Cache-Control", "private, no-store")
        self.end_headers()
        if head or length == 0:
            return None
        try:
            self.connection.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        except Exception:
            pass
        with open(p, "rb") as f:
            f.seek(start)
            left = length
            while left > 0:
                b = f.read(min(512 * 1024, left))
                if not b:
                    break
                self.wfile.write(b)
                left -= len(b)
        if not self.headers.get("Range"):
            log("اتبعت للموبايل: " + os.path.basename(p))
        return None

    def do_HEAD(self):
        if not self._guard():
            return
        u = urlparse(self.path)
        q = {k: v[0] for k, v in parse_qs(u.query).items()}
        try:
            if u.path == "/file":
                return self._serve_file(q, head=True)
            self.send_response(404)
            self.send_header("Content-Length", "0")
            self.end_headers()
        except (BrokenPipeError, ConnectionResetError):
            pass

    def do_GET(self):
        if self._x2():
            return
        if not self._guard():
            return
        u = urlparse(self.path)
        q = {k: v[0] for k, v in parse_qs(u.query).items()}
        try:
            if u.path == "/hello":
                return self._json(200, x2_hello())
            if u.path == "/pad/status":
                return self._json(200, Pad.status(self._tok()))
            if u.path == "/info":
                x0, y0, w, h = screen_rect()
                return self._json(200, {"name": socket.gethostname(), "w": w, "h": h, "v": VERSION, "recv": RECV_DIR, "disk_free": free_space(RECV_DIR), "home": HOME, "macs": pc_macs(),
                                        "mons": GRAB.monitors(), "admin": SELF_ADMIN, "upload_resume": True})
            if u.path == "/upload/status":
                try:
                    size = int(q.get("size", "0"))
                except ValueError:
                    size = 0
                home_part_cleanup()
                return self._json(200, {"ok": True, "resume": True,
                                        "have": home_part_have(q.get("name", "file"), size, q.get("fp", "")) if size > 0 else 0,
                                        "size": size})
            if u.path == "/sysinfo":
                return self._json(200, sysinfo())
            if u.path == "/usage":
                days = int(q["days"]) if q.get("days", "").isdigit() else 31
                since = int(q["since"]) if q.get("since", "").isdigit() else 0
                return self._json(200, Usage.report(max(1, min(days, USAGE_KEEP_DAYS)), since))
            if u.path == "/clip":
                return self._json(200, {"text": clip_get()})
            if u.path == "/pc_clip":
                cp = dict(State.clip_push)
                if cp.get("text") and time.time() - float(cp.get("at") or 0) > 600:
                    cp = {"id": cp.get("id", 0), "text": "", "at": 0.0}
                State.clip_push = {"id": cp.get("id", 0), "text": "", "at": 0.0}
                return self._json(200, cp)
            if u.path == "/procs":
                return self._json(200, {"procs": list_procs()[:300], "self": os.getpid()})
            if u.path == "/frame.jpg":
                m = int(q["m"]) if q.get("m", "").isdigit() else None
                data, w, h, iw, ih, key, cur, mi = GRAB.grab(int(q.get("w", 1280)), int(q.get("q", 60)), m,
                                                             q.get("c", "1") != "0", q.get("h") or None)
                self.send_response(200 if data is not None else 204)
                self.send_header("Content-Type", "image/jpeg")
                self.send_header("Content-Length", str(len(data) if data is not None else 0))
                self.send_header("X-Screen", "%dx%d" % (w, h))
                if data is not None:
                    self.send_header("X-Img", "%dx%d" % (iw, ih))
                self.send_header("X-Hash", key)
                self.send_header("X-Mon", str(mi))
                self.send_header("X-Cursor", "%.5f,%.5f" % cur if cur else "-")
                self.send_header("Cache-Control", "no-store")
                self.end_headers()
                if data is not None:
                    self.wfile.write(data)
                return
            if u.path == "/outbox":
                # v2.0: A2R Home بيسأل «فيه حاجة ليا؟» — بيستنى لحد 25 ثانية لو مفيش (long-poll)
                w = q.get("wait", "0")
                wait = float(w) if re.match(r"^\d{1,2}(\.\d+)?$", w) else 0.0
                items = State.outbox.wait_for(self._tok(), wait)
                return self._json(200, {"items": items, "v": VERSION, "name": socket.gethostname()})
            if u.path == "/outbox/file":
                return self._outbox_file(q.get("id", ""))
            if u.path == "/files":
                # من غير path = البارتيشنات كلها + اختصارات (الموبايل الجديد).
                # الموبايل القديم كان بيفتح على Downloads\\A2R — بيبعت path فاضي برضه،
                # فهيشوف البارتيشنات والاختصارات ومنها «اللي جاي من الموبايل».
                p = q.get("path") or ""
                if not p:
                    os.makedirs(RECV_DIR, exist_ok=True)
                    return self._json(200, {"path": "", "up": None, "drives": True,
                                            "places": pc_places(), "items": pc_drives()})
                if not local_path_ok(p):
                    return self._json(403, {"error": "bad_path"})
                rp = os.path.realpath(p)
                if not os.path.isdir(rp):
                    return self._json(404, {"error": "not_found"})
                parent = os.path.dirname(rp)
                return self._json(200, {"path": rp, "up": parent if parent != rp else "",
                                        "items": list_dir(rp)})
            if u.path == "/file":
                return self._serve_file(q)
            self._json(404, {"error": "no_route"})
        except (BrokenPipeError, ConnectionResetError):
            pass
        except Exception as e:
            try:
                self._json(500, {"error": str(e)})
            except Exception:
                pass

    def _outbox_file(self, iid):
        it = State.outbox.for_token(iid, self._tok())
        if not it:
            return self._json(410, {"error": "gone"})
        size = it["size"]
        start = parse_range(self.headers.get("Range"), size)
        if start is None:
            return self._json(416, {"error": "bad_range"})
        self.send_response(206 if start else 200)
        self.send_header("Content-Type", "application/octet-stream")
        self.send_header("Content-Length", str(size - start))
        self.send_header("Accept-Ranges", "bytes")
        if start:
            self.send_header("Content-Range", "bytes %d-%d/%d" % (start, max(start, size - 1), size))
        self.send_header("X-A2R-Size", str(size))
        self.send_header("Content-Disposition", "attachment; filename*=UTF-8''" + quote(it["name"]))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        sent, last = start, 0.0
        try:
            with open(it["path"], "rb") as f:
                f.seek(start)
                while sent < size:
                    b = f.read(min(256 * 1024, size - sent))
                    if not b:
                        break
                    self.wfile.write(b)
                    sent += len(b)
                    if time.time() - last > 0.3:
                        last = time.time()
                        State.outbox.progress(iid, sent)
        finally:
            State.outbox.progress(iid, sent, sending=sent >= size)
        return None

    def do_POST(self):
        if self._x2():
            return
        if not self._guard():
            return
        u = urlparse(self.path)
        q = {k: v[0] for k, v in parse_qs(u.query).items()}
        try:
            if u.path == "/pad/pair":
                # ربط الدراع من غير كود: طلب → موافقة مرة واحدة على الكمبيوتر → توكن
                raw = self._body(4096)
                try:
                    d = json.loads(raw or b"{}")
                except Exception:
                    d = {}
                if not isinstance(d, dict) or not PadPair.clean_id(d.get("id", "")):
                    # أي طلب ربط يوصل يتسجل بسبب رفضه — ما يختفيش من اللوج
                    log("طلب ربط دراع وصل من %s واترفض: جسم الطلب مش مفهوم (%d بايت)"
                        % (self.client_address[0], len(raw or b"")))
                    return self._json(400, {"state": "bad_id"})
                st, tok = PadPair.request(d.get("id", ""), d.get("name", ""), self.client_address[0], ask=not d.get("quick"))
                if st == "approved":
                    return self._json(200, {"state": st, "token": tok, "name": socket.gethostname()})
                return self._json(200 if st in ("asking", "rejected") else 400, {"state": st})
            if u.path == "/pair":
                d = json.loads(self._body(4096) or b"{}")
                tok, err = State.pairing.pair(d.get("code", ""), d.get("device", ""))
                if err == "pair_closed":
                    log("موبايل بيحاول يتربط (%s) — لو ده موبايلك دوس «اربط موبايل جديد»" % self.client_address[0])
                    State.toasts.put(("موبايل بيحاول يتربط", "لو ده موبايلك: افتح الشباك ← الربط والأجهزة ← «اربط موبايل جديد»"))
                    return self._json(403, {"error": err})
                if err:
                    log("كود غلط من " + self.client_address[0])
                    return self._json(403, {"error": err})
                save_tokens(State.pairing.tokens)
                log("اتربط: %s (%s)" % (State.pairing.tokens[tok], self.client_address[0]))
                return self._json(200, {"token": tok, "name": socket.gethostname()})
            if u.path == "/input":
                d = json.loads(self._body(64 * 1024) or b"{}")
                cmds = d if isinstance(d, list) else [d]
                parsed = [parse_input(c) for c in cmds[:50]]
                warn = input_warning()
                try:
                    for c in parsed:
                        do_input(c)
                except InputBlocked:
                    return self._json(409, {"error": "blocked", "why": warn or "blocked"})
                return self._json(200, {"ok": True, "warn": warn} if warn else {"ok": True})
            if u.path == "/power":
                d = json.loads(self._body(4096) or b"{}")
                a = d.get("a")
                if a not in ("lock", "sleep", "shutdown", "restart", "cancel", "shutdown_in"):
                    return self._json(400, {"error": "bad_action"})
                if a in ("shutdown", "restart", "sleep", "shutdown_in") and d.get("confirm") is not True:
                    return self._json(400, {"error": "need_confirm"})
                if a == "shutdown_in":
                    try:
                        m = clamp_minutes(d.get("minutes"))
                    except (TypeError, ValueError):
                        return self._json(400, {"error": "bad_minutes"})
                    try:
                        shutdown_in(m)
                    except RuntimeError:
                        return self._json(400, {"error": "shutdown_failed"})
                    log("إطفاء بعد %d دقيقة" % m)
                    State.shutdown_at = int(time.time()) + m * 60
                    return self._json(200, {"ok": True, "at": State.shutdown_at})
                if a in ("shutdown", "restart", "cancel"):
                    # بننفّذ هنا علشان نعرف لو ويندوز رفض (قبل كده كان بيقول تمام على طول)
                    try:
                        do_power(a)
                    except RuntimeError:
                        return self._json(400, {"error": "shutdown_failed"})
                    State.shutdown_at = None if a == "cancel" else int(time.time()) + 5
                    log("أمر: " + a)
                    return self._json(200, {"ok": True})
                log("أمر: " + a)
                self._json(200, {"ok": True})
                threading.Timer(0.3, do_power, args=(a,)).start()
                return
            if u.path == "/kill":
                d = json.loads(self._body(4096) or b"{}")
                if d.get("confirm") is not True:
                    return self._json(400, {"error": "need_confirm"})
                try:
                    kill_proc(d.get("pid"))
                except (TypeError, ValueError) as e:
                    return self._json(400, {"error": str(e) if str(e) in ("protected", "no_such_pid", "kill_failed") else "bad_pid"})
                log("اتقفلت عملية %s" % d.get("pid"))
                return self._json(200, {"ok": True})
            if u.path == "/media":
                d = json.loads(self._body(1024) or b"{}")
                try:
                    media_key(d.get("action"))
                except ValueError:
                    return self._json(400, {"error": "bad_action"})
                except InputBlocked:
                    return self._json(403, {"error": "blocked"})
                return self._json(200, {"ok": True})
            if u.path == "/clip":
                d = json.loads(self._body(512 * 1024) or b"{}")
                t = d.get("text")
                if not isinstance(t, str) or len(t) > 200000:
                    return self._json(400, {"error": "bad_text"})
                clip_set(t)
                log("اتنسخ من الموبايل (%d حرف)" % len(t))
                return self._json(200, {"ok": True})
            if u.path == "/open":
                d = json.loads(self._body(8192) or b"{}")
                try:
                    url = validate_open_url(d.get("url"))
                except ValueError as e:
                    return self._json(400, {"error": str(e)})
                log("فتح لينك: " + url[:80])
                open_url(url)
                return self._json(200, {"ok": True})
            if u.path == "/outbox/done":
                d = json.loads(self._body(4096) or b"{}")
                iid = str(d.get("id", ""))
                it = State.outbox.get(iid)
                if not it or not State.outbox.done(iid, self._tok(), d.get("ok") is not False, str(d.get("err") or ""),
                                                    tokens=list(State.pairing.tokens)):
                    return self._json(404, {"error": "not_found"})
                if d.get("ok") is not False:
                    log("وصل للموبايل ✓ " + it["name"])
                    State.toasts.put(("وصل للموبايل ✓", it["name"]))
                else:
                    log("الموبايل مقدرش يحفظ %s: %s" % (it["name"], d.get("err") or ""))
                return self._json(200, {"ok": True})
            if u.path == "/upload":
                # حد الملف 1 تيرا، والحد العملي مساحة القرص. البايتات بتتكتب حتت حتت على طول.
                # استكمال زي Link: size=الحجم الكلي، offset=اللي وصل قبل كده، fp=بصمة الملف.
                # من غير size دي نسخة Home قديمة: سلوكها زي ما هو بالظبط (من الأول، والجزء بيتمسح لو اتقطع).
                try:
                    n = int(self.headers.get("Content-Length"))
                except (TypeError, ValueError):
                    log("رفع من الموبايل اترفض: مفيش حجم ملف في الطلب")
                    return self._json(411, {"error": "bad_length", "why": "الطلب جاي من غير حجم الملف"})
                if n < 0:
                    return self._json(400, {"error": "bad_length", "why": "حجم الملف في الطلب غلط"})
                name = safe_name(q.get("name", "file"))
                try:
                    total = int(q.get("size", "0") or 0)
                    offset = int(q.get("offset", "0") or 0)
                except ValueError:
                    total, offset = 0, 0
                resume = total > 0
                if resume:
                    if total > MAX_UPLOAD or offset < 0 or offset > total or n != total - offset:
                        return self._json(400, {"error": "bad_length", "why": "حجم الملف أو نقطة الاستكمال غلط",
                                                "have": home_part_have(name, total, q.get("fp", ""))})
                elif n > MAX_UPLOAD:
                    log("رفع من الموبايل اترفض: الملف أكبر من 1 تيرا")
                    return self._json(413, {"error": "bad_size", "why": "حجم الملف أكبر من الحد المسموح (1 تيرا)"})
                os.makedirs(RECV_DIR, exist_ok=True)
                if resume:
                    home_part_cleanup()
                    part = home_part_path(name, total, q.get("fp", ""))
                    os.makedirs(os.path.dirname(part), exist_ok=True)
                    have = home_part_have(name, total, q.get("fp", ""))
                    if offset != have:
                        # الموبايل يظبط نفسه على اللي عندنا فعلًا ويعيد من هنا
                        return self._json(409, {"error": "offset", "have": have,
                                                "why": "اللي وصل عند الكمبيوتر %s — هيكمل من هناك" % fmt_size(have)})
                    dst = os.path.join(RECV_DIR, name)  # الاسم النهائي يتحجز وقت الاكتمال بس
                else:
                    total, offset = n, 0
                    with _UPLOAD_LOCK:  # رفعين بنفس الاسم في نفس الوقت ميكتبوش فوق بعض
                        dst = unique_path(RECV_DIR, name)
                        part = dst + ".part"
                        open(part, "wb").close()  # حجز الاسم لحد ما يخلص
                frm = State.pairing.tokens.get(self._tok(), "الموبايل")
                iid = inbox().start(name, total, frm, got=offset)
                full = disk_full_body(n, RECV_DIR)  # اللي فاضل بس، اللي وصل موجود خلاص
                if full:
                    if not resume:
                        try:
                            os.remove(part)
                        except OSError:
                            pass
                    inbox().finish(iid, False, full["why"])
                    log("استقبال %s اترفض: %s" % (name, full["why"]))
                    State.toasts.put(("الاستقبال مكمّلش", full["why"]))
                    return self._json(507, full)
                if offset:
                    log("بيكمّل استقبال من «%s»: %s (وصل %s من %s)" % (frm, name, fmt_size(offset), fmt_size(total)))
                else:
                    log("بيستلم من «%s»: %s (%s)" % (frm, name, fmt_size(total)))
                State.toasts.put(("بيستلم من «%s»" % frm, "%s (%s)" % (name, fmt_size(total))))
                try:
                    self.connection.settimeout(60)  # سكوت 60 ثانية = اتقطع، مش تعليق للأبد
                except Exception:
                    pass
                tune_data_socket(self.connection)
                left, werr = n, None
                try:
                    with open(part, "ab" if offset else "wb", buffering=1024 * 1024) as f:
                        while left > 0:
                            b = self.rfile.read(min(1024 * 1024, left))
                            if not b:
                                break
                            f.write(b)
                            left -= len(b)
                            inbox().progress(iid, total - left)
                except OSError as e:
                    werr = e
                got = total - left
                # تأكيد صادق: الحجم اللي على القرص لازم يساوي الحجم الكلي (البروتوكول مفيهوش هاش)
                if werr is not None or left or not os.path.exists(part) or os.path.getsize(part) != total:
                    if not resume:
                        try:
                            os.remove(part)
                        except OSError:
                            pass
                    # في الاستكمال الـ .part يفضل: المحاولة الجاية تكمل من got
                    if werr is not None and not isinstance(werr, (TimeoutError, ConnectionError)):
                        code, body = write_error_body(werr)
                    else:
                        code = 400
                        body = {"error": "incomplete",
                                "why": "النقل اتقطع — وصل %s من %s%s" % (fmt_size(got), fmt_size(total),
                                       "، دوس ابعت تاني وهيكمل من مكانه" if resume else "")}
                    body["got"], body["size"], body["have"] = got, total, got if resume else 0
                    inbox().finish(iid, False, body["why"])
                    log("استقبال %s مكمّلش: %s" % (name, body["why"]))
                    State.toasts.put(("الاستقبال مكمّلش", body["why"]))
                    return self._json(code, body)
                with _UPLOAD_LOCK:
                    if resume:  # الاسم النهائي يتحجز دلوقتي بس (القديم محجوز من الأول بـ .part)
                        dst = unique_path(RECV_DIR, name)
                    os.replace(part, dst)
                inbox().finish(iid, True)
                log("وصل من الموبايل: " + os.path.basename(dst))
                State.toasts.put(("وصل من الموبايل ✓", os.path.basename(dst)))
                return self._json(200, {"ok": True, "path": dst, "size": total, "resumed_from": offset})
            self._json(404, {"error": "no_route"})
        except ValueError as e:
            self._json(400, {"error": str(e)})
        except (BrokenPipeError, ConnectionResetError):
            pass
        except Exception as e:
            try:
                self._json(500, {"error": str(e)})
            except Exception:
                pass


def udp_loop():
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    s.bind(("", UDP_PORT))
    while True:
        try:
            data, addr = s.recvfrom(256)
            if data.strip() == DISCOVER_MAGIC and is_lan(addr[0]):
                s.sendto(discovery_reply(socket.gethostname()), addr)
                seen = getattr(udp_loop, "_seen", None)
                if seen is None:
                    seen = udp_loop._seen = {}
                if time.time() - seen.get(addr[0], 0) > 60:
                    seen[addr[0]] = time.time()
                    log("اكتشاف: موبايل من %s سأل عن الكمبيوتر وردينا عليه" % addr[0])
            elif data.strip() == SHOW_MAGIC and addr[0] == "127.0.0.1":
                State.show_req = True  # حد فتح البرنامج تاني وهو شغال → نظهر الشباك
        except Exception:
            time.sleep(0.5)


def local_ips():
    ips = set()
    try:
        u = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        u.connect(("10.255.255.255", 1))
        ips.add(u.getsockname()[0])
        u.close()
    except Exception:
        pass
    try:
        for i in socket.getaddrinfo(socket.gethostname(), None, socket.AF_INET):
            ips.add(i[4][0])
    except Exception:
        pass
    return sorted(ip for ip in ips if not ip.startswith("127."))


# ---------------------------------------------------------------- استهلاك النت + المواقع (v1.4 — لشاشة «استهلاك الأجهزة» في A2R Home)
# - كل 3 دقايق: عدّادات كروت الشبكة (Get-NetAdapterStatistics) + كاش الـ DNS (Get-DnsClientCache) في أمر PowerShell واحد مستخبي.
# - تاريخ كروم وإيدج بيتقري وقت الطلب بس (من نسخة من ملف History، علشان الملف بيبقى مقفول والمتصفح مفتوح).
# - كل حاجة بتتحفظ على الكمبيوتر ده بس (APPDATA\A2R-PC\usage.json) وبتتبعت لـ A2R Home على الشبكة الداخلية بالتوكن.

USAGE_KEEP_DAYS = 62
USAGE_EVERY_S = 180
USAGE_FRESH_S = 60  # طلب الاستهلاك بياخد عيّنة جديدة لو آخر عيّنة ناجحة أقدم من كده
_VIRTUAL = re.compile(r"hyper-v|virtual|vmware|vbox|virtualbox|loopback|tap-|tap |wintun|wireguard|vethernet|pseudo|wan miniport|bluetooth|teredo|isatap|npcap|kernel debug", re.I)
_DNS_SKIP = re.compile(r"(\.in-addr\.arpa|\.ip6\.arpa|\.local|\.lan|\.home|\.localdomain|^localhost|^wpad|^isatap)\.?$", re.I)
_HOST_OK = re.compile(r"^(?:[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?\.)+(?:[a-z]{2,63}|xn--[a-z0-9-]{1,59})$")

PS_USAGE = (
    "$ErrorActionPreference='SilentlyContinue';"
    "$a=@(Get-NetAdapter | ForEach-Object { $s = $_ | Get-NetAdapterStatistics;"
    " [pscustomobject]@{n=$_.Name; d=$_.InterfaceDescription; m=[string]$_.PhysicalMediaType; up=[string]$_.Status;"
    " rx=[int64]$s.ReceivedBytes; tx=[int64]$s.SentBytes} });"
    "$d=@(Get-DnsClientCache | Select-Object -ExpandProperty Entry -Unique);"
    "[pscustomobject]@{a=$a; d=$d} | ConvertTo-Json -Compress -Depth 4"
)


def day_key(t=None):
    return time.strftime("%Y-%m-%d", time.localtime(time.time() if t is None else t))


def adapter_kind(desc, media):
    """w = واي فاي، e = كابل، m = موبايل/مودم، v = افتراضي (مش بيتحسب)"""
    s = "%s %s" % (desc or "", media or "")
    if _VIRTUAL.search(s):
        return "v"
    if re.search(r"802\.11|wi-?fi|wireless lan|\bwlan\b", s, re.I):
        return "w"
    if re.search(r"wireless wan|mobile broadband|\bwwan\b|\blte\b|\b[45]g\b|broadband modem|\brndis\b|remote ndis", s, re.I):
        return "m"
    return "e"


def parse_ps_usage(text):
    """رد PowerShell → (كروت [(name, desc, kind, rx, tx)], [دومينات])"""
    try:
        o = json.loads((text or "").strip() or "{}")
    except ValueError:
        return [], []
    if not isinstance(o, dict):
        return [], []
    a = o.get("a") or []
    if isinstance(a, dict):  # PowerShell بيرجع عنصر واحد من غير []
        a = [a]
    out = []
    for x in a:
        if not isinstance(x, dict) or not x.get("n"):
            continue
        try:
            rx, tx = int(x.get("rx") or 0), int(x.get("tx") or 0)
        except (TypeError, ValueError):
            continue
        out.append((str(x["n"]), str(x.get("d") or ""), adapter_kind(x.get("d"), x.get("m")), rx, tx))
    d = o.get("d") or []
    if isinstance(d, str):
        d = [d]
    hosts = []
    for h in d:
        h = norm_host(h)
        if h and h not in hosts:
            hosts.append(h)
    return out, hosts


def norm_host(h):
    h = str(h or "").strip().lower().rstrip(".")
    if h.startswith("www."):
        h = h[4:]
    if not h or _DNS_SKIP.search(h + ".") or _DNS_SKIP.search(h) or not _HOST_OK.match(h):
        return ""
    return h


def counter_delta(last, cur):
    """العدّاد بيتصفّر لما الكمبيوتر يعمل ريستارت أو الكارت يتفصل → الجديد كله"""
    if cur < 0 or last is None or last < 0:
        return 0
    return cur - last if cur >= last else cur


def usage_apply(st, adapters, hosts, now):
    """يحدّث الحالة المحفوظة بلقطة جديدة. st = {"last": {name: [rx, tx]}, "days": {day: {"ad": {...}, "dns": {...}}}}"""
    dk = day_key(now)
    days = st.setdefault("days", {})
    day = days.setdefault(dk, {})
    ad = day.setdefault("ad", {})
    last = st.get("last") or {}
    first_run = "last" not in st
    new_last = {}
    for name, desc, kind, rx, tx in adapters:
        prev = last.get(name)
        if not first_run:
            if prev is None:
                drx, dtx = 0, 0  # كارت جديد ظهر: نبدأ نعد من دلوقتي
            else:
                drx, dtx = counter_delta(prev[0], rx), counter_delta(prev[1], tx)
            if drx or dtx:
                e = ad.setdefault(name, {"k": kind, "d": desc[:80], "rx": 0, "tx": 0})
                e["rx"] += drx
                e["tx"] += dtx
                e["k"] = kind
        new_last[name] = [rx, tx]
    st["last"] = new_last
    dns = day.setdefault("dns", {})
    t = int(now * 1000)
    for h in hosts:
        e = dns.get(h)
        if e is None:
            if len(dns) < 3000:
                dns[h] = [t, t, 1]
        else:
            e[1] = t
            e[2] += 1
    cut = day_key(now - USAGE_KEEP_DAYS * 86400)
    for k in [k for k in days if k < cut]:
        del days[k]
    st["t"] = t
    return st


def chrome_time_ms(v):
    """وقت كروم = ميكروثانية من 1601 → ميلي ثانية من 1970"""
    try:
        v = int(v)
    except (TypeError, ValueError):
        return 0
    return max(0, v // 1000 - 11644473600000)


def ms_to_chrome(ms):
    return (int(ms) + 11644473600000) * 1000


def url_host(u):
    try:
        p = urlparse(u)
    except ValueError:
        return ""
    if p.scheme not in ("http", "https"):
        return ""
    return norm_host(p.hostname or "") or (p.hostname or "")


def browser_profiles(local_appdata):
    """كل ملفات History لكروم وإيدج (كل البروفايلات)"""
    out = []
    for b, rel in (("Chrome", ("Google", "Chrome", "User Data")), ("Edge", ("Microsoft", "Edge", "User Data")),
                   ("Brave", ("BraveSoftware", "Brave-Browser", "User Data"))):
        base = os.path.join(local_appdata, *rel)
        try:
            names = sorted(os.listdir(base))
        except OSError:
            continue
        for n in names:
            if n == "Default" or n.startswith("Profile "):
                h = os.path.join(base, n, "History")
                if os.path.isfile(h):
                    out.append((b, n, h))
    return out


def read_history(path, since_ms, limit=4000, tmp_dir=None):
    """ينسخ ملف History ويقرا الزيارات من بعد since_ms. بيرجع [(ms, url, title)]"""
    import shutil
    import sqlite3
    import tempfile
    tmp_dir = tmp_dir or tempfile.gettempdir()
    cp = os.path.join(tmp_dir, "a2r_hist_%d_%d.db" % (os.getpid(), threading.get_ident()))
    rows = []
    try:
        shutil.copyfile(path, cp)
        for ext in ("-wal", "-journal"):
            if os.path.isfile(path + ext):
                try:
                    shutil.copyfile(path + ext, cp + ext)
                except OSError:
                    pass
        con = sqlite3.connect("file:%s?mode=ro" % cp.replace("\\", "/"), uri=True, timeout=3)
        try:
            cur = con.execute(
                "SELECT v.visit_time, u.url, u.title FROM visits v JOIN urls u ON u.id = v.url "
                "WHERE v.visit_time > ? ORDER BY v.visit_time DESC LIMIT ?", (ms_to_chrome(since_ms), int(limit)))
            for vt, url, title in cur:
                rows.append((chrome_time_ms(vt), url or "", title or ""))
        finally:
            con.close()
    except Exception:
        pass
    finally:
        for f in (cp, cp + "-wal", cp + "-journal"):
            try:
                os.remove(f)
            except OSError:
                pass
    rows.reverse()
    return rows


def history_sites(rows, browser, max_url=500):
    """زيارات متتالية لنفس الموقع (في خلال 10 دقايق) = زيارة واحدة فيها كل الروابط"""
    out = []
    for ms, url, title in rows:
        h = url_host(url)
        if not h:
            continue
        c = out[-1] if out else None
        if c and c["h"] == h and 0 <= ms - c["e"] <= 600000:
            c["e"] = ms
            if url not in c["us"] and len(c["us"]) < 20:
                c["us"].append(url[:max_url])
            if title and not c.get("ti"):
                c["ti"] = title[:120]
        else:
            out.append({"t": ms, "e": ms, "h": h, "b": browser, "us": [url[:max_url]], "ti": title[:120]})
    return out


def usage_report(st, days, sites, now_ms, name, err=""):
    """الرد اللي A2R Home بياخده (نفس شكل A2R Link)"""
    keys = sorted(st.get("days", {}))[-max(1, days):]
    darr, adapters, dns = [], [], []
    for k in keys:
        d = st["days"][k]
        w = m = 0
        for an, e in (d.get("ad") or {}).items():
            tot = int(e.get("rx", 0)) + int(e.get("tx", 0))
            if e.get("k") == "v":
                continue
            if e.get("k") == "m":
                m += tot
            else:
                w += tot
            adapters.append({"d": k, "n": an, "k": e.get("k"), "rx": e.get("rx", 0), "tx": e.get("tx", 0)})
        darr.append({"d": k, "w": w, "m": m, "appsM": False})
        for h, e in (d.get("dns") or {}).items():
            dns.append({"d": k, "h": h, "t": e[0], "e": e[1], "n": e[2]})
    out = {"a2r": "pc", "v": VERSION, "id": "pc-" + re.sub(r"[^a-z0-9]", "", name.lower())[:20], "name": name,
           "model": "Windows", "now": now_ms, "kind": "pc",
           "perm": {"usage": True, "access": True, "history": bool(sites is not None)},
           "days": darr, "apps": [], "adapters": adapters, "dns": dns, "sites": sites or [],
           "usage_at": int(st.get("t") or 0)}  # وقت آخر عيّنة عدّادات ناجحة (ms)
    if err:  # سبب واضح بدل أصفار صامتة لو قراءة العدّادات فشلت
        out["usage_err"] = err
    return out


class Usage:
    lock = threading.Lock()
    sample_lock = threading.Lock()  # عيّنة واحدة في المرة: عيّنتين مع بعض ممكن يتطبقوا بترتيب معكوس ويبوّظوا الفرق
    file = None
    st = None
    last_err = ""
    last_try = 0.0   # آخر محاولة قراءة عدّادات
    last_ok = 0.0    # آخر قراءة عدّادات ناجحة
    _logged_err = ""  # علشان نفس السبب ما يتكتبش في السجل كل مرة

    @classmethod
    def load(cls):
        cls.file = os.path.join(APP_DIR, "usage.json")
        try:
            with open(cls.file, "r", encoding="utf-8") as f:
                cls.st = json.load(f)
            if not isinstance(cls.st, dict):
                cls.st = {}
        except Exception:
            cls.st = {}
        try:
            cls.last_ok = float(cls.st.get("t") or 0) / 1000.0
        except (TypeError, ValueError):
            cls.last_ok = 0.0

    @classmethod
    def save(cls):
        try:
            os.makedirs(APP_DIR, exist_ok=True)
            tmp = cls.file + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(cls.st, f, ensure_ascii=False)
            os.replace(tmp, cls.file)
        except Exception:
            pass

    @classmethod
    def _fail(cls, err):
        cls.last_err = err
        if err != cls._logged_err:  # نفس السبب مرة واحدة في السجل، مش كل عيّنة
            cls._logged_err = err
            log("استهلاك الشبكة: " + err)
        return False

    @classmethod
    def sample(cls, if_stale=False):
        """عيّنة عدّادات جديدة. if_stale: بس لو آخر نجاح قديم ومفيش محاولة قريبة
        (طلب الاستهلاك). بيرجع True لو العدّادات اتقرت فعلًا."""
        if not IS_WIN:
            return False
        with cls.sample_lock:
            now = time.time()
            if if_stale and (now - cls.last_ok <= USAGE_FRESH_S or now - cls.last_try <= USAGE_FRESH_S):
                return now - cls.last_ok <= USAGE_FRESH_S
            cls.last_try = now
            try:
                r = subprocess.run(["powershell", "-NoProfile", "-NonInteractive", "-ExecutionPolicy", "Bypass", "-Command", PS_USAGE],
                                   capture_output=True, timeout=60, creationflags=0x08000000)
                ads, hosts = parse_ps_usage(decode_console(r.stdout))
                if not ads:
                    detail = re.sub(r"\s+", " ", decode_console(r.stderr or b"")).strip()[:160]
                    return cls._fail("تعذر قراءة عدّادات بطاقات الشبكة" +
                                     (": " + detail if detail else " (لم تُرجع أي بطاقة شبكة)"))
                with cls.lock:
                    usage_apply(cls.st, ads, hosts, time.time())
                    cls.save()
                cls.last_ok = time.time()
                cls.last_err = ""
                cls._logged_err = ""
                return True
            except Exception as e:
                return cls._fail("تعذر قراءة عدّادات بطاقات الشبكة: %s" % str(e)[:160])

    @classmethod
    def loop(cls):
        if cls.st is None:
            cls.load()
        while True:
            cls.sample()
            time.sleep(USAGE_EVERY_S)

    @classmethod
    def report(cls, days, since_ms):
        if cls.st is None:
            cls.load()
        # عيّنة حديثة قبل الرد لو آخر واحدة قديمة، بدل ما نرد بأرقام من 3 دقايق فاتوا
        cls.sample(if_stale=True)
        share_hist = bool(load_settings().get("share_browser_history", True))
        sites = []
        la = os.environ.get("LOCALAPPDATA") or ""
        ok = False
        if share_hist:
            floor = int(time.time() * 1000) - min(days, USAGE_KEEP_DAYS) * 86400000
            for b, prof, path in browser_profiles(la) if la else []:
                ok = True
                sites += history_sites(read_history(path, max(since_ms, floor)), b if prof == "Default" else "%s (%s)" % (b, prof))
            sites.sort(key=lambda s: s["t"])
        with cls.lock:
            st = json.loads(json.dumps(cls.st))
        return usage_report(st, days, sites[-6000:] if ok else None, int(time.time() * 1000), socket.gethostname(),
                            err=cls.last_err)


# ---------------------------------------------------------------- الجدار الناري + التشغيل مع ويندوز (v1.3)
FW_RULE = "A2R PC"
RUN_KEY = r"Software\Microsoft\Windows\CurrentVersion\Run"
RUN_NAME = "A2R PC"


def _open_path(path):
    try:
        if IS_WIN:
            os.startfile(path)
        else:
            subprocess.Popen(["xdg-open", path])
        return True
    except Exception as e:
        log("مقدرتش أفتح %s: %s" % (path, e))
        return False


def exe_path():
    return sys.executable if getattr(sys, "frozen", False) else os.path.abspath(sys.argv[0])


def firewall_cmd(exe):
    """أمر واحد (cmd /c) بيمسح قواعد A2R القديمة ويضيف قاعدتين للبرنامج ده بس وللشبكة الداخلية بس
    (remoteip=localsubnet) — TCP 47800 و UDP 47801 و UDP 47811 (رادار Link) و UDP 47820 (دراع اللعب). بيشتغل في أي نوع شبكة (Private/Public)."""
    q = '"%s"' % exe
    parts = ['netsh advfirewall firewall delete rule name="%s"' % FW_RULE]
    for proto, port in (("TCP", HTTP_PORT), ("UDP", UDP_PORT), ("UDP", LINK_UDP), ("UDP", PAD_PORT)):
        parts.append('netsh advfirewall firewall add rule name="%s" dir=in action=allow program=%s protocol=%s localport=%d '
                     'remoteip=localsubnet profile=any enable=yes' % (FW_RULE, q, proto, port))
    return " & ".join(parts)


def firewall_rule_ok(text, exe):
    """القاعدة سليمة بس لو فيها البورتات الأربعة ومسار البرنامج الحالي نفسه —
    لو الـ exe اتنقل/اتحدّث لمكان تاني القاعدة القديمة بتشاور على مكان فاضي وويندوز بيمنع
    من غير ما يبان (كان بيقول «مسموح ✓» والكمبيوتر مش ظاهر في Link)."""
    t = (text or "").lower().replace("/", "\\")
    if not all(str(port) in t for port in (HTTP_PORT, UDP_PORT, LINK_UDP, PAD_PORT)):
        return False
    return (exe or "").lower().replace("/", "\\") in t


def firewall_ok():
    if not IS_WIN:
        return None
    try:
        r = subprocess.run(["netsh", "advfirewall", "firewall", "show", "rule", "name=" + FW_RULE, "verbose"],
                           capture_output=True, timeout=10, creationflags=0x08000000)
        return r.returncode == 0 and firewall_rule_ok((r.stdout or b"").decode("utf-8", "ignore"), exe_path())
    except Exception:
        return None


def firewall_allow():
    """بيطلب صلاحية أدمن (رسالة UAC) مرة واحدة ويضيف القاعدة."""
    if not IS_WIN:
        return False
    r = ctypes.windll.shell32.ShellExecuteW(None, "runas", "cmd.exe", "/c " + firewall_cmd(exe_path()), None, 0)
    return r > 32


def startup_value(exe):
    return '"%s" --tray' % exe


def startup_get():
    if not IS_WIN:
        return False
    try:
        import winreg
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, RUN_KEY) as k:
            v, _ = winreg.QueryValueEx(k, RUN_NAME)
            return bool(v)
    except OSError:
        return False


def startup_set(on):
    if not IS_WIN:
        return
    import winreg
    with winreg.OpenKey(winreg.HKEY_CURRENT_USER, RUN_KEY, 0, winreg.KEY_SET_VALUE) as k:
        if on:
            winreg.SetValueEx(k, RUN_NAME, 0, winreg.REG_SZ, startup_value(exe_path()))
        else:
            try:
                winreg.DeleteValue(k, RUN_NAME)
            except OSError:
                pass



# ---------------------------------------------------------------- التحديث التلقائي (GitHub Releases pc-v*)
# بيشيك على آخر إصدار pc-v* في a2ra2r/A2R-Home أول ما يفتح وكل 6 ساعات، ويورّي «في تحديث جديد».
# ملف التحديث نفسه بينزل في فولدر التنزيلات فعلًا (أحمد طلبه 2026-12-31 علشان يلاقيه هناك)
# وبيفضل هناك بعد التركيب؛ ملفات التركيب الداخلية بس (pending/ok/المساعد) في APPDATA.
# التنزيل بيكمّل من مكانه وبيتأكد من الحجم (+ sha256 لو الريليز مديه). التركيب: مساعد صغير بيستنى
# البرنامج يقفل، يبدّل الـ exe (الإعدادات والربط في APPDATA مش بيتلمسوا)، ويشغّل الجديد؛
# لو الجديد مفتحش في 30 ثانية (مكتبش علامة «اشتغلت») بيرجّع القديم لوحده.
UPDATE_REPO = "a2ra2r/A2R-Home"
UPDATE_DIR = os.path.join(APP_DIR, "update")
UPDATE_PENDING = os.path.join(UPDATE_DIR, "pending.json")
UPDATE_OK = os.path.join(UPDATE_DIR, "started.ok")


def update_download_path(info):
    """مكان ملف التحديث اللي بينزل: فولدر التنزيلات نفسه (المعروف لويندوز حتى لو
    متحوّل لمكان تاني)، باسم فيه رقم النسخة علشان يتلاقى ويتعرف."""
    return os.path.join(downloads_dir(),
                        "A2R-PC-%s.%s" % (info["version"], info.get("kind") or "exe"))


def parse_version(v):
    m = re.fullmatch(r"v?(\d+)\.(\d+)\.(\d+)", str(v or "").strip())
    return tuple(int(x) for x in m.groups()) if m else None


def pick_pc_release(releases, current=VERSION):
    """من رد GitHub releases: أحدث pc-vX.Y.Z أكبر من الحالي. الشكل الجديد ملف واحد
    A2R-PC.exe زي A2R SYSTEM (أحمد طلبه 2026-12-31)، وA2R-PC.zip بتاع شكل المجلد
    القديم احتياطي لو إصدار نشره.

    لو في نسخة أحدث بس ملفها مش من الشكلين دول (حصل فعلًا: نسخة 2.0.30 كانت
    بتدوّر على A2R-PC.exe بس والريليزات من 2.0.31 بتنشر A2R-PC.zip بس، ففضلت
    تقول «أحدث نسخة» وهي قديمة): بنرجّعها kind=manual علشان البرنامج يقول صراحة
    إن في تحديث ويفتح صفحة التنزيل، بدل ما يسكت على نسخة قديمة."""
    cur = parse_version(current) or (0, 0, 0)
    best = None
    manual = None
    for r in releases or []:
        if not isinstance(r, dict) or r.get("draft"):
            continue
        m = re.fullmatch(r"pc-v(\d+\.\d+\.\d+)", str(r.get("tag_name") or ""))
        if not m:
            continue
        ver = parse_version(m.group(1))
        if not ver or ver <= cur:
            continue
        if not manual or ver > manual[0]:
            page = str(r.get("html_url") or "")
            if not page.startswith("https://github.com/" + UPDATE_REPO + "/releases/"):
                page = "https://github.com/" + UPDATE_REPO + "/releases/tag/" + str(r.get("tag_name"))
            manual = (ver, {"version": m.group(1), "url": page, "size": 0,
                            "kind": "manual", "sha256": ""})
        if best and ver <= best[0]:
            continue
        assets = {}
        sums_url = ""
        for a in r.get("assets") or []:
            if not isinstance(a, dict):
                continue
            an = str(a.get("name") or "").lower()
            au = str(a.get("browser_download_url") or "")
            if an in ("a2r-pc.zip", "a2r-pc.exe"):
                assets[an] = a
            elif an in ("sha256sums.txt", "sha256sums") and au.startswith("https://github.com/" + UPDATE_REPO + "/releases/download/"):
                sums_url = au
        for name in ("a2r-pc.exe", "a2r-pc.zip"):
            a = assets.get(name)
            if not a:
                continue
            url = str(a.get("browser_download_url") or "")
            size = int(a.get("size") or 0)
            if size <= 0 or not url.startswith("https://github.com/" + UPDATE_REPO + "/releases/download/"):
                continue
            digest = str(a.get("digest") or "")
            best = (ver, {"version": m.group(1), "url": url, "size": size, "kind": name.rsplit(".", 1)[1],
                          "name": str(a.get("name") or name),
                          "sums_url": sums_url,
                          "sha256": digest[7:].lower() if digest.startswith("sha256:") else ""})
            break
    if best:
        return best[1]
    return manual[1] if manual else None


def _bat_path_ok(p):
    s = str(p or "")
    return bool(s) and not any(ch in s for ch in ('"', '\r', '\n', '&', '|', '^', '!', '<', '>'))


def update_helper_bat(exe, new_exe, pid, ok_file):
    """نص المساعد اللي بيبدّل الـ exe بعد ما البرنامج يقفل وبيرجّع القديم لو الجديد مفتحش."""
    for x in (exe, new_exe, ok_file):
        if not _bat_path_ok(x):
            raise ValueError("مسار غير آمن لسكربت التحديث: " + str(x))
    esc = lambda x: str(x).replace("%", "%%")
    lines = [
        "@echo off",
        "setlocal",
        # متغيرات PyInstaller بتاعة النسخة اللي شغالة دلوقتي ما تتورّثش للنسخة
        # الجديدة: لو وصلها _PYI_PARENT_PROCESS_LEVEL من غير
        # _PYI_APPLICATION_HOME_DIR الملف الواحد بيفتكر إنه المرحلة التانية
        # وبيوقف برسالة «_PYI_APPLICATION_HOME_DIR ... is not defined»
        # (حصل فعلًا عند أحمد 2026-12-31 والبرنامج رجع للقديم بعد شوية).
        'set "_PYI_APPLICATION_HOME_DIR="',
        'set "_PYI_ARCHIVE_FILE="',
        'set "_PYI_PARENT_PROCESS_LEVEL="',
        'set "_PYI_SPLASH_IPC="',
        'set "_MEIPASS2="',
        'set "PYINSTALLER_RESET_ENVIRONMENT=1"',
        'set "EXE=' + esc(exe) + '"',
        'set "NEW=' + esc(new_exe) + '"',
        'set "OK=' + esc(ok_file) + '"',
        'set "BAK=%EXE%.bak"',
        'for %%I in ("%EXE%") do set "DIR=%%~dpI"',
        ":wait",
        'tasklist /FI "PID eq %d" 2>nul | find "%d" >nul && (timeout /t 1 /nobreak >nul & goto wait)' % (pid, pid),
        'copy /Y "%EXE%" "%BAK%" >nul',
        'del "%OK%" 2>nul',
        'copy /Y "%NEW%" "%EXE%" >nul || goto rollback',
        'start "" "%EXE%"',
        "set /a n=0",
        ":check",
        'if exist "%OK%" goto done',
        "timeout /t 1 /nobreak >nul",
        "set /a n+=1",
        "if %n% LSS 30 goto check",
        'taskkill /IM "' + esc(os.path.basename(exe)) + '" /F >nul 2>nul',
        "timeout /t 2 /nobreak >nul",
        ":rollback",
        'copy /Y "%BAK%" "%EXE%" >nul',
        'start "" "%EXE%"',
        ":done",
        'del "%BAK%" 2>nul',
        # ملف التحديث اللي نزل في التنزيلات بيفضل مكانه (أحمد عايزه هناك) — ما يتمسحش
        # التحديث من شكل المجلد القديم للملف الواحد: بعد ما الجديد اشتغل فعلًا
        # نمسح _internal والعلامة اللي جنبه فيبقى ملف واحد بس. المسح هنا بس
        # (بعد علامة النجاح) عشان لو الجديد مفتحش الرجوع للقديم يلاقي ملفاته.
        'if exist "%DIR%a2r-pc.marker" rmdir /S /Q "%DIR%_internal" 2>nul',
        'if exist "%DIR%a2r-pc.marker" del "%DIR%a2r-pc.marker" 2>nul',
    ]
    return "\r\n".join(lines) + "\r\n"


def update_helper_bat_dir(install_dir, staged_dir, pid, ok_file):
    """مساعد تركيب شكل المجلد: بيستنى البرنامج يقفل، يحتفظ بنسخة من الـexe ومجلد
    _internal الحاليين، ينسخ الجديد مكانهم (robocopy علشان لو المجلدات على درايفات
    مختلفة)، يشغّل الجديد، ولو مفتحش في 30 ثانية يرجّع القديم زي ما كان."""
    for x in (install_dir, staged_dir, ok_file):
        if not _bat_path_ok(x):
            raise ValueError("مسار غير آمن لسكربت التحديث: " + str(x))
    esc = lambda x: str(x).replace("%", "%%")
    lines = [
        "@echo off",
        "setlocal",
        # متغيرات PyInstaller بتاعة النسخة اللي شغالة دلوقتي ما تتورّثش للنسخة
        # الجديدة: لو وصلها _PYI_PARENT_PROCESS_LEVEL من غير
        # _PYI_APPLICATION_HOME_DIR الملف الواحد بيفتكر إنه المرحلة التانية
        # وبيوقف برسالة «_PYI_APPLICATION_HOME_DIR ... is not defined»
        # (حصل فعلًا عند أحمد 2026-12-31 والبرنامج رجع للقديم بعد شوية).
        'set "_PYI_APPLICATION_HOME_DIR="',
        'set "_PYI_ARCHIVE_FILE="',
        'set "_PYI_PARENT_PROCESS_LEVEL="',
        'set "_PYI_SPLASH_IPC="',
        'set "_MEIPASS2="',
        'set "PYINSTALLER_RESET_ENVIRONMENT=1"',
        'set "DIR=' + esc(install_dir) + '"',
        'set "NEW=' + esc(staged_dir) + '"',
        'set "OK=' + esc(ok_file) + '"',
        'set "BAK=%DIR%\\a2r-bak"',
        ":wait",
        'tasklist /FI "PID eq %d" 2>nul | find "%d" >nul && (timeout /t 1 /nobreak >nul & goto wait)' % (pid, pid),
        'if exist "%BAK%" rmdir /S /Q "%BAK%"',
        'mkdir "%BAK%"',
        'copy /Y "%DIR%\\A2R-PC.exe" "%BAK%\\A2R-PC.exe" >nul || goto rollback',
        'if exist "%DIR%\\_internal" move "%DIR%\\_internal" "%BAK%\\_internal" >nul || goto rollback',
        'del "%OK%" 2>nul',
        'robocopy "%NEW%\\_internal" "%DIR%\\_internal" /E /NFL /NDL /NJH /NJS /NC /NS >nul',
        'if errorlevel 8 goto rollback',
        'copy /Y "%NEW%\\A2R-PC.exe" "%DIR%\\A2R-PC.exe" >nul || goto rollback',
        'copy /Y "%NEW%\\a2r-pc.marker" "%DIR%\\a2r-pc.marker" >nul 2>nul',
        'start "" "%DIR%\\A2R-PC.exe"',
        "set /a n=0",
        ":check",
        'if exist "%OK%" goto done',
        "timeout /t 1 /nobreak >nul",
        "set /a n+=1",
        "if %n% LSS 30 goto check",
        'taskkill /IM "A2R-PC.exe" /F >nul 2>nul',
        "timeout /t 2 /nobreak >nul",
        ":rollback",
        'if exist "%DIR%\\_internal" rmdir /S /Q "%DIR%\\_internal"',
        'if exist "%BAK%\\_internal" move "%BAK%\\_internal" "%DIR%\\_internal" >nul',
        'if exist "%BAK%\\A2R-PC.exe" copy /Y "%BAK%\\A2R-PC.exe" "%DIR%\\A2R-PC.exe" >nul',
        'start "" "%DIR%\\A2R-PC.exe"',
        ":done",
        'if exist "%BAK%" rmdir /S /Q "%BAK%"',
        'if exist "%NEW%" rmdir /S /Q "%NEW%"',
    ]
    return "\r\n".join(lines) + "\r\n"


def extract_update_zip(zip_path, dest):
    """بيفك A2R-PC.zip بأمان (مفيش مسارات تطلع بره مجلد الفك) ويرجع مجلد البرنامج
    الجاهز (اللي فيه A2R-PC.exe و_internal والعلامة) أو None."""
    import zipfile
    try:
        if os.path.isdir(dest):
            shutil.rmtree(dest, ignore_errors=True)
        os.makedirs(dest, exist_ok=True)
        root = os.path.realpath(dest)
        with zipfile.ZipFile(zip_path) as z:
            for info in z.infolist():
                target = os.path.realpath(os.path.join(dest, info.filename))
                if target != root and not target.startswith(root + os.sep):
                    return None
            z.extractall(dest)
        for cand in (os.path.join(dest, "A2R-PC"), dest):
            if (os.path.isfile(os.path.join(cand, "A2R-PC.exe"))
                    and os.path.isdir(os.path.join(cand, "_internal"))
                    and os.path.isfile(os.path.join(cand, "a2r-pc.marker"))):
                return cand
    except Exception as e:
        log("فك تحديث المجلد فشل: %s" % e)
    return None


def update_mark_started():
    """أول ما النسخة الجديدة تفتح وتشغّل خدماتها: علامة للمساعد إن التحديث نجح.
    لو اللي فتح هو القديم (بعد رجوع): بنمسح الانتظار وبس."""
    try:
        with open(UPDATE_PENDING, "r", encoding="utf-8") as f:
            pend = json.load(f)
    except Exception:
        return
    try:
        if parse_version(pend.get("version")) == parse_version(VERSION):
            os.makedirs(UPDATE_DIR, exist_ok=True)
            with open(UPDATE_OK, "w", encoding="utf-8") as f:
                f.write(VERSION)
            State.toasts.put(("اكتمل التحديث ✓", "أصبح A2R PC بالإصدار v" + VERSION))
            log("نجح التحديث إلى v%s ✓" % VERSION)
        os.remove(UPDATE_PENDING)
    except Exception:
        pass


class Updater:
    lock = threading.Lock()
    avail = None        # {version,url,size,sha256}
    state = "idle"      # idle|checking|downloading|ready|failed
    got = 0
    speed = 0.0
    err = ""
    msg = ""            # نتيجة آخر فحص — بتظهر دايمًا في الشباك
    ready_path = ""
    ready_version = ""  # النسخة اللي نزلت خلاص وجاهزة (علشان ما تنزلش تاني كل فحص)
    _told = ""

    @classmethod
    def snapshot(cls):
        with cls.lock:
            return {"avail": dict(cls.avail) if cls.avail else None, "state": cls.state,
                    "got": cls.got, "speed": cls.speed, "err": cls.err, "msg": cls.msg}

    @classmethod
    def check(cls, opener=None):
        with cls.lock:
            if cls.state in ("checking", "downloading"):
                return cls.avail
            prev_state = cls.state  # ready/failed ما يضيعوش بمجرد فحص جديد
            cls.state = "checking"
            cls.msg = "جارٍ التحقق من وجود تحديث…"
        try:
            # per_page=100: ريليزات Home (v1.0.N) كتير وممكن تزق ريليز الكمبيوتر
            # بره أول 30 لو عدّى وقت من غير تحديث PC، فيبان إنه مفيش تحديث.
            req = urllib.request.Request(
                "https://api.github.com/repos/%s/releases?per_page=100" % UPDATE_REPO,
                headers={"Accept": "application/vnd.github+json", "User-Agent": "A2R-PC/" + VERSION})
            with (opener or urllib.request.urlopen)(req, timeout=20) as r:
                releases = json.loads(r.read().decode("utf-8"))
            found = pick_pc_release(releases)
            err = ""
        except Exception:
            found = None
            err = "تعذر الاتصال بـGitHub — تحقق من الاتصال بالإنترنت وحاول مرة أخرى"
        with cls.lock:
            cls.state = prev_state if cls.state == "checking" else cls.state
            if err:
                cls.msg = err
                log("فحص التحديث: " + err)
            elif found:
                cls.msg = "يتوفر إصدار جديد: A2R PC v" + found["version"]
            else:
                cls.avail = None
                cls.state = "idle"
                cls.msg = "أنت تستخدم أحدث إصدار (v%s) ✓" % VERSION
                log("فحص التحديث: الإصدار الحالي هو الأحدث v" + VERSION)
            if found:
                cls.avail = found
                if found.get("kind") == "manual":
                    # نسخة أحدث موجودة بس ملفها مش شكل يقدر ينزّله ويركّبه لوحده:
                    # نقول صراحة ونفتح صفحة التنزيل بدوسة، ما نقولش «أحدث نسخة».
                    cls.state = "idle"
                    cls.msg = "يتوفر إصدار جديد v%s — يلزم تنزيله يدويًا مرة واحدة من صفحة الإصدارات" % found["version"]
                    if cls._told != found["version"]:
                        cls._told = found["version"]
                        State.toasts.put(("يتوفر تحديث جديد", "A2R PC v%s — افتح البرنامج واضغط «افتح صفحة التنزيل»" % found["version"]))
                        log("يتوفر تحديث جديد: v" + found["version"] + " — يلزم التنزيل اليدوي (ملف الإصدار ليس بصيغة zip أو exe معروفة)")
                elif cls.state == "ready" and cls.ready_version == found["version"] and cls.ready_path and os.path.exists(cls.ready_path):
                    cls.msg = "التحديث v%s جاهز للتثبيت" % found["version"]
                elif cls.state != "downloading":
                    cls.state = "idle"  # جاهز القديم ما يتلخبطش مع النسخة الجديدة
                    # ما بيتحمّلش أوتوماتيك (أحمد 2027-01-01): يظهر إن فيه
                    # تحديث ويتحمّل بس لما يدوس «تحميل التحديث» زي باقي التطبيقات.
                    cls.msg = "يتوفر إصدار جديد v%s — اضغط «تحميل التحديث» لتنزيله" % found["version"]
                if found.get("kind") != "manual" and cls._told != found["version"]:
                    cls._told = found["version"]
                    State.toasts.put(("يتوفر تحديث جديد", "A2R PC v%s — افتح البرنامج واضغط «تحميل التحديث»" % found["version"]))
                    log("يتوفر تحديث جديد: v" + found["version"] + " — مستني ضغطة «تحميل التحديث»")
        return found

    @classmethod
    def start(cls):
        def loop():
            time.sleep(20)
            while True:
                cls.check()
                time.sleep(6 * 3600)
        threading.Thread(target=loop, daemon=True, name="a2r-update").start()

    @classmethod
    def download(cls):
        """بينزّل الـ exe الجديد (بيكمّل من مكانه) وبيتأكد من الحجم والهاش. على ثريد."""
        with cls.lock:
            if not cls.avail or cls.state == "downloading" or cls.avail.get("kind") == "manual":
                return
            if (cls.state == "ready" and cls.ready_version == cls.avail["version"]
                    and cls.ready_path and os.path.exists(cls.ready_path)):
                return  # نزلت خلاص وجاهزة — ما تنزلش تاني
            info = dict(cls.avail)
            cls.state, cls.err, cls.got, cls.speed = "downloading", "", 0, 0.0
        dst = update_download_path(info)
        part = dst + ".part"
        try:
            try:
                os.makedirs(os.path.dirname(dst), exist_ok=True)
            except OSError:
                raise IOError("تعذرت الكتابة في مجلد التنزيلات — تحقق من وجوده وإمكانية الوصول إليه")
            # نزل قبل كده ولسه في التنزيلات سليم (حجم + نوع + بصمة لو معروفة):
            # ما ننزّلوش تاني، هو جاهز للتركيب على طول
            if os.path.isfile(dst) and os.path.getsize(dst) == info["size"]:
                with open(dst, "rb") as f:
                    magic = f.read(4)
                want = b"PK\x03\x04" if info.get("kind") == "zip" else b"MZ"
                sha = str(info.get("sha256") or "").strip().lower()
                ok = magic.startswith(want)
                if ok and sha:
                    h = hashlib.sha256()
                    with open(dst, "rb") as f:
                        for b in iter(lambda: f.read(1024 * 1024), b""):
                            h.update(b)
                    ok = h.hexdigest().lower() == sha
                if ok:
                    with cls.lock:
                        cls.state, cls.ready_path, cls.ready_version, cls.got = "ready", dst, info["version"], info["size"]
                    log("التحديث v%s موجود بالفعل في مجلد التنزيلات وجاهز للتثبيت" % info["version"])
                    return
            have = os.path.getsize(part) if os.path.exists(part) else 0
            if have > info["size"]:
                os.remove(part)
                have = 0
            if have < info["size"]:
                req = urllib.request.Request(info["url"], headers={"User-Agent": "A2R-PC/" + VERSION})
                if have:
                    req.add_header("Range", "bytes=%d-" % have)
                with urllib.request.urlopen(req, timeout=30) as r:
                    if have and getattr(r, "status", 200) != 206:
                        have = 0  # السيرفر تجاهل الـ Range: نبدأ من الأول
                    with open(part, "ab" if have else "wb") as f:
                        got, lt, lg = have, time.time(), have
                        while True:
                            b = r.read(256 * 1024)
                            if not b:
                                break
                            f.write(b)
                            got += len(b)
                            now = time.time()
                            if now - lt >= 0.5:
                                with cls.lock:
                                    cls.got, cls.speed = got, (got - lg) / (now - lt)
                                lt, lg = now, got
            size = os.path.getsize(part)
            if size != info["size"]:
                raise IOError("حجم الملف غير مكتمل (%s من %s) — اضغط «تحميل التحديث» لاستكمال التنزيل" % (fmt_size(size), fmt_size(info["size"])))
            want_sha = str(info.get("sha256") or "").strip().lower()
            if not want_sha and info.get("sums_url"):
                try:
                    sreq = urllib.request.Request(info["sums_url"], headers={"User-Agent": "A2R-PC/" + VERSION})
                    with urllib.request.urlopen(sreq, timeout=20) as sr:
                        stxt = sr.read(65536).decode("utf-8", errors="ignore")
                    target = str(info.get("name") or ("a2r-pc." + (info.get("kind") or "zip"))).lower()
                    for ln in stxt.splitlines():
                        parts = ln.strip().split()
                        if len(parts) >= 2 and re.fullmatch(r"[0-9a-fA-F]{64}", parts[0]):
                            fname = parts[-1].lstrip("*").replace("\\", "/").split("/")[-1].lower()
                            if fname == target:
                                want_sha = parts[0].lower()
                                break
                except Exception as se:
                    log("تعذرت قراءة ملف SHA256SUMS.txt: %s" % se)
            if want_sha:
                h = hashlib.sha256()
                with open(part, "rb") as f:
                    for b in iter(lambda: f.read(1024 * 1024), b""):
                        h.update(b)
                if h.hexdigest().lower() != want_sha:
                    os.remove(part)
                    raise IOError("بصمة الملف غير مطابقة — حُذف الملف، حاول مرة أخرى")
            else:
                # الريليز لسه من غير بصمة منشورة: منوقفش التحديث (فحص الحجم والنوع تحت شغالين)
                log("تحذير: لا توجد بصمة SHA-256 في هذا الإصدار — اكتمل التحديث مع التحقق من الحجم والنوع فقط")
            with open(part, "rb") as f:
                magic = f.read(4)
            want = b"PK\x03\x04" if info.get("kind") == "zip" else b"MZ"
            if not magic.startswith(want):
                os.remove(part)
                raise IOError("الملف المنزّل ليس تحديثًا سليمًا — حُذف")
            os.replace(part, dst)
            with cls.lock:
                cls.state, cls.ready_path, cls.ready_version, cls.got = "ready", dst, info["version"], info["size"]
            log("نُزّل التحديث v%s في مجلد التنزيلات (%s) وهو جاهز للتثبيت" % (info["version"], dst))
            State.toasts.put(("التحديث جاهز", "نُزّل v%s في مجلد التنزيلات وهو جاهز — اضغط «ثبّت التحديث»" % info["version"]))
        except Exception as e:
            with cls.lock:
                cls.state, cls.err = "failed", str(e)[:160]
            log("فشل تنزيل التحديث: %s" % e)

    @classmethod
    def install(cls):
        """بيشغّل المساعد وبيرجع True — اللي بينادي يقفل البرنامج بعدها على طول."""
        with cls.lock:
            if cls.state != "ready" or not cls.ready_path or not cls.avail:
                return False
            info, new_exe = dict(cls.avail), cls.ready_path
        if not (IS_WIN and getattr(sys, "frozen", False)):
            return False
        exe = exe_path()
        install_dir = os.path.dirname(exe)
        if info.get("kind") == "zip":
            # تركيب المجلد بس لو البرنامج شغال من مجلده الثابت (العلامة جنب الـexe) —
            # غير كده ما نلمسش مجلد مش بتاعنا، والتحديث يتنزّل يدوي مرة واحدة
            if not os.path.isfile(os.path.join(install_dir, "a2r-pc.marker")):
                with cls.lock:
                    cls.err = "نزّل A2R-PC.zip مرة واحدة، وفك ضغطه، وشغّل البرنامج من داخل مجلده"
                return False
            staged = extract_update_zip(new_exe, os.path.join(UPDATE_DIR, "staged-" + info["version"]))
            if not staged:
                with cls.lock:
                    cls.err = "تعذر فك ضغط ملف التحديث بصورة سليمة — حاول تنزيله مرة أخرى"
                return False
            helper = update_helper_bat_dir(install_dir, staged, os.getpid(), UPDATE_OK)
        else:
            helper = update_helper_bat(exe, new_exe, os.getpid(), UPDATE_OK)
        os.makedirs(UPDATE_DIR, exist_ok=True)
        with open(UPDATE_PENDING, "w", encoding="utf-8") as f:
            json.dump({"version": info["version"], "exe": exe}, f)
        try:
            os.remove(UPDATE_OK)
        except OSError:
            pass
        bat = os.path.join(UPDATE_DIR, "apply-update.bat")
        with open(bat, "w", encoding="utf-8", newline="") as f:
            f.write(helper)
        # بيئة نضيفة للمساعد: متغيرات PyInstaller بتاعة النسخة الحالية لو
        # اتورّثت للنسخة الجديدة بتوقف الملف الواحد قبل ما يفتح (انظر المساعد)
        env = {k: v for k, v in os.environ.items()
               if not k.startswith("_PYI_") and k != "_MEIPASS2"}
        env["PYINSTALLER_RESET_ENVIRONMENT"] = "1"
        subprocess.Popen(["cmd.exe", "/c", bat], creationflags=0x08000000,
                         close_fds=True, env=env)
        return True


# ---------------------------------------------------------------- v2.0: الإعدادات + الأيقونة
SETTINGS_FILE = os.path.join(APP_DIR, "settings.json")


def load_settings():
    try:
        with open(SETTINGS_FILE, "r", encoding="utf-8") as f:
            d = json.load(f)
            return d if isinstance(d, dict) else {}
    except Exception:
        return {}


def save_settings(d):
    try:
        os.makedirs(APP_DIR, exist_ok=True)
        tmp = SETTINGS_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(d, f, ensure_ascii=False)
        os.replace(tmp, SETTINGS_FILE)
    except Exception:
        pass


def first_run_autostart(settings, getter=None, setter=None):
    """أول تشغيل لـ 2.0: التشغيل مع ويندوز بيتفعّل لوحده (مرة واحدة بس — لو قفلته بإيدك بعد كده بيفضل مقفول).
    ولو كان متفعّل والـ exe اتنقل/اتغير اسمه: نحدّث المسار."""
    getter = getter or startup_get
    setter = setter or startup_set
    changed = False
    if not settings.get("autostart_init"):
        settings["autostart_init"] = True
        changed = True
        try:
            setter(True)
        except Exception:
            pass
    elif getter():
        try:
            setter(True)  # نفس القيمة بالمسار الحالي
        except Exception:
            pass
    return changed


def resource_path(name):
    base = getattr(sys, "_MEIPASS", None) or os.path.dirname(os.path.abspath(__file__))
    return os.path.join(base, name)


def ext_badge(name):
    e = os.path.splitext(name)[1][1:].upper()
    return (e or "FILE")[:4]


def item_status(it, now=None):
    """النص اللي تحت اسم الملف في الشباك"""
    st = it.get("state")
    if st == "preparing":
        return "بيتجهز (بيتضغط)…", "muted"
    if it.get("got"):
        # وصل لموبايل فعلًا واتأكد (/outbox/done) — ربط قديم ما سحبش ما يخليهوش «اتقطع»
        return "وصل ✓ " + time.strftime("%H:%M", time.localtime(it.get("done_at") or time.time())), "ok"
    if st == "queued":
        if it.get("sent") and it["sent"] < it.get("size", 0):
            return "اتقطع — هيكمل لوحده %d%%" % int(100 * it["sent"] / max(1, it["size"])), "muted"
        if it.get("sent"):
            return "بيتحفظ على الموبايل…", "gold"
        return "مستني الموبايل", "muted"
    if st == "sending":
        if it["size"] and it.get("sent", 0) >= it["size"]:
            return "بيتحفظ على الموبايل…", "gold"
        return "بيتنزل %d%%" % int(100 * it.get("sent", 0) / max(1, it["size"])), "gold"
    if st == "done":
        return "وصل ✓ " + time.strftime("%H:%M", time.localtime(it.get("done_at") or time.time())), "ok"
    if st == "cancelled":
        return "اتلغى", "muted"
    return "فشل: " + (it.get("err") or "؟"), "bad"


def online_phones(tokens, seen, now, window=75):
    """الموبايلات اللي كلّمت الكمبيوتر في آخر دقيقة وربع (A2R Home بيسأل كل 25 ثانية وهو مفتوح)"""
    return [tokens[t] for t, ts in seen.items() if t in tokens and now - ts <= window]


GOLD = "#E8B23E"
QSS = """
* { font-family: 'Segoe UI', 'Noto Sans Arabic', 'Noto Sans'; color: #F2F2F2; }
QWidget#root { background: qlineargradient(x1:0, y1:0, x2:1, y2:1, stop:0 #1A1D26, stop:0.65 #161922, stop:1 #2A2418); }
QLabel#title { font-size: 18px; font-weight: 800; }
QLabel#sub { color: #A8AEBB; font-size: 11px; }
QLabel#muted { color: #A8AEBB; }
QLabel#h2 { color: #C9CED8; font-size: 13px; font-weight: 700; }
QLabel#code { color: #E8B23E; font-size: 32px; font-weight: 800; letter-spacing: 5px; font-family: 'Consolas', 'DejaVu Sans Mono'; }
QFrame#pill { background: #1E222C; border: 1px solid #333846; border-radius: 15px; }
QFrame#tabs { background: #1E222C; border: 1px solid #2C313C; border-radius: 12px; }
QPushButton#tab { background: transparent; border: 1px solid transparent; border-radius: 9px; padding: 6px; font-size: 13px; color: #B9BFCB; }
QPushButton#tab:checked { background: rgba(232,178,62,0.16); border: 1px solid rgba(232,178,62,0.75); color: #F0C35A; font-weight: 800; }
QPushButton#tab:hover:!checked { background: rgba(255,255,255,0.04); }
QPushButton#gold { background: qlineargradient(x1:0, y1:0, x2:0, y2:1, stop:0 #F4C556, stop:1 #E0A632); color: #1A1405; border: none;
  border-radius: 11px; padding: 8px 18px; font-size: 14px; font-weight: 800; }
QPushButton#gold:hover { background: #F6CD67; }
QPushButton#ghost { background: #1E222C; border: 1px solid #3A4050; border-radius: 10px; padding: 7px 14px; font-size: 13px; min-height: 18px; }
QPushButton#ghost:hover { border-color: #E8B23E; }
QPushButton#link { background: transparent; border: none; color: #F0C35A; font-weight: 700; font-size: 12px; }
QPushButton#danger { background: transparent; border: 1px solid #7A3B34; color: #FF8A7A; border-radius: 10px; padding: 7px 14px; font-size: 13px; min-height: 18px; }
QPushButton#x { background: transparent; border: none; color: #8A90A0; font-size: 14px; padding: 2px 6px; }
QPushButton#x:hover { color: #FF8A7A; }
QComboBox { background: #1A1D26; border: 1px solid #3A4050; border-radius: 10px; padding: 7px 10px; font-size: 13px; min-width: 150px; }
QComboBox::drop-down { border: none; width: 22px; }
QComboBox QAbstractItemView { background: #1E222C; border: 1px solid #3A4050; selection-background-color: rgba(232,178,62,0.25); }
QFrame#tile { background: #1E222C; border: 1px solid #2E3340; border-radius: 12px; }
QFrame#card { background: #1E222C; border: 1px solid #2E3340; border-radius: 12px; }
QLabel#badge { background: #3A3222; color: #F0C35A; border-radius: 8px; font-weight: 800; font-size: 11px; padding: 0 4px; }
QProgressBar { background: #2C313C; border: none; border-radius: 3px; max-height: 6px; min-height: 6px; }
QProgressBar::chunk { background: #E8B23E; border-radius: 3px; }
QPushButton#gold:disabled { background: #3A3528; color: #8A8170; }
QPushButton#ghost:disabled { background: #1A1D26; border-color: #2B303C; color: #6B7180; }
QPushButton#link:hover { color: #FFE08A; }
QPushButton#danger:hover { background: rgba(255,138,122,0.12); border-color: #FF8A7A; }
QPushButton#danger:disabled { border-color: #4A3330; color: #7A605C; }
QLineEdit { background: #151821; border: 1px solid #3A4050; border-radius: 10px; padding: 7px 10px; font-size: 12px; color: #F2F2F2; selection-background-color: rgba(232,178,62,0.35); }
QLineEdit:focus { border-color: #E8B23E; }
QListWidget { background: #161A24; border: 1px solid #2E3340; border-radius: 11px; padding: 4px; outline: none; font-size: 12px; }
QListWidget::item { padding: 6px 9px; border-radius: 8px; margin: 2px 0; color: #EAECEF; }
QListWidget::item:hover { background: rgba(255,255,255,0.05); }
QListWidget::item:selected { background: rgba(232,178,62,0.20); color: #F6D273; border: 1px solid rgba(232,178,62,0.45); }
QSplitter::handle { background: #2C313C; border-radius: 2px; margin: 2px 0; }
QSplitter::handle:vertical { height: 5px; }
QSplitter::handle:hover { background: rgba(232,178,62,0.55); }
QMenu { background: #1E222C; border: 1px solid #3A4050; border-radius: 9px; padding: 4px; }
QMenu::item { padding: 6px 14px; border-radius: 7px; }
QMenu::item:selected { background: rgba(232,178,62,0.22); color: #F6D273; }
QMenu::separator { height: 1px; background: #2E3340; margin: 4px 10px; }
QMessageBox { background: #1A1D26; }
QMessageBox QLabel { font-size: 12px; }
QCheckBox { font-size: 13px; spacing: 8px; }
QCheckBox::indicator { width: 32px; height: 19px; border-radius: 9px; background: #3A4050; border: 1px solid #4A5163; }
QCheckBox::indicator:hover { border-color: #E8B23E; }
QCheckBox::indicator:checked { background: #E8B23E; border-color: #F4C556; }
QScrollArea { background: transparent; border: none; }
QScrollArea > QWidget > QWidget { background: transparent; }
QScrollBar:vertical { background: transparent; width: 9px; margin: 4px 2px; }
QScrollBar::handle:vertical { background: #3A4050; border-radius: 4px; min-height: 28px; }
QScrollBar::handle:vertical:hover { background: #5A6275; }
QScrollBar::add-line:vertical, QScrollBar::sub-line:vertical { height: 0; }
QScrollBar:horizontal { background: transparent; height: 9px; margin: 2px 4px; }
QScrollBar::handle:horizontal { background: #3A4050; border-radius: 4px; min-width: 28px; }
QScrollBar::handle:horizontal:hover { background: #5A6275; }
QScrollBar::add-line:horizontal, QScrollBar::sub-line:horizontal { width: 0; }
QFrame#logbox { background: #141720; border: 1px solid #2A2F3B; border-radius: 12px; }
QPlainTextEdit#logview { background: #0F1219; border: 1px solid #2A2F3B; border-radius: 10px; color: #C9CED8; font-family: 'Consolas', 'DejaVu Sans Mono'; font-size: 11px; padding: 6px; }
QToolTip { background: #1E222C; color: #F2F2F2; border: 1px solid #3A4050; padding: 4px 8px; }
"""


def make_icon_pixmap(QtGui, QtCore, size=256):
    """لو app.ico مش موجود: نفس الأيقونة رقم 3 مرسومة (شاشة A2R + موبايل + سهم)"""
    pm = QtGui.QPixmap(size, size)
    pm.fill(QtCore.Qt.transparent)
    p = QtGui.QPainter(pm)
    p.setRenderHint(QtGui.QPainter.Antialiasing)
    s = size / 256.0
    g = QtGui.QLinearGradient(0, 0, 0, size)
    g.setColorAt(0, QtGui.QColor("#262B38"))
    g.setColorAt(1, QtGui.QColor("#12141B"))
    p.setBrush(g)
    p.setPen(QtCore.Qt.NoPen)
    p.drawRoundedRect(QtCore.QRectF(4 * s, 4 * s, 248 * s, 248 * s), 56 * s, 56 * s)
    gold = QtGui.QColor(GOLD)
    p.setBrush(gold)
    p.drawRoundedRect(QtCore.QRectF(30 * s, 62 * s, 132 * s, 92 * s), 12 * s, 12 * s)
    p.setBrush(QtGui.QColor("#161922"))
    p.drawRoundedRect(QtCore.QRectF(42 * s, 74 * s, 108 * s, 68 * s), 6 * s, 6 * s)
    p.setBrush(gold)
    p.drawRect(QtCore.QRectF(84 * s, 154 * s, 24 * s, 18 * s))
    p.drawRoundedRect(QtCore.QRectF(62 * s, 170 * s, 68 * s, 10 * s), 5 * s, 5 * s)
    p.drawRoundedRect(QtCore.QRectF(176 * s, 108 * s, 52 * s, 92 * s), 12 * s, 12 * s)
    p.setBrush(QtGui.QColor("#161922"))
    p.drawRoundedRect(QtCore.QRectF(184 * s, 118 * s, 36 * s, 64 * s), 4 * s, 4 * s)
    pen = QtGui.QPen(gold, 9 * s, QtCore.Qt.SolidLine, QtCore.Qt.RoundCap)
    p.setPen(pen)
    p.setBrush(QtCore.Qt.NoBrush)
    path = QtGui.QPainterPath(QtCore.QPointF(168 * s, 60 * s))
    path.quadTo(QtCore.QPointF(206 * s, 58 * s), QtCore.QPointF(204 * s, 96 * s))
    p.drawPath(path)
    p.drawLine(QtCore.QPointF(204 * s, 98 * s), QtCore.QPointF(192 * s, 86 * s))
    p.drawLine(QtCore.QPointF(204 * s, 98 * s), QtCore.QPointF(216 * s, 86 * s))
    f = QtGui.QFont("Segoe UI", max(6, int(30 * s)))
    f.setBold(True)
    f.setPixelSize(max(8, int(36 * s)))
    p.setFont(f)
    p.setPen(gold)
    p.drawText(QtCore.QRectF(42 * s, 74 * s, 108 * s, 68 * s), QtCore.Qt.AlignCenter, "A2R")
    p.end()
    return pm


def app_icon(QtGui, QtCore):
    for n in ("app.ico", "icon.png"):
        p = resource_path(n)
        if os.path.exists(p):
            ic = QtGui.QIcon(p)
            if not ic.isNull():
                return ic
    return QtGui.QIcon(make_icon_pixmap(QtGui, QtCore))


def make_qr_pixmap(QtGui, QtCore, text, module_px=5, margin=3):
    m = qr_matrix(text)
    if not m:
        return None
    n = len(m)
    sz = (n + 2 * margin) * module_px
    pm = QtGui.QPixmap(sz, sz)
    pm.fill(QtGui.QColor("#FFFFFF"))
    p = QtGui.QPainter(pm)
    p.setPen(QtCore.Qt.NoPen)
    p.setBrush(QtGui.QColor("#111319"))
    for r in range(n):
        for c in range(n):
            if m[r][c]:
                p.drawRect((c + margin) * module_px, (r + margin) * module_px, module_px, module_px)
    p.end()
    return pm


def build_ui(QtWidgets, QtGui, QtCore, start_hidden=False):
    """الشباك الجديد (شكل 2): حالة الاتصال فوق + 4 تابات + دايرة السحب + آخر الملفات كمربعات"""
    Qt = QtCore.Qt
    icon = app_icon(QtGui, QtCore)
    settings = load_settings()
    if settings.get("recv_dir"):
        set_recv_dir(settings["recv_dir"])

    class DropCircle(QtWidgets.QWidget):
        dropped = QtCore.Signal(list)
        clicked = QtCore.Signal()

        def __init__(self):
            super().__init__()
            self.setAcceptDrops(True)
            self.hot = False
            self.setMinimumSize(150, 150)
            self.setMaximumSize(230, 230)
            self.setSizePolicy(QtWidgets.QSizePolicy.Expanding, QtWidgets.QSizePolicy.Expanding)
            self.setCursor(Qt.PointingHandCursor)
            self.setToolTip("اسحب ملف أو فولدر هنا — أو دوس علشان تختار")

        def dragEnterEvent(self, e):
            if e.mimeData().hasUrls():
                e.acceptProposedAction()
                self.hot = True
                self.update()

        def dragMoveEvent(self, e):
            if e.mimeData().hasUrls():
                e.acceptProposedAction()

        def dragLeaveEvent(self, e):
            self.hot = False
            self.update()

        def dropEvent(self, e):
            self.hot = False
            self.update()
            paths = [u.toLocalFile() for u in e.mimeData().urls() if u.isLocalFile()]
            if paths:
                e.acceptProposedAction()
                self.dropped.emit(paths)

        def mouseReleaseEvent(self, e):
            if e.button() == Qt.LeftButton:
                self.clicked.emit()

        def paintEvent(self, e):
            p = QtGui.QPainter(self)
            p.setRenderHint(QtGui.QPainter.Antialiasing)
            d = min(self.width(), self.height()) - 8
            cx, cy = self.width() / 2.0, self.height() / 2.0
            gold = QtGui.QColor(GOLD)
            glow = QtGui.QRadialGradient(cx, cy, d / 2)
            glow.setColorAt(0.55, QtGui.QColor(0, 0, 0, 0))
            glow.setColorAt(1.0, QtGui.QColor(232, 178, 62, 60 if self.hot else 18))
            p.setPen(Qt.NoPen)
            p.setBrush(glow)
            p.drawEllipse(QtCore.QPointF(cx, cy), d / 2, d / 2)
            pen = QtGui.QPen(gold, 3 if self.hot else 2.4)
            if not self.hot:
                pen.setDashPattern([4, 3])
            p.setPen(pen)
            p.setBrush(Qt.NoBrush)
            p.drawEllipse(QtCore.QPointF(cx, cy), d / 2 - 2, d / 2 - 2)
            r2 = d * 0.355
            p.setPen(QtGui.QPen(QtGui.QColor("#343A48"), 1.2))
            p.setBrush(QtGui.QColor("#232834" if self.hot else "#1C2029"))
            p.drawEllipse(QtCore.QPointF(cx, cy), r2, r2)
            # أيقونة موبايل + سهم لتحت
            w, h = 19, 32
            ph = QtCore.QRectF(cx - w / 2, cy - r2 * 0.70, w, h)
            p.setPen(QtGui.QPen(gold, 3.2))
            p.setBrush(Qt.NoBrush)
            p.drawRoundedRect(ph, 5, 5)
            p.drawLine(QtCore.QPointF(cx, ph.top() + 8), QtCore.QPointF(cx, ph.bottom() - 12))
            p.drawLine(QtCore.QPointF(cx, ph.bottom() - 11), QtCore.QPointF(cx - 6, ph.bottom() - 17))
            p.drawLine(QtCore.QPointF(cx, ph.bottom() - 11), QtCore.QPointF(cx + 6, ph.bottom() - 17))
            f = QtGui.QFont(self.font())
            f.setPixelSize(max(11, min(15, int(r2 * 0.19))))
            f.setBold(True)
            p.setFont(f)
            p.setPen(QtGui.QColor("#F4F4F4"))
            txt = "سيبه هنا ✓" if self.hot else "اسحب أي ملف هنا\nيتبعت للموبايل"
            p.drawText(QtCore.QRectF(cx - r2, ph.bottom() + 8, 2 * r2, cy + r2 - ph.bottom()), Qt.AlignHCenter | Qt.AlignTop, txt)
            p.end()

    class Tile(QtWidgets.QFrame):
        def __init__(self, win):
            super().__init__()
            self.win = win
            self.iid = None
            self.setObjectName("tile")
            self.setMinimumHeight(58)
            lay = QtWidgets.QHBoxLayout(self)
            lay.setContentsMargins(9, 7, 8, 7)
            lay.setSpacing(8)
            self.badge = QtWidgets.QLabel()
            self.badge.setObjectName("badge")
            self.badge.setFixedSize(38, 38)
            self.badge.setAlignment(Qt.AlignCenter)
            lay.addWidget(self.badge)
            col = QtWidgets.QVBoxLayout()
            col.setSpacing(4)
            self.name = QtWidgets.QLabel()
            self.name.setSizePolicy(QtWidgets.QSizePolicy.Ignored, QtWidgets.QSizePolicy.Preferred)
            self.name.setStyleSheet("font-weight:700; font-size:12px;")
            self.bar = QtWidgets.QProgressBar()
            self.bar.setTextVisible(False)
            self.bar.setRange(0, 1000)
            self.st = QtWidgets.QLabel()
            self.st.setSizePolicy(QtWidgets.QSizePolicy.Ignored, QtWidgets.QSizePolicy.Preferred)
            self.st.setStyleSheet("font-size:12px;")
            col.addWidget(self.name)
            col.addWidget(self.bar)
            col.addWidget(self.st)
            lay.addLayout(col, 1)
            self.x = QtWidgets.QPushButton("✕")
            self.x.setObjectName("x")
            self.x.setCursor(Qt.PointingHandCursor)
            self.x.clicked.connect(self._x)
            lay.addWidget(self.x, 0, Qt.AlignTop)

        def _elide(self):
            fm = QtGui.QFontMetrics(self.name.font())
            w = max(60, self.name.width() - 4)
            self.name.setText(fm.elidedText(getattr(self, "full", ""), Qt.ElideMiddle, w))

        def resizeEvent(self, e):
            super().resizeEvent(e)
            self._elide()

        def _x(self):
            it = State.outbox.get(self.iid) if self.iid else None
            if not it:
                return
            if it.get("got") or it["state"] == "done":
                State.outbox.remove(self.iid)  # وصل خلاص: يمسح الكارت بس، مش «اتلغى»
                return
            if it["state"] in ("failed", "cancelled"):
                if State.outbox.retry(self.iid):
                    return
            State.outbox.cancel(self.iid)

        def show_item(self, it):
            self.iid = it["id"]
            self.badge.setText(ext_badge(it["name"]))
            nm = it["name"]
            self.full = nm
            self._elide()
            self.name.setToolTip("%s\n%s" % (nm, fmt_size(it["size"])))
            txt, kind = item_status(it)
            col = {"ok": "#5BD38E", "bad": "#FF8A7A", "gold": "#F0C35A"}.get(kind, "#A8AEBB")
            self.st.setText(txt)
            self.st.setStyleSheet("font-size:12px; color:%s;" % col)
            self.st.setToolTip(txt)
            show_bar = it["state"] in ("sending", "queued") and it.get("sent", 0) > 0 and not it.get("got")
            self.bar.setVisible(show_bar)
            if show_bar:
                self.bar.setValue(int(1000 * it["sent"] / max(1, it["size"])))
            if it.get("got") or it["state"] == "done":
                self.x.setText("✕")
                self.x.setToolTip("امسح الكارت")
            elif it["state"] in ("failed", "cancelled") and it.get("path"):
                self.x.setText("↻")
                self.x.setToolTip("ابعته تاني")
            elif it["state"] in ("queued", "sending", "preparing"):
                self.x.setText("✕")
                self.x.setToolTip("الغي")
            else:
                self.x.setText("")
                self.x.setToolTip("")
            self.x.setEnabled(bool(self.x.text()))

    # ================= نقل Link: نقل الملفات مع A2R Link
    def _fmt_eta(sec):
        if sec is None or sec < 0:
            return "--:--"
        sec = min(int(sec), 359999)
        return ("%d:%02d:%02d" % (sec // 3600, sec // 60 % 60, sec % 60)) if sec >= 3600 else ("%02d:%02d" % (sec // 60, sec % 60))

    class AskDlg(QtWidgets.QDialog):
        """طلب نقل ملفات — قبول/رفض + «اقبل دايمًا» + العد التنازلي"""

        def __init__(self, o):
            super().__init__(None, Qt.WindowStaysOnTopHint | Qt.Dialog)
            self.o = o
            self.setWindowTitle("A2R PC — طلب نقل ملفات")
            self.setWindowIcon(icon)
            self.setLayoutDirection(Qt.RightToLeft)
            self.setObjectName("root")
            self.setMinimumWidth(380)
            v = QtWidgets.QVBoxLayout(self)
            v.setContentsMargins(16, 14, 16, 14)
            v.setSpacing(8)
            h = QtWidgets.QLabel("طلب نقل ملفات")
            h.setObjectName("muted")
            h.setAlignment(Qt.AlignCenter)
            v.addWidget(h)
            n = QtWidgets.QLabel(o.frm)
            n.setObjectName("title")
            n.setAlignment(Qt.AlignCenter)
            v.addWidget(n)
            ip = QtWidgets.QLabel(o.ip + " • عايز يبعتلك")
            ip.setObjectName("muted")
            ip.setAlignment(Qt.AlignCenter)
            v.addWidget(ip)
            sz = QtWidgets.QLabel("%d %s • %s" % (len(o.files), "ملف" if len(o.files) == 1 else "ملفات", fmt_size(o.total)))
            sz.setStyleSheet("color:%s; font-size:18px; font-weight:700;" % GOLD)
            sz.setAlignment(Qt.AlignCenter)
            v.addWidget(sz)
            free = free_space(RECV_DIR)
            if free is not None:
                fl = QtWidgets.QLabel("الفاضي على القرص: %s" % fmt_size(free)
                                      + (" — مش هيكفي!" if o.total > free else ""))
                fl.setObjectName("muted")
                fl.setAlignment(Qt.AlignCenter)
                if o.total > free:
                    fl.setStyleSheet("color:#FF8A7A;")
                v.addWidget(fl)
            card = QtWidgets.QFrame()
            card.setObjectName("card")
            cl = QtWidgets.QVBoxLayout(card)
            cl.setContentsMargins(11, 8, 11, 8)
            for f in o.files[:4]:
                r = QtWidgets.QHBoxLayout()
                b = QtWidgets.QLabel(ext_badge(f.n))
                b.setStyleSheet("background:#20242D; color:%s; border-radius:6px; padding:2px 6px; font-size:11px; font-weight:700;" % GOLD)
                r.addWidget(b)
                full_fn = (f.r + "/" if f.r else "") + f.n
                t = QtWidgets.QLabel(full_fn)
                t.setSizePolicy(QtWidgets.QSizePolicy.Ignored, QtWidgets.QSizePolicy.Preferred)
                t.setToolTip(full_fn)
                r.addWidget(t, 1)
                s2 = QtWidgets.QLabel(fmt_size(f.s))
                s2.setObjectName("muted")
                r.addWidget(s2)
                cl.addLayout(r)
            if len(o.files) > 4:
                m = QtWidgets.QLabel("+ %d كمان" % (len(o.files) - 4))
                m.setObjectName("muted")
                m.setAlignment(Qt.AlignCenter)
                cl.addWidget(m)
            dirs = sorted({f.r.split("/")[0] for f in o.files if f.r})
            if dirs:
                d = QtWidgets.QLabel("هيتحفظ في Downloads\\A2R\\" + "، ".join(dirs[:2]))
                d.setObjectName("muted")
                cl.addWidget(d)
            v.addWidget(card)
            self.trust = QtWidgets.QCheckBox("اقبل دايمًا من الجهاز ده (من غير ما يسأل)")
            self.trust.setVisible(bool(o.fid))
            v.addWidget(self.trust)
            row = QtWidgets.QHBoxLayout()
            rej = QtWidgets.QPushButton("رفض")
            rej.setObjectName("danger")
            rej.setCursor(Qt.PointingHandCursor)
            rej.clicked.connect(lambda: self._decide(False))
            acc = QtWidgets.QPushButton("قبول")
            acc.setObjectName("gold")
            acc.setCursor(Qt.PointingHandCursor)
            acc.setDefault(True)
            acc.clicked.connect(lambda: self._decide(True))
            row.addWidget(rej, 1)
            row.addWidget(acc, 1)
            v.addLayout(row)
            self.cd = QtWidgets.QLabel("")
            self.cd.setObjectName("muted")
            self.cd.setAlignment(Qt.AlignCenter)
            v.addWidget(self.cd)
            self.t = QtCore.QTimer(self)
            self.t.timeout.connect(self._tick)
            self.t.start(500)
            self._tick()

        def _decide(self, yes):
            X2.recv.decide(self.o.id, yes, yes and self.trust.isChecked())
            if yes:
                log("قبلت من «%s» — %d ملف" % (self.o.frm, len(self.o.files)))
            self.t.stop()
            self.accept()

        def _tick(self):
            if self.o.state != "asking":
                self.t.stop()
                self.accept()
                return
            q = X2.recv.queued_count()
            self.cd.setText("بيترفض لوحده بعد %s لو مردتش" % _fmt_eta(self.o.deadline() - time.time())
                            + ("\nوفيه %d طلب تاني مستني بعده" % q if q else ""))

        def closeEvent(self, e):
            # قفل الشباك = رفض (زي ما الموبايل بيعمل)
            if self.o.state == "asking":
                X2.recv.decide(self.o.id, False)
            self.t.stop()
            e.accept()

    class PadAskDlg(QtWidgets.QDialog):
        """طلب ربط دراع A2R PAD — موافقة مرة واحدة وبعدها بيتربط لوحده."""

        def __init__(self, p):
            super().__init__(None, Qt.WindowStaysOnTopHint | Qt.Dialog)
            self.p = p
            self.setWindowTitle("A2R PC — طلب ربط دراع")
            self.setWindowIcon(icon)
            self.setLayoutDirection(Qt.RightToLeft)
            self.setObjectName("root")
            self.setMinimumWidth(360)
            self.setMaximumWidth(460)
            v = QtWidgets.QVBoxLayout(self)
            v.setContentsMargins(16, 14, 16, 14)
            v.setSpacing(8)
            t = QtWidgets.QLabel("«%s» عايز يتربط كدراع لعب (A2R PAD)" % p["name"])
            t.setStyleSheet("font-size:13px; font-weight:700;")
            t.setWordWrap(True)
            t.setAlignment(Qt.AlignCenter)
            v.addWidget(t)
            extra = PadPair.asking_count() - 1
            s = QtWidgets.QLabel("وافق مرة واحدة بس، وبعدها هيتربط لوحده كل مرة من غير كود.\nالعنوان: %s" % p["ip"]
                                 + ("\nوفيه %d طلب ربط تاني مستني موافقتك بعده" % extra if extra > 0 else ""))
            s.setObjectName("muted")
            s.setWordWrap(True)
            s.setAlignment(Qt.AlignCenter)
            v.addWidget(s)
            row = QtWidgets.QHBoxLayout()
            rej = QtWidgets.QPushButton("رفض")
            rej.setObjectName("danger")
            rej.setCursor(Qt.PointingHandCursor)
            rej.clicked.connect(lambda: self._decide(False))
            acc = QtWidgets.QPushButton("قبول")
            acc.setObjectName("gold")
            acc.setCursor(Qt.PointingHandCursor)
            acc.setDefault(True)
            acc.clicked.connect(lambda: self._decide(True))
            row.addWidget(rej, 1)
            row.addWidget(acc, 1)
            v.addLayout(row)
            self.cd = QtWidgets.QLabel("")
            self.cd.setObjectName("muted")
            self.cd.setAlignment(Qt.AlignCenter)
            v.addWidget(self.cd)
            self.t = QtCore.QTimer(self)
            self.t.timeout.connect(self._tick)
            self.t.start(500)
            self._tick()

        def _decide(self, yes):
            PadPair.decide(self.p["id"], yes)
            self.t.stop()
            self.accept()

        def _tick(self):
            cur = PadPair.pending.get(self.p["id"], {})
            if cur.get("state") != "asking":
                self.t.stop()
                self.accept()
                return
            self.cd.setText("الطلب هيفضل ظاهر هنا لحد ما تدوس قبول أو رفض")

        def closeEvent(self, e):
            cur = PadPair.pending.get(self.p["id"], {})
            if cur.get("state") == "asking":
                e.ignore()  # قفل الشباك ما يرفضش — لازم قبول أو رفض صريح
                self.raise_()
                self.activateWindow()
                return
            self.t.stop()
            e.accept()

    class PeerDlg(QtWidgets.QDialog):
        """ابعت لمين؟ — الموبايلات اللي عليها A2R Link على نفس الشبكة (بيدوّر كل 3 ثواني) + اكتب الرقم"""

        def __init__(self, parent, count, size):
            super().__init__(parent)
            self.setWindowTitle("ابعت لمين؟")
            self.setWindowIcon(icon)
            self.setLayoutDirection(Qt.RightToLeft)
            self.setObjectName("root")
            self.setMinimumSize(380, 340)
            self.peer = None
            self.found = {}
            self._res = None
            self._busy = False
            v = QtWidgets.QVBoxLayout(self)
            v.setContentsMargins(14, 11, 14, 11)
            h = QtWidgets.QLabel("ابعت لمين؟  •  %d %s • %s" % (count, "ملف" if count == 1 else "ملفات", fmt_size(size)))
            h.setObjectName("h2")
            v.addWidget(h)
            self.msg = QtWidgets.QLabel("بيدوّر على الواي فاي…")
            self.msg.setObjectName("muted")
            v.addWidget(self.msg)
            self.lst = QtWidgets.QListWidget()
            self.lst.itemDoubleClicked.connect(lambda it: self._go())
            v.addWidget(self.lst, 1)
            r = QtWidgets.QHBoxLayout()
            self.ip = QtWidgets.QLineEdit()
            self.ip.setPlaceholderText("الجهاز مش ظاهر؟ اكتب رقمه على الشبكة (مثلاً 192.168.1.20)")
            self.ip.setLayoutDirection(Qt.LeftToRight)
            self.ip.returnPressed.connect(self._by_ip)
            r.addWidget(self.ip, 1)
            fb = QtWidgets.QPushButton("دوّر")
            fb.setObjectName("ghost")
            fb.setCursor(Qt.PointingHandCursor)
            fb.clicked.connect(self._by_ip)
            r.addWidget(fb)
            v.addLayout(r)
            br = QtWidgets.QHBoxLayout()
            c = QtWidgets.QPushButton("إلغاء")
            c.setObjectName("ghost")
            c.setCursor(Qt.PointingHandCursor)
            c.clicked.connect(self.reject)
            ok = QtWidgets.QPushButton("ابعت")
            ok.setObjectName("gold")
            ok.setCursor(Qt.PointingHandCursor)
            ok.setDefault(True)
            ok.clicked.connect(self._go)
            br.addWidget(c)
            br.addWidget(ok, 1)
            v.addLayout(br)
            n = QtWidgets.QLabel("الموبايل لازم يكون عليه آخر نسخة من A2R Link (النسخ القديمة بتسأل على كل ملف لوحده) وعلى نفس الواي فاي.")
            n.setObjectName("muted")
            n.setWordWrap(True)
            v.addWidget(n)
            self.t = QtCore.QTimer(self)
            self.t.timeout.connect(self._poll)
            self.t.start(400)
            self._scan()

        def _scan(self):
            if self._busy:
                return
            self._busy = True

            def work():
                try:
                    self._res = x2_scan(1.2)
                except Exception:
                    self._res = []
                self._busy = False
            threading.Thread(target=work, daemon=True).start()
            QtCore.QTimer.singleShot(3000, lambda: self.isVisible() and self._scan())

        def _poll(self):
            r, self._res = self._res, None
            if r is None:
                return
            now = time.time()
            for p in r:
                if p.get("kind") in ("link", "pc"):  # Home للتصفح بس، مش للإرسال هنا
                    self.found[p["id"]] = (p, now)
            self._fill()

        def _fill(self):
            now = time.time()
            live = [p for p, t in self.found.values() if now - t < 10]
            cur = self.lst.currentItem().data(Qt.UserRole)["id"] if self.lst.currentItem() else None
            self.lst.clear()
            for p in live:
                it = QtWidgets.QListWidgetItem(("💻 " if p["kind"] == "pc" else "📱 ") + p["name"] + "   (" + p["host"] + ")"
                                               + ("" if p["xv"] >= 2 else "  — نسخة قديمة"))
                it.setData(Qt.UserRole, p)
                self.lst.addItem(it)
                if p["id"] == cur:
                    self.lst.setCurrentItem(it)
            if live and not self.lst.currentItem():
                self.lst.setCurrentRow(0)
            self.msg.setText("دوس على الجهاز وبعدين «ابعت»" if live else "بيدوّر على الواي فاي…")

        def _by_ip(self):
            ip = self.ip.text().strip()
            p = x2_hello_ip(ip)
            if p and p.get("kind") not in ("link", "pc"):
                p = None
            if not p:
                QtWidgets.QMessageBox.information(self, "A2R PC", "مفيش A2R Link بيرد على %s — اتأكد من الرقم وإن التطبيق فاتح." % ip)
                return
            self.found[p["id"]] = (p, time.time() + 3600)
            self._fill()

        def done(self, result):
            self.t.stop()
            super().done(result)

        def _go(self):
            it = self.lst.currentItem()
            if not it:
                return
            self.peer = it.data(Qt.UserRole)
            self.accept()


    class Win(QtWidgets.QWidget):
        def __init__(self):
            super().__init__()
            self.setObjectName("root")
            self.setWindowTitle("A2R PC")
            self.setWindowIcon(icon)
            self.setLayoutDirection(Qt.RightToLeft)
            self.resize(680, 560)
            self.setMinimumSize(560, 480)
            try:  # الشاشات الصغيرة: النافذة ما تطلعش بره مساحة الشاشة المتاحة
                scr = QtWidgets.QApplication.primaryScreen()
                if scr is not None:
                    ag = scr.availableGeometry()
                    self.setMinimumSize(min(560, max(420, ag.width() - 24)),
                                        min(480, max(380, ag.height() - 24)))
                    self.resize(min(680, max(420, ag.width() - 24)),
                                min(560, max(380, ag.height() - 24)))
            except Exception:
                pass
            self.setAcceptDrops(True)
            self.told = False
            self.quitting = False
            self._last_changed = -1
            self._last_tokens = None
            root = QtWidgets.QVBoxLayout(self)
            root.setContentsMargins(14, 12, 14, 12)
            root.setSpacing(8)

            # ---- فوق: الاسم واللوجو + حالة الاتصال
            top = QtWidgets.QHBoxLayout()
            logo = QtWidgets.QLabel()
            logo.setPixmap(icon.pixmap(40, 40))
            top.addWidget(logo)
            tcol = QtWidgets.QVBoxLayout()
            tcol.setSpacing(0)
            t = QtWidgets.QLabel("A2R PC")
            t.setObjectName("title")
            s = QtWidgets.QLabel("جزء من A2R Home • v" + VERSION)
            s.setObjectName("sub")
            tcol.addWidget(t)
            tcol.addWidget(s)
            top.addLayout(tcol)
            top.addStretch(1)
            self.pill = QtWidgets.QFrame()
            self.pill.setObjectName("pill")
            pl = QtWidgets.QHBoxLayout(self.pill)
            pl.setContentsMargins(12, 4, 12, 4)
            self.pill.setSizePolicy(QtWidgets.QSizePolicy.Maximum, QtWidgets.QSizePolicy.Maximum)
            self.dot = QtWidgets.QLabel("●")
            self.pill_t = QtWidgets.QLabel("")
            self.pill_t.setStyleSheet("font-size:12px;")
            pl.addWidget(self.dot)
            pl.addWidget(self.pill_t)
            top.addWidget(self.pill)
            root.addLayout(top)

            # ---- شريط التحديث (بيظهر بس لو في نسخة أحدث على GitHub)
            self.upd_box = QtWidgets.QFrame()
            self.upd_box.setObjectName("card")
            ul = QtWidgets.QHBoxLayout(self.upd_box)
            ul.setContentsMargins(11, 6, 11, 6)
            self.upd_l = QtWidgets.QLabel("")
            self.upd_l.setWordWrap(True)
            ul.addWidget(self.upd_l, 1)
            self.upd_bar = QtWidgets.QProgressBar()
            self.upd_bar.setTextVisible(False)
            self.upd_bar.setRange(0, 1000)
            self.upd_bar.setFixedWidth(110)
            self.upd_bar.setVisible(False)
            ul.addWidget(self.upd_bar)
            self.upd_b = QtWidgets.QPushButton("تحميل التحديث")
            self.upd_b.setObjectName("gold")
            self.upd_b.setCursor(Qt.PointingHandCursor)
            self.upd_b.clicked.connect(self.upd_action)
            ul.addWidget(self.upd_b)
            self.upd_box.setVisible(False)
            root.addWidget(self.upd_box)

            # ---- التابات
            tabs = QtWidgets.QFrame()
            tabs.setObjectName("tabs")
            tl = QtWidgets.QHBoxLayout(tabs)
            tl.setContentsMargins(5, 5, 5, 5)
            tl.setSpacing(4)
            self.stack = QtWidgets.QStackedWidget()
            self.group = QtWidgets.QButtonGroup(self)
            for i, name in enumerate(("ابعت للموبايل", "الربط والأجهزة", "الإعدادات", "ملفات التلفونات")):
                b = QtWidgets.QPushButton(name)
                b.setObjectName("tab")
                b.setCheckable(True)
                b.setCursor(Qt.PointingHandCursor)
                self.group.addButton(b, i)
                tl.addWidget(b, 1)
            self.group.button(0).setChecked(True)
            self.group.idClicked.connect(self.stack.setCurrentIndex)
            self.group.idClicked.connect(lambda i: self.pf_tab_opened() if i == 3 else None)
            root.addWidget(tabs)
            root.addWidget(self.stack, 1)
            self.stack.addWidget(self._send_tab())
            self.stack.addWidget(self._scroll(self._pair_tab()))
            self.stack.addWidget(self._scroll(self._settings_tab()))
            self.stack.addWidget(self._phone_tab())
            self.refresh(force=True)

        def _scroll(self, w):
            sa = QtWidgets.QScrollArea()
            sa.setWidgetResizable(True)
            sa.setFrameShape(QtWidgets.QFrame.NoFrame)
            sa.setHorizontalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
            sa.setWidget(w)
            return sa

        # ================= تاب 1: ابعت للموبايل
        def _send_tab(self):
            w = QtWidgets.QWidget()
            v = QtWidgets.QVBoxLayout(w)
            v.setContentsMargins(0, 0, 0, 0)
            v.setSpacing(8)
            self.circle = DropCircle()
            self.circle.dropped.connect(self.add_paths)
            self.circle.clicked.connect(self.pick)
            v.addWidget(self.circle, 1, Qt.AlignHCenter)
            row = QtWidgets.QHBoxLayout()
            row.addStretch(1)
            pick = QtWidgets.QPushButton("اختار ملف")
            pick.setObjectName("gold")
            pick.setCursor(Qt.PointingHandCursor)
            pick.clicked.connect(self.pick)
            row.addWidget(pick)
            row.addSpacing(8)
            self.target = QtWidgets.QComboBox()
            row.addWidget(self.target)
            row.addStretch(1)
            v.addLayout(row)
            hdr = QtWidgets.QHBoxLayout()
            h = QtWidgets.QLabel("آخر الملفات")
            h.setObjectName("h2")
            hdr.addWidget(h)
            hdr.addStretch(1)
            clr = QtWidgets.QPushButton("امسح اللي خلص")
            clr.setObjectName("link")
            clr.setStyleSheet("color:#A8AEBB; font-weight:400;")
            clr.setCursor(Qt.PointingHandCursor)
            clr.clicked.connect(lambda: State.outbox.clear_finished())
            hdr.addWidget(clr)
            op = QtWidgets.QPushButton("افتح فولدر اللي جاي من الموبايل")
            op.setObjectName("link")
            op.setCursor(Qt.PointingHandCursor)
            op.clicked.connect(open_recv)
            hdr.addWidget(op)
            v.addLayout(hdr)
            self.empty = QtWidgets.QLabel("لسه مفيش ملفات — اسحب ملف على الدايرة أو دوس «اختار ملف»")
            self.empty.setObjectName("muted")
            self.empty.setAlignment(Qt.AlignCenter)
            v.addWidget(self.empty)
            self.tiles_box = QtWidgets.QWidget()
            self.grid = QtWidgets.QGridLayout(self.tiles_box)
            self.grid.setContentsMargins(0, 0, 0, 0)
            self.grid.setSpacing(8)
            self.tiles = []
            for i in range(3):  # آخر 3 (زي الشكل)
                tile = Tile(self)
                self.tiles.append(tile)
                self.grid.addWidget(tile, 0, i)
                self.grid.setColumnStretch(i, 1)
            v.addWidget(self.tiles_box)
            # اللي جاي من A2R Home: اسم الملف + شريط تقدّم + سرعة/فاضل (كان صامت لحد ما يخلص)
            self.in_l = QtWidgets.QLabel("")
            self.in_l.setObjectName("muted")
            self.in_l.setWordWrap(True)
            self.in_l.setVisible(False)
            v.addWidget(self.in_l)
            self.in_bar = QtWidgets.QProgressBar()
            self.in_bar.setTextVisible(False)
            self.in_bar.setRange(0, 1000)
            self.in_bar.setVisible(False)
            v.addWidget(self.in_bar)
            # نقل Link: ابعت لموبايل عليه A2R Link (مباشرة — مش صادر A2R Home)
            xr = QtWidgets.QHBoxLayout()
            xb = QtWidgets.QPushButton("📱  ابعت لموبايل عليه A2R Link")
            xb.setObjectName("ghost")
            xb.setCursor(Qt.PointingHandCursor)
            xb.clicked.connect(self.x2_pick)
            xr.addWidget(xb)
            cb_push = QtWidgets.QPushButton("📋  ابعت الحافظة")
            cb_push.setObjectName("ghost")
            cb_push.setCursor(Qt.PointingHandCursor)
            cb_push.setToolTip("إرسال النص أو الرابط المنسوخ حاليًا لـ A2R Home")
            cb_push.clicked.connect(self.push_clipboard)
            xr.addWidget(cb_push)
            self.x2_l = QtWidgets.QLabel("")
            self.x2_l.setObjectName("muted")
            self.x2_l.setWordWrap(True)
            xr.addWidget(self.x2_l, 1)
            self.x2_c = QtWidgets.QPushButton("إلغاء")
            self.x2_c.setObjectName("danger")
            self.x2_c.setCursor(Qt.PointingHandCursor)
            self.x2_c.setVisible(False)
            self.x2_c.clicked.connect(self.x2_cancel)
            xr.addWidget(self.x2_c)
            v.addLayout(xr)
            self._x2_ask = None
            self._pad_ask = None
            self._x2_changed = -1
            return w

        # ---- نقل Link: A2R Link
        def x2_pick(self):
            m = QtWidgets.QMenu(self)
            a1 = m.addAction("ملفات…")
            a2 = m.addAction("فولدر كامل (بفولدراته)…")
            a = m.exec(QtGui.QCursor.pos())
            paths = []
            if a == a1:
                paths, _ = QtWidgets.QFileDialog.getOpenFileNames(self, "اختار اللي هتبعته", HOME)
            elif a == a2:
                d = QtWidgets.QFileDialog.getExistingDirectory(self, "اختار الفولدر", HOME)
                paths = [d] if d else []
            if paths:
                self.x2_send(paths)

        def x2_send(self, paths):
            src = x2_sources(paths)
            if not src:
                QtWidgets.QMessageBox.information(self, "A2R PC", "مفيش ملفات تتبعت")
                return
            d = PeerDlg(self, len(src), sum(x.s for x in src))
            if d.exec() and d.peer:
                X2.send(d.peer, paths)
                self.refresh(force=True)

        def x2_cancel(self):
            j = next((j for j in reversed(X2.jobs) if j.active()), None)
            if j:
                j.cancel()
                return
            o = next((o for o in (X2.recv.snapshot() if X2.recv else []) if o.state == "accepted"), None)
            if o and QtWidgets.QMessageBox.question(self, "A2R PC", "توقف الاستقبال من «%s»؟" % o.frm) == QtWidgets.QMessageBox.Yes:
                X2.recv.cancel(o.id, "me")

        # ================= تاب 4: ملفات التلفونات (PF1 — Home/Link)
        def _phone_tab(self):
            w = QtWidgets.QWidget()
            v = QtWidgets.QVBoxLayout(w)
            v.setContentsMargins(0, 0, 0, 0)
            v.setSpacing(8)
            self.pf_found = {}       # id -> (peer, آخر مرة ظهر)
            self.pf_peer = None      # التلفون المفتوح دلوقتي
            self.pf_path = None      # None = الجذور
            self.pf_roots = set()    # مسارات الجذور (اللي فوقها = الجذور)
            self.pf_all = None       # allFiles من التلفون
            self.pf_q = queue.Queue()  # نتايج الثريدات للشباك
            self.pf_gen = 0          # بيزيد مع كل تصفح/تلفون علشان النتايج القديمة تترمي
            self.pf_scanning = False
            self.pf_scanned = False
            self.pf_ask_cancel = None
            self.pf_dl_cancel = None
            self.pf_dl = None        # {name, got, total, speed, eta} وهو بينسخ
            self.pf_queue = []       # طابور نسخ متعدد الملفات / فولدر
            self.pf_items_raw = []   # آخر قائمة عناصر للبحث والفرز
            hdr = QtWidgets.QHBoxLayout()
            h = QtWidgets.QLabel("التلفونات اللي عليها Home أو Link على نفس الواي فاي")
            h.setObjectName("h2")
            hdr.addWidget(h, 1)
            self.pf_open_b = QtWidgets.QPushButton("افتح ملفات التلفون")
            self.pf_open_b.setObjectName("gold")
            self.pf_open_b.setCursor(Qt.PointingHandCursor)
            self.pf_open_b.clicked.connect(lambda: self.pf_open_selected())
            hdr.addWidget(self.pf_open_b)
            scan = QtWidgets.QPushButton("دوّر")
            scan.setObjectName("ghost")
            scan.setCursor(Qt.PointingHandCursor)
            scan.clicked.connect(lambda: self.pf_scan())
            hdr.addWidget(scan)
            v.addLayout(hdr)
            # فوق: التلفونات والعنوان والرسالة — تحت: الملفات واخدة باقي الشباك
            # (فاصل يتشد بالماوس لو عايز تكبّر جزء على حساب التاني)
            self.pf_split = QtWidgets.QSplitter(Qt.Vertical)
            self.pf_split.setChildrenCollapsible(False)
            top_w = QtWidgets.QWidget()
            tv = QtWidgets.QVBoxLayout(top_w)
            tv.setContentsMargins(0, 0, 0, 0)
            tv.setSpacing(8)
            self.pf_phones = QtWidgets.QListWidget()
            self.pf_phones.setMinimumHeight(38)
            self.pf_phones.setMaximumHeight(120)
            self.pf_phones.itemClicked.connect(lambda it: self.pf_phone_clicked(it))
            self.pf_phones.itemDoubleClicked.connect(lambda it: self.pf_phone_clicked(it, force=True))
            self.pf_phones.itemActivated.connect(lambda it: self.pf_phone_clicked(it, force=True))
            tv.addWidget(self.pf_phones)
            mr = QtWidgets.QHBoxLayout()
            self.pf_ip = QtWidgets.QLineEdit()
            self.pf_ip.setPlaceholderText("التلفون مش ظاهر؟ اكتب رقمه على الشبكة (مثلاً 192.168.1.20)")
            self.pf_ip.setLayoutDirection(Qt.LeftToRight)
            self.pf_ip.returnPressed.connect(self.pf_by_ip)
            mr.addWidget(self.pf_ip, 1)
            mb = QtWidgets.QPushButton("وصّل بالعنوان")
            mb.setObjectName("ghost")
            mb.setCursor(Qt.PointingHandCursor)
            mb.clicked.connect(self.pf_by_ip)
            mr.addWidget(mb)
            tv.addLayout(mr)
            self.pf_msg = QtWidgets.QLabel("دوس «دوّر» وبعدين دوس على التلفون — هيطلب موافقة من التلفون أول مرة بس.")
            self.pf_msg.setObjectName("muted")
            self.pf_msg.setWordWrap(True)
            tv.addWidget(self.pf_msg)
            # الموافقة باينة في الشباك مع إلغاء طول ما احنا مستنيين التلفون
            self.pf_ask_box = QtWidgets.QFrame()
            self.pf_ask_box.setObjectName("card")
            al = QtWidgets.QHBoxLayout(self.pf_ask_box)
            al.setContentsMargins(11, 6, 11, 6)
            self.pf_ask_l = QtWidgets.QLabel("وافق من التلفون…")
            self.pf_ask_l.setStyleSheet("font-size:13px; font-weight:700; color:#F0C35A;")
            al.addWidget(self.pf_ask_l, 1)
            ac = QtWidgets.QPushButton("إلغاء")
            ac.setObjectName("danger")
            ac.setCursor(Qt.PointingHandCursor)
            ac.clicked.connect(lambda: self.pf_ask_cancel and self.pf_ask_cancel.set())
            al.addWidget(ac)
            self.pf_ask_box.setVisible(False)
            tv.addWidget(self.pf_ask_box)
            self.pf_warn = QtWidgets.QLabel("التلفون لسه ما اداش صلاحية كل الملفات — اللي ظاهر جزئي، فعّلها من التلفون")
            self.pf_warn.setWordWrap(True)
            self.pf_warn.setStyleSheet("color:#F0C35A; font-weight:700;")
            self.pf_warn.setVisible(False)
            tv.addWidget(self.pf_warn)
            bot_w = QtWidgets.QWidget()
            bv = QtWidgets.QVBoxLayout(bot_w)
            bv.setContentsMargins(0, 0, 0, 0)
            bv.setSpacing(8)
            pr = QtWidgets.QHBoxLayout()
            up = QtWidgets.QPushButton("اللي فوقه")
            up.setObjectName("ghost")
            up.setCursor(Qt.PointingHandCursor)
            up.clicked.connect(self.pf_up)
            pr.addWidget(up)
            roots = QtWidgets.QPushButton("الجذور")
            roots.setObjectName("ghost")
            roots.setCursor(Qt.PointingHandCursor)
            roots.clicked.connect(lambda: self.pf_browse(None))
            pr.addWidget(roots)
            ref = QtWidgets.QPushButton("تحديث")
            ref.setObjectName("ghost")
            ref.setCursor(Qt.PointingHandCursor)
            ref.clicked.connect(lambda: self.pf_browse(self.pf_path))
            pr.addWidget(ref)
            self.pf_path_l = QtWidgets.QLabel("")
            self.pf_path_l.setObjectName("muted")
            self.pf_path_l.setLayoutDirection(Qt.LeftToRight)
            self.pf_path_l.setAlignment(Qt.AlignRight | Qt.AlignVCenter)
            self.pf_path_l.setSizePolicy(QtWidgets.QSizePolicy.Ignored, QtWidgets.QSizePolicy.Preferred)
            self.pf_path_l.setTextInteractionFlags(Qt.TextSelectableByMouse)
            pr.addWidget(self.pf_path_l, 1)
            bv.addLayout(pr)
            fr = QtWidgets.QHBoxLayout()
            self.pf_filter = QtWidgets.QLineEdit()
            self.pf_filter.setPlaceholderText("🔍 دوّر جوه الفولدر…")
            self.pf_filter.textChanged.connect(self._pf_apply_view)
            fr.addWidget(self.pf_filter, 1)
            self.pf_sort = QtWidgets.QComboBox()
            self.pf_sort.setMinimumWidth(105)
            self.pf_sort.addItems(["بالاسم", "الحجم ↓", "الأحدث"])
            self.pf_sort.currentIndexChanged.connect(self._pf_apply_view)
            fr.addWidget(self.pf_sort)
            bv.addLayout(fr)
            self.pf_files = QtWidgets.QListWidget()
            self.pf_files.setSelectionMode(QtWidgets.QAbstractItemView.ExtendedSelection)
            self.pf_files.setMinimumHeight(170)
            self.pf_files.itemDoubleClicked.connect(self.pf_file_double)
            self.pf_files.itemActivated.connect(self.pf_file_double)
            bv.addWidget(self.pf_files, 1)
            br = QtWidgets.QHBoxLayout()
            cb = QtWidgets.QPushButton("انسخ للكمبيوتر")
            cb.setObjectName("ghost")
            cb.setCursor(Qt.PointingHandCursor)
            cb.clicked.connect(lambda: self.pf_copy(False))
            br.addWidget(cb)
            cob = QtWidgets.QPushButton("انسخ وافتح")
            cob.setObjectName("gold")
            cob.setCursor(Qt.PointingHandCursor)
            cob.clicked.connect(lambda: self.pf_copy(True))
            br.addWidget(cob)
            br.addStretch(1)
            ob = QtWidgets.QPushButton("افتح فولدر اللي جاي من التلفون")
            ob.setObjectName("link")
            ob.setCursor(Qt.PointingHandCursor)
            ob.clicked.connect(open_recv)
            br.addWidget(ob)
            bv.addLayout(br)
            dr = QtWidgets.QHBoxLayout()
            self.pf_dl_l = QtWidgets.QLabel("")
            self.pf_dl_l.setObjectName("muted")
            self.pf_dl_l.setVisible(False)  # بيظهر مع النسخ ونتيجته بس، علشان قايمة الملفات تكبر
            self.pf_dl_l.setWordWrap(True)
            dr.addWidget(self.pf_dl_l, 1)
            self.pf_dl_x = QtWidgets.QPushButton("إلغاء النسخ")
            self.pf_dl_x.setObjectName("danger")
            self.pf_dl_x.setCursor(Qt.PointingHandCursor)
            self.pf_dl_x.setVisible(False)
            self.pf_dl_x.clicked.connect(lambda: self.pf_dl_cancel and self.pf_dl_cancel.set())
            dr.addWidget(self.pf_dl_x)
            bv.addLayout(dr)
            self.pf_bar = QtWidgets.QProgressBar()
            self.pf_bar.setTextVisible(False)
            self.pf_bar.setRange(0, 1000)
            self.pf_bar.setVisible(False)
            bv.addWidget(self.pf_bar)
            self.pf_split.addWidget(top_w)
            self.pf_split.addWidget(bot_w)
            self.pf_split.setStretchFactor(0, 0)
            self.pf_split.setStretchFactor(1, 1)
            self.pf_split.setSizes([200, 460])
            v.addWidget(self.pf_split, 1)
            return w

        def pf_tab_opened(self):
            if not self.pf_scanned:
                self.pf_scan()

        def pf_scan(self):
            if self.pf_scanning:
                return
            self.pf_scanning = True
            self.pf_scanned = True
            self.pf_msg.setText("بيدوّر على التلفونات على الواي فاي…")

            known_hosts = {p["host"] for p, _t in list(self.pf_found.values())}

            def work():
                by_id = {}
                try:
                    for p in x2_scan(1.5):
                        if p.get("kind") in ("home", "link"):
                            by_id[p["id"]] = p
                except Exception:
                    pass
                now = time.time()
                for p, t in list(PF_SEEN.values()):
                    if now - t < 25:
                        by_id[p["id"]] = p
                # Home وLink على نفس التلفون بيشاركوا بورت UDP فممكن واحد بس يرد —
                # نسأل كل عنوان ظهر على البورتين علشان الاتنين يبانوا
                for host in {p["host"] for p in by_id.values()} | known_hosts:
                    try:
                        for p in pf_hello_all(host):
                            by_id[p["id"]] = p
                    except Exception:
                        pass
                self.pf_q.put(("scan", list(by_id.values())))
            threading.Thread(target=work, daemon=True, name="a2r-pf-scan").start()

        def pf_by_ip(self):
            ip = self.pf_ip.text().strip()
            if not ip:
                return
            self.pf_msg.setText("بيجرّب يوصل لـ %s…" % ip)

            def work():
                try:
                    p = pf_hello_ip(ip)
                except Exception:
                    p = None
                self.pf_q.put(("by_ip", ip, p))
            threading.Thread(target=work, daemon=True, name="a2r-pf-ip").start()

        def pf_phones_fill(self):
            now = time.time()
            cur0 = self.pf_peer["id"] if self.pf_peer else None
            live = [p for p, t in self.pf_found.values() if now - t < 120 or t > now or p["id"] == cur0]
            live.sort(key=lambda p: (0 if p.get("pf") else 1, p["name"]))
            cur = self.pf_peer["id"] if self.pf_peer else None
            self.pf_phones.blockSignals(True)
            self.pf_phones.clear()
            for p in live:
                kind = "Home" if p["kind"] == "home" else "Link"
                txt = "📱 %s  •  %s  •  %s" % (p["name"], kind, p["host"])
                if not p.get("pf"):
                    txt += "  — حدّث التطبيق على التلفون"
                it = QtWidgets.QListWidgetItem(txt)
                it.setData(Qt.UserRole, p)
                self.pf_phones.addItem(it)
                if p["id"] == cur:
                    self.pf_phones.setCurrentItem(it)
            if live and not self.pf_phones.currentItem():
                self.pf_phones.setCurrentRow(0)
            self.pf_phones.blockSignals(False)
            return live

        def pf_phone_clicked(self, it, force=False):
            p = it.data(Qt.UserRole) if it else None
            if p:
                self.pf_open_peer(p)

        def pf_open_selected(self):
            it = self.pf_phones.currentItem()
            if not it:
                self.pf_msg.setText("مفيش تلفون ظاهر — دوس «دوّر» واتأكد إن التلفون على نفس الواي فاي والتطبيق فاتح.")
                return
            self.pf_open_peer(it.data(Qt.UserRole))

        def pf_open_peer(self, peer):
            if not peer:
                return
            self.pf_peer = peer
            self.pf_path = None
            self.pf_gen += 1
            self.pf_files.clear()
            self.pf_path_l.setText("")
            self.pf_warn.setVisible(False)
            self.pf_phones_fill()
            if not peer.get("pf"):
                self.pf_msg.setText("«%s» ظاهر بس نسخة التطبيق عليه قديمة — حدّث التطبيق على التلفون علشان تقدر تتصفح ملفاته." % peer["name"])
                return
            if pf_token_for(peer["id"]):
                self.pf_browse(None)
            else:
                self.pf_ask_then(lambda: self.pf_browse(None))

        def pf_ask_then(self, after):
            """يطلب موافقة من التلفون (باينة في الشباك مع إلغاء) وبعدين ينفذ after على الشباك."""
            peer = self.pf_peer
            if not peer or self.pf_ask_cancel is not None:
                return
            cancel = threading.Event()
            self.pf_ask_cancel = cancel
            self.pf_ask_l.setText("وافق من التلفون «%s»…" % peer["name"])
            self.pf_ask_box.setVisible(True)
            self.pf_msg.setText("طلبنا موافقة من «%s» — وافق من التلفون علشان نشوف ملفاته." % peer["name"])

            def work():
                try:
                    pf_ask(peer, cancel=cancel,
                           on_state=lambda st, msg: self.pf_q.put(("ask_state", msg)))
                    self.pf_q.put(("ask_ok", peer["id"], after))
                except PfError as e:
                    self.pf_q.put(("ask_err", str(e)))
                except Exception as e:
                    self.pf_q.put(("ask_err", "حصلت مشكلة في طلب الموافقة: %s" % e))
            threading.Thread(target=work, daemon=True, name="a2r-pf-ask").start()

        def pf_browse(self, path):
            peer = self.pf_peer
            if not peer:
                self.pf_msg.setText("اختار تلفون الأول من القايمة اللي فوق.")
                return
            if not peer.get("pf"):
                self.pf_msg.setText("حدّث التطبيق على التلفون الأول علشان تقدر تتصفح ملفاته.")
                return
            if not pf_token_for(peer["id"]):
                self.pf_ask_then(lambda: self.pf_browse(path))
                return
            self.pf_gen += 1
            gen = self.pf_gen
            self.pf_path = path
            self.pf_msg.setText("بيجيب ملفات «%s»…" % peer["name"])

            def work():
                try:
                    res = pf_files(peer, path)
                    self.pf_q.put(("files", gen, peer, path, res, ""))
                except PfError as e:
                    self.pf_q.put(("files", gen, peer, path, None, (e.kind, str(e))))
                except Exception as e:
                    self.pf_q.put(("files", gen, peer, path, None, ("net", "مقدرناش نجيب الملفات: %s" % e)))
            threading.Thread(target=work, daemon=True, name="a2r-pf-files").start()

        def pf_up(self):
            if not self.pf_path or self.pf_path in self.pf_roots:
                self.pf_browse(None)
            else:
                parent = pf_parent(self.pf_path)
                self.pf_browse(parent if parent and parent != "/" else None)

        def pf_files_fill(self, res, path):
            self.pf_all = res.get("allFiles")
            self.pf_warn.setVisible(self.pf_all is False)
            if not path:
                self.pf_roots = {e["p"] for e in res.get("roots") or []}
            self.pf_path_l.setText(path or "الجذور والاختصارات")
            self.pf_path_l.setToolTip(path or "")
            self.pf_items_raw = list(res.get("items") or [])
            self._pf_apply_view()
            if self.pf_items_raw:
                self.pf_msg.setText("ملفات «%s» — تقدر تختار أكتر من ملف (Ctrl/Shift) أو فولدر كامل وتنسخهم." % self.pf_peer["name"])
            else:
                self.pf_msg.setText("مفيش حاجة ظاهرة هنا — يمكن الفولدر فاضي أو الصلاحية لسه ما اتفعلتش من التلفون.")

        def _pf_apply_view(self):
            q = self.pf_filter.text().strip().casefold() if hasattr(self, "pf_filter") else ""
            sm = self.pf_sort.currentIndex() if hasattr(self, "pf_sort") else 0
            items = [e for e in getattr(self, "pf_items_raw", []) if not q or q in e["n"].casefold()]
            if self.pf_path:
                if sm == 1:
                    items.sort(key=lambda e: (0 if e["d"] else 1, -(e.get("s") or 0), e["n"].casefold()))
                elif sm == 2:
                    items.sort(key=lambda e: (0 if e["d"] else 1, -(e.get("m") or 0), e["n"].casefold()))
                else:
                    items.sort(key=lambda e: (0 if e["d"] else 1, e["n"].casefold()))
            self.pf_files.clear()
            for e in items:
                if e.get("root"):
                    txt = "💾 " + e["n"]
                    if e.get("total"):
                        txt += "  •  فاضي %s من %s" % (fmt_size(e.get("free")), fmt_size(e.get("total")))
                elif e.get("shortcut"):
                    txt = "⭐ " + e["n"]
                elif e["d"]:
                    txt = "📁 " + e["n"]
                else:
                    txt = "📄 %s  •  %s" % (e["n"], fmt_size(e["s"]))
                    if e.get("m"):
                        ms = e["m"] / 1000.0 if e["m"] > 10 ** 11 else float(e["m"])
                        try:
                            txt += "  •  " + time.strftime("%d/%m/%Y %H:%M", time.localtime(ms))
                        except Exception:
                            pass
                it = QtWidgets.QListWidgetItem(txt)
                it.setData(Qt.UserRole, e)
                it.setToolTip(e["p"])
                self.pf_files.addItem(it)

        def pf_file_double(self, it):
            e = it.data(Qt.UserRole) if it else None
            if not e:
                return
            if e["d"]:
                self.pf_browse(e["p"])
            else:
                self.pf_copy(True, entry=e)

        def pf_copy(self, open_after, entry=None):
            peer = self.pf_peer
            if not peer:
                self.pf_msg.setText("اختار تلفون الأول من القايمة اللي فوق.")
                return
            entries = [entry] if entry is not None else [it.data(Qt.UserRole) for it in self.pf_files.selectedItems() if it.data(Qt.UserRole)]
            if not entries:
                self.pf_msg.setText("اختار ملف أو فولدر من القايمة الأول.")
                return
            if self.pf_dl is not None:
                self.pf_msg.setText("في نسخ شغال دلوقتي — استنى يخلص أو الغيه الأول.")
                return
            if not pf_token_for(peer["id"]):
                self.pf_ask_then(lambda: self.pf_copy(open_after, entry=entry))
                return
            # لو فيه فولدر أو أكتر من ملف: نجهز طابور النسخ في الخلفية
            if len(entries) > 1 or any(e["d"] for e in entries):
                self.pf_msg.setText("بيجهّز قايمة الملفات للنسخ…")
                self.pf_dl_l.setVisible(True)
                self.pf_dl_l.setText("بيجمع الملفات من التلفون…")
                def gather():
                    queue_items = []
                    meta = {"cap": False, "deep": False, "err_dirs": 0}
                    def walk_dir(dpath, rel_base, depth=0):
                        if depth > 6:
                            meta["deep"] = True
                            return
                        if len(queue_items) >= 500:
                            meta["cap"] = True
                            return
                        try:
                            res = pf_files(peer, dpath)
                        except Exception:
                            meta["err_dirs"] += 1
                            return
                        for child in res.get("items") or []:
                            if child.get("root") or child.get("shortcut"):
                                continue
                            if child["d"]:
                                walk_dir(child["p"], os.path.join(rel_base, safe_name(child["n"])), depth + 1)
                            elif len(queue_items) < 500:
                                queue_items.append((child, rel_base))
                            else:
                                meta["cap"] = True
                                return
                    for e in entries:
                        if e["d"]:
                            walk_dir(e["p"], safe_name(e["n"]))
                        elif len(queue_items) < 500:
                            queue_items.append((e, ""))
                        else:
                            meta["cap"] = True
                    self.pf_q.put(("dl_queue", peer, queue_items, open_after and len(queue_items) == 1, meta))
                threading.Thread(target=gather, daemon=True, name="a2r-pf-walk").start()
                return
            self._pf_start_dl(peer, entries[0], "", open_after)

        def _pf_start_dl(self, peer, e, rel_dir, open_after):
            cancel = threading.Event()
            self.pf_dl_cancel = cancel
            self.pf_dl = {"name": e["n"], "got": 0, "total": e.get("s") or 0, "speed": 0.0, "eta": -1}
            self.pf_dl_x.setVisible(True)
            self.pf_dl_l.setVisible(True)
            self.pf_bar.setVisible(True)
            self.pf_bar.setValue(0)
            left = len(self.pf_queue)
            pfx = ("(فاضل %d) " % left) if left else ""
            self.pf_dl_l.setText(pfx + "بينسخ «%s» من «%s»…" % (e["n"], peer["name"]))
            dst_dir = os.path.join(RECV_DIR, rel_dir) if rel_dir else RECV_DIR

            def prog(got, total, speed, eta):
                if self.pf_dl is not None:
                    self.pf_dl.update(got=got, total=total, speed=speed, eta=eta)

            def work():
                try:
                    os.makedirs(dst_dir, exist_ok=True)
                    res = pf_download(peer, e["p"], name=e["n"], size=e.get("s"),
                                      dest_dir=dst_dir, cancel=cancel, on_progress=prog)
                    self.pf_q.put(("dl_ok", peer, e, res, open_after))
                except PfError as ex:
                    self.pf_q.put(("dl_err", peer, e, (ex.kind, str(ex)), open_after))
                except Exception as ex:
                    self.pf_q.put(("dl_err", peer, e, ("net", "النسخ فشل: %s" % ex), open_after))
            threading.Thread(target=work, daemon=True, name="a2r-pf-dl").start()

        def pf_poll(self):
            """نتايج ثريدات ملفات التلفونات + شريط تقدّم النسخ — بتتنادى من refresh."""
            if not hasattr(self, "pf_q"):
                return
            try:
                while True:
                    m = self.pf_q.get_nowait()
                    kind = m[0]
                    if kind == "scan":
                        self.pf_scanning = False
                        now = time.time()
                        for p in m[1]:
                            self.pf_found[p["id"]] = (p, now)
                            if self.pf_peer and self.pf_peer["id"] == p["id"]:
                                self.pf_peer = p
                        live = self.pf_phones_fill()
                        if live:
                            self.pf_msg.setText("لقينا %d تلفون — دوس على التلفون علشان تفتح ملفاته (أول مرة هيطلب موافقة منه)." % len(live))
                        else:
                            self.pf_msg.setText("مفيش تلفون بيرد — اتأكد إن التلفون على نفس الواي فاي وإن Home أو Link فاتح، أو اكتب رقمه تحت.")
                    elif kind == "by_ip":
                        _k, ip, p = m
                        if p:
                            self.pf_found[p["id"]] = (p, time.time() + 3600)
                            self.pf_phones_fill()
                            self.pf_open_peer(p)
                        else:
                            self.pf_msg.setText("مفيش Home أو Link بيرد على %s — اتأكد من الرقم وإن التطبيق فاتح على التلفون." % ip)
                    elif kind == "ask_state":
                        self.pf_ask_l.setText(m[1] if "وافق" in m[1] else "وافق من التلفون… (%s)" % m[1])
                    elif kind == "ask_ok":
                        self.pf_ask_cancel = None
                        self.pf_ask_box.setVisible(False)
                        self.pf_msg.setText("التلفون وافق ✓")
                        if self.pf_peer and self.pf_peer["id"] == m[1]:
                            m[2]()
                    elif kind == "ask_err":
                        self.pf_ask_cancel = None
                        self.pf_ask_box.setVisible(False)
                        self.pf_msg.setText(m[1])
                    elif kind == "files":
                        _k, gen, peer, path, res, err = m
                        if gen != self.pf_gen or not self.pf_peer or peer["id"] != self.pf_peer["id"]:
                            continue
                        if err:
                            if err[0] == "auth":  # التوكن مات واتمسح: موافقة من جديد وبعدين نفس التصفح
                                self.pf_msg.setText(err[1])
                                self.pf_ask_then(lambda pth=path: self.pf_browse(pth))
                            else:
                                self.pf_msg.setText(err[1])
                        else:
                            self.pf_files_fill(res, path)
                    elif kind == "dl_queue":
                        _k, peer, qitems, open_after, meta = m
                        warns = []
                        if meta.get("cap"):
                            warns.append("تم الوصول لحد 500 ملف — اتخطى الباقي")
                        if meta.get("deep"):
                            warns.append("في مجلدات أعمق من 6 مستويات — اتخطت")
                        if meta.get("err_dirs"):
                            warns.append("تعذّرت قراءة %d مجلد" % meta["err_dirs"])
                        if warns:
                            wtxt = "⚠️ تنبيه نسخ الفولدر: " + " • ".join(warns)
                            self.pf_msg.setText(wtxt)
                            log(wtxt)
                        if not qitems:
                            self.pf_dl_l.setText("مفيش ملفات جوه الاختيار." + (" (" + " • ".join(warns) + ")" if warns else ""))
                        else:
                            self.pf_queue = list(qitems)
                            nxt, rel = self.pf_queue.pop(0)
                            self._pf_start_dl(peer, nxt, rel, open_after)
                    elif kind == "dl_ok":
                        _k, peer, e, res, open_after = m
                        self.pf_dl = None
                        self.pf_dl_cancel = None
                        where = res["path"]
                        log("اتنسخ من «%s»: %s" % (peer["name"], where))
                        if self.pf_queue:
                            nxt, rel = self.pf_queue.pop(0)
                            self._pf_start_dl(peer, nxt, rel, False)
                        else:
                            self.pf_dl_x.setVisible(False)
                            self.pf_bar.setVisible(False)
                            self.pf_dl_l.setText(("«%s» موجود أصلًا بنفس الحجم ✓" % e["n"]) if res.get("already")
                                                 else "خلص النسخ ✓ — آخر ملف: «%s» (%s)" % (e["n"], fmt_size(res.get("size") or 0)))
                            if open_after and not _open_path(where):
                                self.pf_dl_l.setText("اتنسخ «%s» بس مقدرناش نفتحه — افتحه من الفولدر." % e["n"])
                    elif kind == "dl_err":
                        _k, peer, e, err, open_after = m
                        self.pf_dl = None
                        self.pf_dl_cancel = None
                        if err[0] == "cancelled":
                            self.pf_queue.clear()
                        if err[0] == "auth" and self.pf_peer and self.pf_peer["id"] == peer["id"]:
                            self.pf_dl_x.setVisible(False)
                            self.pf_bar.setVisible(False)
                            self.pf_dl_l.setText(err[1])
                            self.pf_ask_then(lambda: self.pf_copy(open_after, entry=e))
                        elif self.pf_queue:
                            log("تخطي «%s»: %s" % (e["n"], err[1]))
                            nxt, rel = self.pf_queue.pop(0)
                            self._pf_start_dl(peer, nxt, rel, False)
                        else:
                            self.pf_dl_x.setVisible(False)
                            self.pf_bar.setVisible(False)
                            self.pf_dl_l.setText(err[1])
            except queue.Empty:
                pass
            if self.pf_dl is not None:
                d = self.pf_dl
                total = d.get("total") or 0
                pct = int(d["got"] * 100 / total) if total else 0
                self.pf_bar.setValue(int(1000 * d["got"] / total) if total else 0)
                self.pf_dl_l.setText("بينسخ «%s»: %d%% (%s من %s) • %s/s • فاضل %s"
                                     % (d["name"], pct, fmt_size(d["got"]), fmt_size(total),
                                        fmt_size(d.get("speed") or 0), _fmt_eta(d.get("eta", -1))))

        def x2_status(self):
            j = next((j for j in reversed(X2.jobs) if j.active()), None)
            o = next((o for o in (X2.recv.snapshot() if X2.recv else []) if o.state == "accepted" and o.start_at), None)
            if j:
                pct = int(j.got() * 100 / j.total) if j.total else 0
                if j.state == "waiting":
                    t = "مستني «%s» يقبل" % j.peer["name"] + (" — في الطابور (قبلك %d)" % j.pos if j.pos > 0 else "")
                else:
                    t = "بيبعت لـ «%s»: %d%% • %d من %d • %s/s • فاضل %s" % (j.peer["name"], pct, j.done_count(), len(j.src), fmt_size(j.speed), _fmt_eta(j.eta()))
                self.x2_l.setText(t)
                self.x2_c.setVisible(True)
            elif o:
                pct = int(o.got() * 100 / o.total) if o.total else 0
                cur = next((f.n for f in o.files if not f.done), "")
                self.x2_l.setText("بيستقبل من «%s»: %s — %d%% • %d من %d • %s/s • فاضل %s" % (o.frm, cur, pct, o.done_count(), len(o.files), fmt_size(o.speed), _fmt_eta(o.eta())))
                self.x2_c.setVisible(True)
            else:
                self.x2_c.setVisible(False)
                last = X2.jobs[-1] if X2.jobs else None
                if last:
                    msg = {"done": "اتبعت ✓", "rejected": "رفض", "expired": "مردّش", "cancelled": "اتلغى", "partial": "اتبعت جزء"}.get(last.state, "النقل اتقطع")
                    self.x2_l.setText("آخر إرسال لـ «%s»: %s (%d من %d)" % (last.peer["name"], msg, last.done_count(), len(last.src)))
                else:
                    self.x2_l.setText("الكمبيوتر ظاهر في «إرسال» على موبايلات A2R Link باسم «%s»" % socket.gethostname())

        def inbox_status(self):
            items = inbox().snapshot()
            act = next((x for x in items if x["state"] == "receiving"), None)
            x2o = next((o for o in (X2.recv.snapshot() if X2.recv else []) if o.state == "accepted" and o.start_at), None)
            if act:
                pct = int(act["got"] * 100 / act["size"]) if act["size"] else 0
                self.in_l.setText("⬇ بيستلم من «%s»: %s — %d%% (%s من %s) • %s/s • فاضل %s"
                                  % (act["from"], act["name"], pct, fmt_size(act["got"]), fmt_size(act["size"]),
                                     fmt_size(act["speed"]), _fmt_eta(act["eta"])))
                self.in_bar.setValue(int(1000 * act["got"] / max(1, act["size"])))
                self.in_bar.setVisible(True)
                self.in_l.setVisible(True)
            elif x2o:
                self.in_bar.setValue(int(1000 * x2o.got() / max(1, x2o.total)))
                self.in_bar.setVisible(True)
                cur = next((f.n for f in x2o.files if not f.done), "")
                pct = int(x2o.got() * 100 / x2o.total) if x2o.total else 0
                self.in_l.setText("⬇ بيستقبل من «%s»: %s — %d%% (%s من %s) • %s/s • فاضل %s"
                                  % (x2o.frm, cur, pct, fmt_size(x2o.got()), fmt_size(x2o.total),
                                     fmt_size(x2o.speed), _fmt_eta(x2o.eta())))
                self.in_l.setVisible(True)
            elif items:
                last = items[0]
                self.in_bar.setVisible(False)
                self.in_l.setText(("✓ وصل من «%s»: %s (%s) في Downloads\\A2R" % (last["from"], last["name"], fmt_size(last["size"])))
                                  if last["state"] == "done" else
                                  ("✕ مكمّلش من «%s»: %s — %s" % (last["from"], last["name"], last["err"])))
                self.in_l.setVisible(True)
            else:
                self.in_bar.setVisible(False)
                self.in_l.setText("")
                self.in_l.setVisible(False)

        def upd_action(self):
            u = Updater.snapshot()
            if u["state"] == "ready":
                if QtWidgets.QMessageBox.question(
                        self, "A2R PC",
                        "هل تريد تثبيت v%s الآن؟ سيُغلق البرنامج ويُعاد فتحه تلقائيًا، وستبقى الإعدادات والربط كما هي.\n"
                        "إذا لم يعمل الإصدار الجديد فسيعود البرنامج إلى الإصدار السابق تلقائيًا." % u["avail"]["version"]) == QtWidgets.QMessageBox.Yes:
                    if Updater.install():
                        self.really_quit()
                    else:
                        QtWidgets.QMessageBox.information(self, "A2R PC", "لا يمكن التثبيت إلا من ملف exe.")
            elif u["avail"] and u["avail"].get("kind") == "manual":
                QtGui.QDesktopServices.openUrl(QtCore.QUrl(u["avail"]["url"]))
            elif u["avail"]:
                threading.Thread(target=Updater.download, daemon=True).start()
                self.refresh(force=True)

        def upd_status(self):
            u = Updater.snapshot()
            if not u["avail"]:
                if u["msg"]:
                    self.upd_box.setVisible(True)
                    self.upd_l.setText(u["msg"])
                    self.upd_bar.setVisible(False)
                    self.upd_b.setVisible(False)
                else:
                    self.upd_box.setVisible(False)
                return
            self.upd_b.setVisible(True)
            self.upd_box.setVisible(True)
            v, size = u["avail"]["version"], u["avail"]["size"]
            if u["avail"].get("kind") == "manual":
                self.upd_l.setText("يتوفر تحديث جديد v%s — يلزم تنزيله يدويًا مرة واحدة: نزّل A2R-PC.exe وشغّله مباشرة (ملف واحد)" % v)
                self.upd_bar.setVisible(False)
                self.upd_b.setEnabled(True)
                self.upd_b.setText("افتح صفحة التنزيل")
                return
            if u["state"] == "downloading":
                pct = int(u["got"] * 100 / size) if size else 0
                self.upd_l.setText("جارٍ تنزيل التحديث v%s: %d%% (%s من %s) • %s/s" % (v, pct, fmt_size(u["got"]), fmt_size(size), fmt_size(u["speed"])))
                self.upd_bar.setValue(int(1000 * u["got"] / max(1, size)))
                self.upd_bar.setVisible(True)
                self.upd_b.setEnabled(False)
                self.upd_b.setText("جارٍ التنزيل…")
            elif u["state"] == "ready":
                self.upd_l.setText("يتوفر تحديث جديد v%s — جاهز للتثبيت ✓" % v)
                self.upd_bar.setVisible(False)
                self.upd_b.setEnabled(True)
                self.upd_b.setText("ثبّت التحديث وأعد التشغيل")
            elif u["state"] == "failed":
                self.upd_l.setText("يتوفر تحديث جديد v%s — فشل التنزيل: %s" % (v, u["err"]))
                self.upd_bar.setVisible(False)
                self.upd_b.setEnabled(True)
                self.upd_b.setText("حاول مرة أخرى")
            else:
                self.upd_l.setText("يتوفر تحديث جديد: A2R PC v%s (%s) — اضغط «تحميل التحديث» لتنزيله" % (v, fmt_size(size)))
                self.upd_bar.setVisible(False)
                self.upd_b.setEnabled(True)
                self.upd_b.setText("تحميل التحديث")

        def x2_trust_rebuild(self):
            while self.tr_box.count():
                it = self.tr_box.takeAt(0)
                if it.widget():
                    it.widget().deleteLater()
            t = X2.trusted() if X2.data is not None else {}
            if not t:
                e = QtWidgets.QLabel("مفيش — لما يوصلك طلب علّم «اقبل دايمًا من الجهاز ده».")
                e.setObjectName("muted")
                self.tr_box.addWidget(e)
            for fid, e in t.items():
                rw = QtWidgets.QWidget()
                rl = QtWidgets.QHBoxLayout(rw)
                rl.setContentsMargins(0, 0, 0, 0)
                lb = QtWidgets.QLabel("✓ " + str(e.get("n", "جهاز")))
                lb.setStyleSheet("color:#5BD38E;")
                rl.addWidget(lb, 1)
                b = QtWidgets.QPushButton("شيل")
                b.setObjectName("danger")
                b.setCursor(Qt.PointingHandCursor)
                b.clicked.connect(lambda _=False, k=fid: (X2.revoke(k), self.x2_trust_rebuild()))
                rl.addWidget(b)
                self.tr_box.addWidget(rw)

        def push_clipboard(self):
            txt = clip_get() or ""
            if not txt.strip():
                QtWidgets.QMessageBox.information(self, "A2R PC", "الحافظة فاضية — انسخ نص أو رابط الأول.")
                return
            State.clip_push = {"id": int(State.clip_push["id"]) + 1, "text": txt[:200000], "at": time.time()}
            log("الحافظة جاهزة للموبايل (%d حرف)" % len(txt))
            if tray.isVisible():
                tray.showMessage("A2R PC", "الحافظة جاهزة — افتح تاب الكمبيوتر في A2R Home واضغط «استلم الحافظة».", icon, 3000)

        def pick(self):
            files, _ = QtWidgets.QFileDialog.getOpenFileNames(self, "اختار الملفات اللي هتتبعت للموبايل", HOME)
            if files:
                self.add_paths(files)

        def add_paths(self, paths):
            if not State.pairing.tokens:
                QtWidgets.QMessageBox.information(self, "A2R PC", "لسه مفيش موبايل مربوط — اربط الموبايل الأول من تاب «الربط والأجهزة».")
                self.group.button(1).click()
                return
            n = queue_paths(State.outbox, paths, self.target.currentData() or "*", on_err=lambda e: log("فولدر: " + e))
            if n:
                log("اتحط %d للموبايل — هيوصل أول ما A2R Home يكون على واي فاي البيت" % n)
            self.refresh(force=True)

        def dragEnterEvent(self, e):  # السحب على أي حتة في الشباك
            if e.mimeData().hasUrls():
                e.acceptProposedAction()

        def dropEvent(self, e):
            paths = [u.toLocalFile() for u in e.mimeData().urls() if u.isLocalFile()]
            if paths:
                self.add_paths(paths)

        # ================= تاب 2: الربط والأجهزة
        def _pair_tab(self):
            w = QtWidgets.QWidget()
            v = QtWidgets.QVBoxLayout(w)
            v.setContentsMargins(0, 0, 0, 0)
            v.setSpacing(8)
            self.code_card = QtWidgets.QFrame()
            self.code_card.setObjectName("card")
            cl = QtWidgets.QVBoxLayout(self.code_card)
            cl.setContentsMargins(14, 10, 14, 10)
            a = QtWidgets.QLabel("كود الربط — اكتبه في A2R Home (تاب الكمبيوتر ← دوّر)")
            a.setObjectName("muted")
            a.setAlignment(Qt.AlignCenter)
            self.code_l = QtWidgets.QLabel("------")
            self.code_l.setObjectName("code")
            self.code_l.setAlignment(Qt.AlignCenter)
            self.code_info = QtWidgets.QLabel("")
            self.code_info.setObjectName("muted")
            self.code_info.setAlignment(Qt.AlignCenter)
            self.qr_l = QtWidgets.QLabel()
            self.qr_l.setAlignment(Qt.AlignCenter)
            self.qr_l.setToolTip("امسح الرمز أو انسخ رابط الربط المباشر")
            self.qr_l.setVisible(False)
            self._last_qr_uri = ""
            cp_pair = QtWidgets.QPushButton("نسخ رابط الربط (QR)")
            cp_pair.setObjectName("ghost")
            cp_pair.setCursor(Qt.PointingHandCursor)
            cp_pair.clicked.connect(self.copy_pair_uri)
            cl.addWidget(a)
            cl.addWidget(self.code_l)
            cl.addWidget(self.qr_l)
            cl.addWidget(cp_pair, 0, Qt.AlignHCenter)
            cl.addWidget(self.code_info)
            v.addWidget(self.code_card)
            self.pad_card = QtWidgets.QFrame()
            self.pad_card.setObjectName("card")
            pcl = QtWidgets.QVBoxLayout(self.pad_card)
            pcl.setContentsMargins(14, 10, 14, 10)
            pcl.setSpacing(10)
            self.pad_l = QtWidgets.QLabel("دراع A2R PAD: مستني طلب ربط من الموبايل — افتح التطبيق وهو على نفس الواي فاي وهيطلب لوحده.")
            self.pad_l.setWordWrap(True)
            self.pad_l.setStyleSheet("font-size:13px; font-weight:700;")
            pcl.addWidget(self.pad_l)
            prow = QtWidgets.QHBoxLayout()
            self.pad_rej = QtWidgets.QPushButton("رفض")
            self.pad_rej.setObjectName("danger")
            self.pad_rej.setCursor(Qt.PointingHandCursor)
            self.pad_rej.clicked.connect(lambda: self.pad_decide(False))
            self.pad_acc = QtWidgets.QPushButton("قبول الربط")
            self.pad_acc.setObjectName("gold")
            self.pad_acc.setCursor(Qt.PointingHandCursor)
            self.pad_acc.clicked.connect(lambda: self.pad_decide(True))
            prow.addWidget(self.pad_rej, 1)
            prow.addWidget(self.pad_acc, 1)
            pcl.addLayout(prow)
            self.pad_rej.setVisible(False)
            self.pad_acc.setVisible(False)
            vr = QtWidgets.QHBoxLayout()
            self.vg_l = QtWidgets.QLabel("")
            self.vg_l.setObjectName("muted")
            vr.addWidget(self.vg_l, 1)
            self.vg_b = QtWidgets.QPushButton("ثبّت تعريف الدراع")
            self.vg_b.setObjectName("ghost")
            self.vg_b.setCursor(Qt.PointingHandCursor)
            self.vg_b.clicked.connect(self.install_vigem)
            vr.addWidget(self.vg_b)
            pcl.addLayout(vr)
            v.addWidget(self.pad_card)
            row = QtWidgets.QHBoxLayout()
            h = QtWidgets.QLabel("الموبايلات المربوطة")
            h.setObjectName("h2")
            row.addWidget(h)
            row.addStretch(1)
            self.new_b = QtWidgets.QPushButton("اربط موبايل جديد")
            self.new_b.setObjectName("ghost")
            self.new_b.setCursor(Qt.PointingHandCursor)
            self.new_b.clicked.connect(self.toggle_new)
            row.addWidget(self.new_b)
            self.forget_all_b = QtWidgets.QPushButton("الغي كل الربط")
            self.forget_all_b.setObjectName("danger")
            self.forget_all_b.setCursor(Qt.PointingHandCursor)
            self.forget_all_b.clicked.connect(self.forget_all)
            row.addWidget(self.forget_all_b)
            v.addLayout(row)
            self.phones = QtWidgets.QVBoxLayout()
            self.phones.setSpacing(8)
            v.addLayout(self.phones)
            ip_row = QtWidgets.QHBoxLayout()
            self.ip_l = QtWidgets.QLabel("")
            self.ip_l.setObjectName("muted")
            self.ip_l.setTextInteractionFlags(Qt.TextSelectableByMouse)
            ip_row.addWidget(self.ip_l, 1)
            cp_ip = QtWidgets.QPushButton("نسخ العنوان")
            cp_ip.setObjectName("ghost")
            cp_ip.setCursor(Qt.PointingHandCursor)
            cp_ip.clicked.connect(lambda: (ips := local_ips()) and QtWidgets.QApplication.clipboard().setText(ips[0]))
            ip_row.addWidget(cp_ip)
            v.addLayout(ip_row)
            note = QtWidgets.QLabel("يتم الربط مرة واحدة فقط — بعد ذلك يعثر الهاتف على الكمبيوتر تلقائيًا بمجرد اتصالهما بشبكة الواي فاي المنزلية، "
                                    "حتى بعد إعادة تشغيل الكمبيوتر أو تحديث البرنامج.")
            note.setObjectName("muted")
            note.setWordWrap(True)
            v.addWidget(note)
            v.addStretch(1)
            return w

        def pad_decide(self, yes):
            pa = PadPair.asking()
            if pa:
                PadPair.decide(pa["id"], yes)
            self.refresh(force=True)

        def toggle_new(self):
            p = State.pairing
            if p.tokens and p.now() < p.open_until:
                p.close_new()
            else:
                p.open_new()
            self.refresh(force=True)

        def _rebuild_phones(self):
            while self.phones.count():
                it = self.phones.takeAt(0)
                if it.widget():
                    it.widget().deleteLater()
            toks = dict(State.pairing.tokens)
            now = time.time()
            if not toks:
                lab = QtWidgets.QLabel("لسه مفيش موبايل مربوط.")
                lab.setObjectName("muted")
                self.phones.addWidget(lab)
                return
            for t, name in toks.items():
                f = QtWidgets.QFrame()
                f.setObjectName("card")
                hl = QtWidgets.QHBoxLayout(f)
                hl.setContentsMargins(11, 6, 8, 6)
                ts = State.seen.get(t)
                on = ts is not None and now - ts <= 75
                d = QtWidgets.QLabel("●")
                d.setStyleSheet("color:%s; font-size:16px;" % ("#4CD08A" if on else "#6B7180"))
                hl.addWidget(d)
                n = QtWidgets.QLabel(name)
                n.setStyleSheet("font-size:13px; font-weight:700;")
                hl.addWidget(n)
                st = QtWidgets.QLabel("متصل دلوقتي" if on else ("آخر مرة " + time.strftime("%d/%m %H:%M", time.localtime(ts)) if ts else "مش متصل دلوقتي"))
                st.setObjectName("muted")
                hl.addWidget(st)
                hl.addStretch(1)
                b = QtWidgets.QPushButton("الغي ربطه")
                b.setObjectName("danger")
                b.setCursor(Qt.PointingHandCursor)
                b.clicked.connect(lambda _=False, tok=t, nm=name: self.forget(tok, nm))
                hl.addWidget(b)
                self.phones.addWidget(f)

        def copy_pair_uri(self):
            ips = local_ips()
            if not ips:
                QtWidgets.QMessageBox.information(self, "A2R PC", "مش متصل بشبكة محلية حالياً.")
                return
            uri = pair_uri(ips[0], HTTP_PORT, State.pairing.code)
            QtWidgets.QApplication.clipboard().setText(uri)
            log("اتنسخ رابط الربط المباشر")

        def install_vigem(self):
            if not IS_WIN:
                QtWidgets.QMessageBox.information(self, "A2R PC", "تعريف ViGEmBus لويندوز بس.")
                return
            with Pad._lock:
                Pad._install_tried = False
            threading.Thread(target=Pad._install_driver, daemon=True, name="a2r-vigem-retry").start()
            log("جاري محاولة تثبيت تعريف ViGEmBus…")

        def forget_all(self):
            if not State.pairing.tokens:
                return
            if QtWidgets.QMessageBox.question(self, "A2R PC", "تلغي ربط كل الأجهزة؟ هتحتاج تربطهم تاني بكود جديد.") == QtWidgets.QMessageBox.Yes:
                State.pairing.forget_all()
                save_tokens(State.pairing.tokens)
                log("اتلغى ربط جميع الأجهزة")
                self.refresh(force=True)

        def forget(self, tok, name):
            if QtWidgets.QMessageBox.question(self, "A2R PC", "تلغي ربط «%s»؟ هيحتاج يتربط تاني بكود جديد." % name) == QtWidgets.QMessageBox.Yes:
                State.pairing.forget(tok)
                PadPair.forget_token(tok)
                save_tokens(State.pairing.tokens)
                log("اتلغى ربط " + name)
                self.refresh(force=True)

        # ================= تاب 3: الإعدادات
        def _settings_tab(self):
            w = QtWidgets.QWidget()
            v = QtWidgets.QVBoxLayout(w)
            v.setContentsMargins(0, 0, 0, 0)
            v.setSpacing(8)
            card = QtWidgets.QFrame()
            card.setObjectName("card")
            cl = QtWidgets.QVBoxLayout(card)
            cl.setContentsMargins(14, 10, 14, 10)
            cl.setSpacing(12)
            self.auto = QtWidgets.QCheckBox("يشتغل لوحده مع ويندوز (مستخبي جنب الساعة)")
            self.auto.setChecked(startup_get())
            self.auto.toggled.connect(self.set_auto)
            cl.addWidget(self.auto)
            self.hist_cb = QtWidgets.QCheckBox("مشاركة سجل المتصفح مع شاشة استهلاك الأجهزة (خصوصية)")
            self.hist_cb.setChecked(bool(settings.get("share_browser_history", True)))
            self.hist_cb.toggled.connect(self.set_hist)
            cl.addWidget(self.hist_cb)
            self.awake_cb = QtWidgets.QCheckBox("منع وضع السكون أثناء نقل الملفات")
            self.awake_cb.setChecked(bool(settings.get("keep_awake_transfer", True)))
            self.awake_cb.toggled.connect(self.set_awake)
            cl.addWidget(self.awake_cb)
            ur = QtWidgets.QHBoxLayout()
            self.ver_l = QtWidgets.QLabel("النسخة: v" + VERSION)
            self.ver_l.setObjectName("muted")
            ur.addWidget(self.ver_l, 1)
            chk = QtWidgets.QPushButton("التحقق من وجود تحديث")
            chk.setObjectName("ghost")
            chk.setCursor(Qt.PointingHandCursor)
            chk.setMinimumWidth(125)
            chk.clicked.connect(lambda: threading.Thread(target=Updater.check, daemon=True).start())
            ur.addWidget(chk)
            cl.addLayout(ur)
            fr = QtWidgets.QHBoxLayout()
            self.fw_l = QtWidgets.QLabel("")
            self.fw_l.setWordWrap(True)
            fr.addWidget(self.fw_l, 1)
            self.fw_b = QtWidgets.QPushButton("اسمح في الجدار الناري")
            self.fw_b.setObjectName("ghost")
            self.fw_b.setCursor(Qt.PointingHandCursor)
            self.fw_b.setMinimumWidth(145)
            self.fw_b.clicked.connect(self.fw_do)
            fr.addWidget(self.fw_b)
            cl.addLayout(fr)
            rr = QtWidgets.QHBoxLayout()
            self.recv_l = QtWidgets.QLabel("فولدر اللي جاي من الموبايل:  " + RECV_DIR)
            self.recv_l.setObjectName("muted")
            self.recv_l.setWordWrap(True)
            self.recv_l.setTextInteractionFlags(Qt.TextSelectableByMouse)
            rr.addWidget(self.recv_l, 1)
            ch_dir = QtWidgets.QPushButton("غيّر الفولدر")
            ch_dir.setObjectName("ghost")
            ch_dir.setCursor(Qt.PointingHandCursor)
            ch_dir.clicked.connect(self.choose_recv_dir)
            rr.addWidget(ch_dir)
            ob = QtWidgets.QPushButton("افتح")
            ob.setObjectName("ghost")
            ob.setCursor(Qt.PointingHandCursor)
            ob.setMinimumWidth(90)
            ob.clicked.connect(open_recv)
            rr.addWidget(ob)
            cl.addLayout(rr)
            v.addWidget(card)
            # نقل Link: الأجهزة اللي بتقبل منها على طول (A2R Link)
            tcard = QtWidgets.QFrame()
            tcard.setObjectName("card")
            tl2 = QtWidgets.QVBoxLayout(tcard)
            tl2.setContentsMargins(14, 10, 14, 10)
            th = QtWidgets.QLabel("الأجهزة اللي بتقبل منها على طول")
            th.setObjectName("h2")
            tl2.addWidget(th)
            self.tr_box = QtWidgets.QVBoxLayout()
            tl2.addLayout(self.tr_box)
            tn = QtWidgets.QLabel("مربوطة برقم الجهاز الثابت + سر اتعمل وقت أول قبول — مش بالاسم ولا الـ IP.")
            tn.setObjectName("muted")
            tn.setWordWrap(True)
            tl2.addWidget(tn)
            v.addWidget(tcard)
            self._tr_changed = -1
            lbox = QtWidgets.QFrame()
            lbox.setObjectName("logbox")
            lb_l = QtWidgets.QVBoxLayout(lbox)
            lb_l.setContentsMargins(11, 8, 11, 8)
            lb_l.setSpacing(6)
            self.log_view = QtWidgets.QPlainTextEdit()
            self.log_view.setObjectName("logview")
            self.log_view.setReadOnly(True)
            self.log_view.setMinimumHeight(100)
            self.log_view.setMaximumHeight(160)
            self.log_view.setPlainText("\n".join(State.log_lines[-200:]) or "جاهز")
            self.log_l = QtWidgets.QLabel("جاهز")
            self.log_l.setObjectName("muted")
            self.log_l.setWordWrap(True)
            lb_l.addWidget(self.log_l)
            lb_l.addWidget(self.log_view)
            lrow = QtWidgets.QHBoxLayout()
            ll = QtWidgets.QLabel("ملف اللوج (من غير أسرار): " + LOG_FILE)
            ll.setObjectName("muted")
            ll.setWordWrap(True)
            ll.setTextInteractionFlags(Qt.TextSelectableByMouse)
            lrow.addWidget(ll, 1)
            lc_b = QtWidgets.QPushButton("نسخ")
            lc_b.setObjectName("ghost")
            lc_b.setCursor(Qt.PointingHandCursor)
            lc_b.clicked.connect(lambda: QtWidgets.QApplication.clipboard().setText(self.log_view.toPlainText()))
            lrow.addWidget(lc_b)
            lx_b = QtWidgets.QPushButton("امسح")
            lx_b.setObjectName("ghost")
            lx_b.setCursor(Qt.PointingHandCursor)
            lx_b.clicked.connect(lambda: (State.log_lines.clear(), self.log_view.clear(), self.log_l.setText("تم مسح العرض")))
            lrow.addWidget(lx_b)
            lob = QtWidgets.QPushButton("افتح اللوج")
            lob.setObjectName("ghost")
            lob.setCursor(Qt.PointingHandCursor)
            lob.setMinimumWidth(110)
            lob.clicked.connect(lambda: (log("اتفتح ملف اللوج من الشباك"), _open_path(LOG_FILE)))
            lrow.addWidget(lob)
            lb_l.addLayout(lrow)
            v.addWidget(lbox)
            v.addStretch(1)
            q = QtWidgets.QPushButton("اقفل البرنامج خالص")
            q.setObjectName("danger")
            q.setCursor(Qt.PointingHandCursor)
            q.clicked.connect(self.ask_quit)
            v.addWidget(q, 0, Qt.AlignLeft)
            n = QtWidgets.QLabel("قفل الشباك (X) بيخبيه بس — البرنامج يفضل شغال جنب الساعة والموبايل يقدر يوصله.")
            n.setObjectName("muted")
            n.setWordWrap(True)
            v.addWidget(n)
            self.fw_refresh()
            return w

        def set_hist(self, on):
            settings["share_browser_history"] = bool(on)
            save_settings(settings)
            log("تم تفعيل مشاركة سجل المتصفح" if on else "تم إيقاف مشاركة سجل المتصفح")

        def set_awake(self, on):
            settings["keep_awake_transfer"] = bool(on)
            save_settings(settings)
            if not on:
                prevent_sleep(False)
            log("تم تفعيل منع السكون أثناء النقل" if on else "تم إيقاف منع السكون أثناء النقل")

        def choose_recv_dir(self):
            d = QtWidgets.QFileDialog.getExistingDirectory(self, "اختار فولدر استقبال الملفات", RECV_DIR)
            if d and set_recv_dir(d):
                settings["recv_dir"] = RECV_DIR
                save_settings(settings)
                self.recv_l.setText("فولدر اللي جاي من الموبايل:  " + RECV_DIR)
                log("اتغيّر فولدر الاستقبال إلى: " + RECV_DIR)

        def set_auto(self, on):
            try:
                startup_set(on)
                log("هيشتغل لوحده مع ويندوز ✓" if on else "مش هيشتغل مع ويندوز")
            except Exception as e:
                log("مقدرتش أغيّر التشغيل مع ويندوز: %s" % e)
                self.auto.blockSignals(True)
                self.auto.setChecked(startup_get())
                self.auto.blockSignals(False)

        def fw_refresh(self):
            if not IS_WIN:
                self.fw_l.setText("الجدار الناري: (ويندوز بس)")
                self.fw_b.setEnabled(False)
                return
            ok = firewall_ok()
            if ok:
                self.fw_l.setText("الجدار الناري: مسموح للموبايل يوصل ✓")
                self.fw_l.setStyleSheet("color:#5BD38E;")
                self.fw_b.setText("ظبّطه تاني")
            else:
                self.fw_l.setText("لو الموبايل مش لاقي الكمبيوتر: غالبًا الجدار الناري مانعه — دوس الزرار ووافق (للبرنامج ده بس ومن شبكة البيت بس).")
                self.fw_l.setStyleSheet("color:#A8AEBB;")
                self.fw_b.setText("اسمح في الجدار الناري")

        def fw_do(self):
            if firewall_allow():
                log("اتطلبت صلاحية الجدار الناري — وافق على رسالة ويندوز")
                QtCore.QTimer.singleShot(4000, self.fw_refresh)
                QtCore.QTimer.singleShot(12000, self.fw_refresh)
            else:
                log("الجدار الناري: اتلغت أو ويندوز رفض")

        def ask_quit(self):
            if QtWidgets.QMessageBox.question(self, "A2R PC", "تقفل البرنامج؟ الموبايل مش هيقدر يوصل للكمبيوتر لحد ما تفتحه تاني.") == QtWidgets.QMessageBox.Yes:
                self.really_quit()

        def really_quit(self):
            self.quitting = True
            tray.hide()
            QtWidgets.QApplication.quit()

        def closeEvent(self, e):
            if self.quitting:
                e.accept()
                return
            e.ignore()
            self.hide()
            if not self.told:
                self.told = True
                tray.showMessage("A2R PC", "البرنامج لسه شغال جنب الساعة. علشان تقفله خالص: كليك يمين على الأيقونة.", icon, 4000)

        def show_front(self):
            self.showNormal()
            self.raise_()
            self.activateWindow()

        # ================= تحديث كل شوية
        def refresh(self, force=False):
            p = State.pairing
            now = time.time()
            on = online_phones(p.tokens, State.seen, now)
            if on:
                self.dot.setStyleSheet("color:#4CD08A; font-size:14px;")
                self.pill_t.setText("متصل بـ " + "، ".join(on[:2]))
            elif p.tokens:
                self.dot.setStyleSheet("color:#E8B23E; font-size:14px;")
                self.pill_t.setText("مستني الموبايل على واي فاي البيت")
            else:
                self.dot.setStyleSheet("color:#6B7180; font-size:14px;")
                self.pill_t.setText("مفيش موبايل مربوط")
            # الكود: بيظهر بس لو مفيش ولا موبايل، أو دوست «اربط موبايل جديد»
            opened = p.is_open()
            self.code_card.setVisible(opened)
            if opened:
                if p.locked():
                    self.code_l.setText("------")
                    self.code_info.setText("محاولات غلط كتير — استنى %d ثانية" % int(p.locked_until - now + 1))
                else:
                    self.code_l.setText(p.code[:3] + " " + p.code[3:])
                    self.code_info.setText(("الكود بيقفل لوحده بعد %d دقيقة أو أول ما موبايل يتربط" % max(1, int((p.open_until - now) / 60) + 1))
                                           if p.tokens else "بعد أول ربط الكود ده مش هيظهر تاني")
                    ips0 = local_ips()
                    uri = pair_uri(ips0[0], HTTP_PORT, p.code) if ips0 else ""
                    if uri and uri != self._last_qr_uri:
                        self._last_qr_uri = uri
                        pm = make_qr_pixmap(QtGui, QtCore, uri, module_px=4, margin=2)
                        if pm:
                            self.qr_l.setPixmap(pm)
                            self.qr_l.setVisible(True)
                    elif not uri:
                        self.qr_l.setVisible(False)
            self.new_b.setText("اقفل الكود" if (p.tokens and opened) else "اربط موبايل جديد")
            self.new_b.setVisible(bool(p.tokens))
            self.forget_all_b.setVisible(bool(p.tokens))
            vg_ok = vigem_installed() if IS_WIN else False
            self.vg_l.setText("تعريف الدراع (ViGEmBus): " + ("متثبت ✓" if vg_ok else ("مش متثبت — اضغط لتثبيته" if IS_WIN else "(ويندوز بس)")))
            self.vg_l.setStyleSheet("color:#5BD38E;" if vg_ok else "color:#F0C35A;")
            self.vg_b.setVisible(IS_WIN)
            self.vg_b.setText("أعد التثبيت" if vg_ok else "ثبّت تعريف الدراع")
            pa = PadPair.asking()
            if pa:
                extra = PadPair.asking_count() - 1
                self.pad_l.setText("طلب ربط دراع من «%s» — دوس «قبول الربط» مرة واحدة وبعدها هيتربط لوحده." % pa["name"]
                                   + (" وفيه %d طلب تاني مستني بعده." % extra if extra > 0 else ""))
                self.pad_rej.setVisible(True)
                self.pad_acc.setVisible(True)
            else:
                self.pad_l.setText("دراع A2R PAD: مستني طلب ربط من الموبايل — افتح التطبيق وهو على نفس الواي فاي وهيطلب لوحده.")
                self.pad_rej.setVisible(False)
                self.pad_acc.setVisible(False)
            self.ip_l.setText("عنوان الكمبيوتر: " + ("  •  ".join(local_ips()) or "مش متصل بشبكة"))
            sig = (tuple(sorted(p.tokens.items())), tuple(sorted((t, int(now - s) <= 75) for t, s in State.seen.items())))
            if force or sig != self._last_tokens:
                self._last_tokens = sig
                self._rebuild_phones()
                cur = self.target.currentData()
                self.target.blockSignals(True)
                self.target.clear()
                self.target.addItem("ابعت لـ: كل الموبايلات" if len(p.tokens) > 1 else "ابعت للموبايل", "*")
                if len(p.tokens) > 1:
                    for t, n in p.tokens.items():
                        self.target.addItem("ابعت لـ: " + n, t)
                i = self.target.findData(cur)
                self.target.setCurrentIndex(i if i >= 0 else 0)
                self.target.blockSignals(False)
            self.pf_poll()
            self.x2_status()
            self.inbox_status()
            self.upd_status()
            if X2.changed != self._tr_changed:
                self._tr_changed = X2.changed
                self.x2_trust_rebuild()
            if force or State.outbox.changed != self._last_changed:
                self._last_changed = State.outbox.changed
                items = State.outbox.snapshot()[:3]
                self.empty.setVisible(not items)
                self.tiles_box.setVisible(bool(items))
                for i, tile in enumerate(self.tiles):
                    if i < len(items):
                        tile.show_item(items[i])
                        tile.setVisible(True)
                    else:
                        tile.setVisible(False)

    app = QtWidgets.QApplication.instance()
    app.setLayoutDirection(Qt.RightToLeft)
    app.setStyleSheet(QSS)
    app.setWindowIcon(icon)
    app.setQuitOnLastWindowClosed(False)
    tray = QtWidgets.QSystemTrayIcon(icon)
    win = Win()
    tray.setToolTip("A2R PC — شغال")
    menu = QtWidgets.QMenu()
    tray_st = menu.addAction("الحالة: جاهز")
    tray_st.setEnabled(False)
    menu.addSeparator()
    menu.addAction("افتح الشباك", win.show_front)
    menu.addAction("ابعت ملف للموبايل…", lambda: (win.show_front(), win.pick()))
    menu.addAction("ابعت لموبايل عليه A2R Link…", lambda: (win.show_front(), win.x2_pick()))
    menu.addAction("ابعت الحافظة للموبايل", win.push_clipboard)
    menu.addAction("افتح فولدر اللي جاي", open_recv)
    menu.addAction("اربط موبايل جديد", lambda: (State.pairing.open_new(), win.group.button(1).click(), win.show_front(), win.refresh(force=True)))
    menu.addSeparator()
    menu.addAction("اقفل البرنامج خالص", win.really_quit)
    tray.setContextMenu(menu)
    tray.activated.connect(lambda r: win.show_front() if r in (QtWidgets.QSystemTrayIcon.Trigger, QtWidgets.QSystemTrayIcon.DoubleClick) else None)
    if QtWidgets.QSystemTrayIcon.isSystemTrayAvailable():
        tray.show()
    if first_run_autostart(settings):
        save_settings(settings)
        win.auto.blockSignals(True)
        win.auto.setChecked(startup_get() or not IS_WIN)
        win.auto.blockSignals(False)

    def tick():
        try:
            got_ev = False
            while True:
                m = State.events.get_nowait()
                win.log_l.setText(m)
                got_ev = True
            
        except queue.Empty:
            pass
        if got_ev:
            win.log_view.setPlainText("\n".join(State.log_lines[-200:]))
            sb = win.log_view.verticalScrollBar()
            sb.setValue(sb.maximum())
        try:
            while True:
                title, body = State.toasts.get_nowait()
                if tray.isVisible():
                    tray.showMessage(title, body, icon, 4000)
        except queue.Empty:
            pass
        if State.show_req:
            State.show_req = False
            win.show_front()
        # نقل Link: طلب نقل ملفات من A2R Link → شباك قبول/رفض فوق كل الشبابيك
        try:
            while True:
                X2.asks.get_nowait()
        except queue.Empty:
            pass
        a = X2.recv.asking() if X2.recv else None
        if a and (win._x2_ask is None or win._x2_ask.o is not a):
            d = AskDlg(a)
            win._x2_ask = d
            d.finished.connect(lambda _=0, dd=d: setattr(win, "_x2_ask", None) if win._x2_ask is dd else None)
            d.show()
            d.raise_()
            d.activateWindow()
        # ربط الدراع: طلب A2R PAD → شباك موافقة مرة واحدة فيه اسم الموبايل
        try:
            while True:
                PadPair.asks.get_nowait()
        except queue.Empty:
            pass
        pa = PadPair.asking()
        if pa and (win._pad_ask is None or win._pad_ask.p["id"] != pa["id"]):
            win.group.button(1).setChecked(True)
            win.stack.setCurrentIndex(1)  # تاب الربط قدام، زرار القبول باين
            win.show_front()
            d = PadAskDlg(pa)
            win._pad_ask = d
            win._pad_raise_at = time.time()
            d.finished.connect(lambda _=0, dd=d: setattr(win, "_pad_ask", None) if win._pad_ask is dd else None)
            d.show()
            d.raise_()
            d.activateWindow()
        elif pa and win._pad_ask is not None and time.time() - getattr(win, "_pad_raise_at", 0) > 15:
            win._pad_raise_at = time.time()  # يفضل ظاهر فوق كل شويه لحد القرار
            if not win._pad_ask.isVisible():
                win._pad_ask.show()
            win._pad_ask.raise_()
        win.refresh()
        act = next((x for x in inbox().snapshot() if x["state"] == "receiving"), None)
        x2act = next((o for o in (X2.recv.snapshot() if X2.recv else []) if o.state == "accepted" and o.start_at), None)
        x2_tx = any(j.active() for j in X2.jobs)
        busy_tx = bool(act or x2act or x2_tx or win.pf_dl is not None)
        prevent_sleep(busy_tx and bool(settings.get("keep_awake_transfer", True)))
        if act:
            pct_t = int(act["got"] * 100 / max(1, act["size"]))
            tray.setToolTip("A2R PC — بيستلم %s: %d%%" % (act["name"], pct_t))
            tray_st.setText("بيستلم: %d%%" % pct_t)
        elif x2act:
            cur = next((f.n for f in x2act.files if not f.done), "")
            pct_t = int(x2act.got() * 100 / max(1, x2act.total))
            tray.setToolTip("A2R PC — بيستقبل %s: %d%%" % (cur, pct_t))
            tray_st.setText("بيستقبل: %d%%" % pct_t)
        elif win.pf_dl is not None:
            tray.setToolTip("A2R PC — بينسخ من التلفون…")
            tray_st.setText("بينسخ من التلفون…")
        else:
            u = Updater.snapshot()
            tray.setToolTip("A2R PC — يتوفر تحديث جديد v%s" % u["avail"]["version"] if u["avail"] else "A2R PC — يعمل")
            tray_st.setText("الحالة: متصل/جاهز (%d جهاز)" % len(State.pairing.tokens))

    timer = QtCore.QTimer()
    timer.timeout.connect(tick)
    timer.start(700)
    win._timer = timer
    win._tray = tray
    if not (start_hidden and QtWidgets.QSystemTrayIcon.isSystemTrayAvailable()):
        win.show()
    return win


def open_recv():
    os.makedirs(RECV_DIR, exist_ok=True)
    if IS_WIN:
        os.startfile(RECV_DIR)


def single_instance():
    s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    try:
        s.bind(("0.0.0.0", HTTP_PORT))
        s.close()
        return True
    except OSError:
        return False


def start_services():
    saved_dir = load_settings().get("recv_dir")
    if saved_dir:
        set_recv_dir(saved_dir)
    State.pairing = Pairing(load_tokens())
    State.outbox = Outbox(OUTBOX_FILE)
    srv = ThreadingHTTPServer(("0.0.0.0", HTTP_PORT), Handler)
    srv.daemon_threads = True
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    threading.Thread(target=udp_loop, daemon=True).start()
    threading.Thread(target=Usage.loop, daemon=True, name="a2r-usage").start()
    X2.start()
    Pad.start()
    return srv


def main():
    if "--smoke-test" in sys.argv:
        # اختبار تشغيل البناء في CI: التأكد إن الـexe بيفتح ومكتباته بتتحمّل، من غير شباك ولا خدمات
        from PySide6 import QtWidgets  # noqa: F401
        print("A2R-PC smoke ok v" + VERSION)
        return
    from PySide6 import QtCore, QtGui, QtWidgets

    if IS_WIN:
        try:  # الأيقونة الصح في شريط المهام (مش أيقونة بايثون)
            ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID("A2R.PC")
        except Exception:
            pass
    app = QtWidgets.QApplication(sys.argv)
    app.setLayoutDirection(QtCore.Qt.RightToLeft)
    if not single_instance():
        # شغال بالفعل (يمكن مستخبي جنب الساعة) — نقوله يظهر الشباك
        try:
            u = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            u.sendto(SHOW_MAGIC, ("127.0.0.1", UDP_PORT))
            u.close()
        except Exception:
            pass
        if "--tray" not in sys.argv:
            QtWidgets.QMessageBox.information(None, "A2R PC", "البرنامج شغال بالفعل — شباكه هيظهر (أو دوّر على أيقونته جنب الساعة).\n"
                                                              "لو مظهرش: البورت 47800 مستخدم من برنامج تاني.")
        return
    log("A2R PC فتح v%s — اللوج في %s" % (VERSION, LOG_FILE))
    srv = start_services()
    if IS_WIN:
        # قاعدة الجدار الناري مربوطة بمسار الـexe — لو البرنامج اتنقل لمجلد
        # جديد (زي فك الضغط) القاعدة القديمة بتشاور على مكان فاضي وويندوز
        # يمنع الوصول من غير ما يبان. نسجل الحالة من أول فتح.
        threading.Thread(target=lambda: log(
            "الجدار الناري: مسموح للموبايل يوصل ✓" if firewall_ok()
            else "الجدار الناري: القاعدة مش على مسار البرنامج الحالي — دوس «اسمح في الجدار الناري» من الإعدادات ووافق"),
            daemon=True).start()
    update_mark_started()
    Updater.start()
    win = build_ui(QtWidgets, QtGui, QtCore, start_hidden="--tray" in sys.argv)
    app.exec()
    del win
    srv.shutdown()


if __name__ == "__main__":
    main()
