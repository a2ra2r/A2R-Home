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

مكتبات: stdlib + mss + Pillow + PySide6 (كلهم بيتجمعوا جوه الـ exe).
"""
import io
import ipaddress
import json
import os
import queue
import re
import secrets
import socket
import subprocess
import sys
import threading
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, urlparse, quote

VERSION = "2.0"
HTTP_PORT = 47800
UDP_PORT = 47801
IS_WIN = sys.platform == "win32"
MAX_UPLOAD = 4 * 1024 * 1024 * 1024  # 4 جيجا

# ---------------------------------------------------------------- منطق صافي (عليه اختبارات)


def is_lan(ip):
    """بنقبل بس الشبكة الداخلية + الجهاز نفسه."""
    try:
        a = ipaddress.ip_address(ip.split("%")[0])
        if a.version == 6 and a.ipv4_mapped:
            a = a.ipv4_mapped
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
    return name[:180]


def unique_path(folder, name):
    """لو الاسم موجود: name (1).ext ، name (2).ext ..."""
    p = os.path.join(folder, name)
    if not os.path.exists(p):
        return p
    stem, ext = os.path.splitext(name)
    i = 1
    while True:
        p = os.path.join(folder, "%s (%d)%s" % (stem, i, ext))
        if not os.path.exists(p):
            return p
        i += 1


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


DISCOVER_MAGIC = b"A2R-PC?"
SHOW_MAGIC = b"A2R-PC-SHOW"


def discovery_reply(name, port=HTTP_PORT):
    return json.dumps({"a2r": "pc", "name": name, "port": port, "v": VERSION}).encode("utf-8")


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
    out = []
    try:
        with os.scandir(path) as it:
            for e in it:
                if e.name.startswith(".") or e.name.lower() in ("desktop.ini", "ntuser.dat"):
                    continue
                try:
                    st = e.stat()
                    out.append({"n": e.name, "d": e.is_dir(), "s": 0 if e.is_dir() else st.st_size, "m": int(st.st_mtime)})
                except OSError:
                    pass
    except OSError:
        pass
    out.sort(key=lambda x: (not x["d"], x["n"].lower()))
    return out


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
        from PIL import Image, ImageDraw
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
        img = Image.frombuffer("RGB", raw.size, raw.bgra, "raw", "BGRX", 0, 1)
        width = max(320, min(int(width), img.width))
        if width < img.width:
            img = img.resize((width, max(1, int(img.height * width / img.width))), Image.BILINEAR, reducing_gap=2.0)
        if draw_cursor and inside_:
            sx = img.width / float(raw.size[0])
            px, py = cx * sx, cy * sx
            d = ImageDraw.Draw(img)
            r = max(5, img.width // 200)
            d.polygon([(px, py), (px, py + 3 * r), (px + 2 * r, py + 2 * r)], fill=(255, 255, 255), outline=(0, 0, 0))
        b = io.BytesIO()
        img.save(b, "JPEG", quality=max(20, min(95, int(quality))))
        return b.getvalue(), mon["w"], mon["h"], img.width, img.height, key, cur, mon["i"]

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


def load_tokens():
    try:
        with open(TOKENS_FILE, "r", encoding="utf-8") as f:
            d = json.load(f)
            return d if isinstance(d, dict) else {}
    except Exception:
        return {}


def save_tokens(t):
    try:
        os.makedirs(APP_DIR, exist_ok=True)
        tmp = TOKENS_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(t, f)
        os.replace(tmp, TOKENS_FILE)
    except Exception:
        pass


class State:
    pairing = None
    events = queue.Queue()  # رسايل للشباك
    shutdown_at = None  # وقت الإطفاء المتجدول (epoch)
    show_req = False
    opened = []  # للاختبارات
    outbox = None  # v2.0: الصادر للموبايل
    seen = {}  # token -> آخر مرة الموبايل كلّم الكمبيوتر (للنقطة الخضرا)
    toasts = queue.Queue()  # (عنوان، نص) لرسايل جنب الساعة


def log(msg):
    State.events.put(time.strftime("%H:%M:%S ") + msg)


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

    def retry(self, iid):
        with self.cond:
            it = self._get(iid)
            if it and it["state"] in ("failed", "cancelled") and it.get("path") and os.path.exists(it["path"]):
                st = os.stat(it["path"])
                it.update(state="queued", err="", sent=0, got=[], size=st.st_size, mtime=int(st.st_mtime))
                self._touch()
                return True
            return False

    def clear_finished(self):
        with self.cond:
            keep = []
            for x in self.items:
                if x["state"] in OPEN_STATES + ("preparing",):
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


class Handler(BaseHTTPRequestHandler):
    server_version = "A2R-PC/" + VERSION
    protocol_version = "HTTP/1.1"

    def log_message(self, fmt, *args):
        pass

    def _json(self, code, obj):
        b = json.dumps(obj, ensure_ascii=False).encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(b)))
        self.send_header("Cache-Control", "no-store")
        if code >= 400:
            # ممكن جسم الطلب لسه متقراش (رفض بدري) — نقفل الاتصال علشان باقيه ميتقريش كأنه طلب جديد
            self.send_header("Connection", "close")
            self.close_connection = True
        self.end_headers()
        self.wfile.write(b)

    def _body(self, limit=1 << 20):
        n = int(self.headers.get("Content-Length") or 0)
        if n > limit:
            raise ValueError("too big")
        return self.rfile.read(n) if n else b""

    def _guard(self):
        if not is_lan(self.client_address[0]):
            self._json(403, {"error": "not_lan"})
            return False
        if self.path.startswith("/pair") or self.path.startswith("/hello"):
            return True
        tok = self.headers.get("X-A2R-Token", "")
        if not State.pairing.ok(tok):
            self._json(401, {"error": "need_pair"})
            return False
        State.seen[tok] = time.time()
        dev = self.headers.get("X-A2R-Device", "")
        if dev and State.pairing.rename(tok, dev):
            save_tokens(State.pairing.tokens)
        return True

    def _tok(self):
        return self.headers.get("X-A2R-Token", "")

    def do_GET(self):
        if not self._guard():
            return
        u = urlparse(self.path)
        q = {k: v[0] for k, v in parse_qs(u.query).items()}
        try:
            if u.path == "/hello":
                return self._json(200, {"a2r": "pc", "name": socket.gethostname(), "v": VERSION})
            if u.path == "/info":
                x0, y0, w, h = screen_rect()
                return self._json(200, {"name": socket.gethostname(), "w": w, "h": h, "v": VERSION, "recv": RECV_DIR, "home": HOME, "macs": pc_macs(),
                                        "mons": GRAB.monitors(), "admin": SELF_ADMIN})
            if u.path == "/sysinfo":
                return self._json(200, sysinfo())
            if u.path == "/usage":
                days = int(q["days"]) if q.get("days", "").isdigit() else 31
                since = int(q["since"]) if q.get("since", "").isdigit() else 0
                return self._json(200, Usage.report(max(1, min(days, USAGE_KEEP_DAYS)), since))
            if u.path == "/clip":
                return self._json(200, {"text": clip_get()})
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
                p = q.get("path") or RECV_DIR
                os.makedirs(RECV_DIR, exist_ok=True)
                if not (inside(HOME, p) or inside(RECV_DIR, p)):
                    return self._json(403, {"error": "outside_home"})
                parent = os.path.dirname(os.path.realpath(p))
                return self._json(200, {"path": os.path.realpath(p), "up": parent if inside(HOME, parent) and parent != os.path.realpath(p) else None, "items": list_dir(p)})
            if u.path == "/file":
                p = q.get("path", "")
                if not (inside(HOME, p) or inside(RECV_DIR, p)) or not os.path.isfile(p):
                    return self._json(404, {"error": "not_found"})
                size = os.path.getsize(p)
                self.send_response(200)
                self.send_header("Content-Type", "application/octet-stream")
                self.send_header("Content-Length", str(size))
                self.send_header("Content-Disposition", "attachment; filename*=UTF-8''" + quote(os.path.basename(p)))
                self.end_headers()
                with open(p, "rb") as f:
                    while True:
                        b = f.read(256 * 1024)
                        if not b:
                            break
                        self.wfile.write(b)
                log("اتبعت للموبايل: " + os.path.basename(p))
                return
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
        if not self._guard():
            return
        u = urlparse(self.path)
        q = {k: v[0] for k, v in parse_qs(u.query).items()}
        try:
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
                n = int(self.headers.get("Content-Length") or 0)
                if n <= 0 or n > MAX_UPLOAD:
                    return self._json(400, {"error": "bad_size"})
                os.makedirs(RECV_DIR, exist_ok=True)
                dst = unique_path(RECV_DIR, safe_name(q.get("name", "file")))
                part = dst + ".part"
                left = n
                with open(part, "wb") as f:
                    while left > 0:
                        b = self.rfile.read(min(256 * 1024, left))
                        if not b:
                            break
                        f.write(b)
                        left -= len(b)
                if left:
                    os.remove(part)
                    return self._json(400, {"error": "incomplete"})
                os.replace(part, dst)
                log("وصل من الموبايل: " + os.path.basename(dst))
                State.toasts.put(("وصل من الموبايل", os.path.basename(dst)))
                return self._json(200, {"ok": True, "path": dst})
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


def usage_report(st, days, sites, now_ms, name):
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
    return {"a2r": "pc", "v": VERSION, "id": "pc-" + re.sub(r"[^a-z0-9]", "", name.lower())[:20], "name": name,
            "model": "Windows", "now": now_ms, "kind": "pc",
            "perm": {"usage": True, "access": True, "history": bool(sites is not None)},
            "days": darr, "apps": [], "adapters": adapters, "dns": dns, "sites": sites or []}


class Usage:
    lock = threading.Lock()
    file = None
    st = None
    last_err = ""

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
    def sample(cls):
        if not IS_WIN:
            return
        try:
            r = subprocess.run(["powershell", "-NoProfile", "-NonInteractive", "-ExecutionPolicy", "Bypass", "-Command", PS_USAGE],
                               capture_output=True, timeout=60, creationflags=0x08000000)
            ads, hosts = parse_ps_usage(decode_console(r.stdout))
            if not ads and not hosts:
                cls.last_err = "powershell: no data"
                return
            with cls.lock:
                usage_apply(cls.st, ads, hosts, time.time())
                cls.save()
            cls.last_err = ""
        except Exception as e:
            cls.last_err = str(e)[:200]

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
        sites = []
        la = os.environ.get("LOCALAPPDATA") or ""
        ok = False
        floor = int(time.time() * 1000) - min(days, USAGE_KEEP_DAYS) * 86400000
        for b, prof, path in browser_profiles(la) if la else []:
            ok = True
            sites += history_sites(read_history(path, max(since_ms, floor)), b if prof == "Default" else "%s (%s)" % (b, prof))
        sites.sort(key=lambda s: s["t"])
        with cls.lock:
            st = json.loads(json.dumps(cls.st))
        return usage_report(st, days, sites[-6000:] if ok else None, int(time.time() * 1000), socket.gethostname())


# ---------------------------------------------------------------- الجدار الناري + التشغيل مع ويندوز (v1.3)
FW_RULE = "A2R PC"
RUN_KEY = r"Software\Microsoft\Windows\CurrentVersion\Run"
RUN_NAME = "A2R PC"


def exe_path():
    return sys.executable if getattr(sys, "frozen", False) else os.path.abspath(sys.argv[0])


def firewall_cmd(exe):
    """أمر واحد (cmd /c) بيمسح قواعد A2R القديمة ويضيف قاعدتين للبرنامج ده بس وللشبكة الداخلية بس
    (remoteip=localsubnet) — TCP 47800 و UDP 47801. بيشتغل في أي نوع شبكة (Private/Public)."""
    q = '"%s"' % exe
    parts = ['netsh advfirewall firewall delete rule name="%s"' % FW_RULE]
    for proto, port in (("TCP", HTTP_PORT), ("UDP", UDP_PORT)):
        parts.append('netsh advfirewall firewall add rule name="%s" dir=in action=allow program=%s protocol=%s localport=%d '
                     'remoteip=localsubnet profile=any enable=yes' % (FW_RULE, q, proto, port))
    return " & ".join(parts)


def firewall_ok():
    if not IS_WIN:
        return None
    try:
        r = subprocess.run(["netsh", "advfirewall", "firewall", "show", "rule", "name=" + FW_RULE], capture_output=True,
                           timeout=10, creationflags=0x08000000)
        return r.returncode == 0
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
    if st == "queued":
        if it.get("sent"):
            return "اتقطع — هيكمل لوحده %d%%" % int(100 * it["sent"] / max(1, it["size"])), "muted"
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
QLabel#title { font-size: 22px; font-weight: 800; }
QLabel#sub { color: #A8AEBB; font-size: 12px; }
QLabel#muted { color: #A8AEBB; }
QLabel#h2 { color: #C9CED8; font-size: 14px; font-weight: 700; }
QLabel#code { color: #E8B23E; font-size: 40px; font-weight: 800; letter-spacing: 6px; font-family: 'Consolas', 'DejaVu Sans Mono'; }
QFrame#pill { background: #1E222C; border: 1px solid #333846; border-radius: 19px; }
QFrame#tabs { background: #1E222C; border: 1px solid #2C313C; border-radius: 16px; }
QPushButton#tab { background: transparent; border: 1px solid transparent; border-radius: 12px; padding: 9px; font-size: 15px; color: #B9BFCB; }
QPushButton#tab:checked { background: rgba(232,178,62,0.16); border: 1px solid rgba(232,178,62,0.75); color: #F0C35A; font-weight: 800; }
QPushButton#tab:hover:!checked { background: rgba(255,255,255,0.04); }
QPushButton#gold { background: qlineargradient(x1:0, y1:0, x2:0, y2:1, stop:0 #F4C556, stop:1 #E0A632); color: #1A1405; border: none;
  border-radius: 14px; padding: 11px 26px; font-size: 16px; font-weight: 800; }
QPushButton#gold:hover { background: #F6CD67; }
QPushButton#ghost { background: #1E222C; border: 1px solid #3A4050; border-radius: 12px; padding: 8px 16px; font-size: 13px; }
QPushButton#ghost:hover { border-color: #E8B23E; }
QPushButton#link { background: transparent; border: none; color: #F0C35A; font-weight: 700; font-size: 13px; }
QPushButton#danger { background: transparent; border: 1px solid #7A3B34; color: #FF8A7A; border-radius: 12px; padding: 8px 16px; }
QPushButton#x { background: transparent; border: none; color: #8A90A0; font-size: 14px; padding: 2px 6px; }
QPushButton#x:hover { color: #FF8A7A; }
QComboBox { background: #1A1D26; border: 1px solid #3A4050; border-radius: 14px; padding: 9px 14px; font-size: 14px; min-width: 190px; }
QComboBox::drop-down { border: none; width: 22px; }
QComboBox QAbstractItemView { background: #1E222C; border: 1px solid #3A4050; selection-background-color: rgba(232,178,62,0.25); }
QFrame#tile { background: #1E222C; border: 1px solid #2E3340; border-radius: 16px; }
QFrame#card { background: #1E222C; border: 1px solid #2E3340; border-radius: 16px; }
QLabel#badge { background: #3A3222; color: #F0C35A; border-radius: 10px; font-weight: 800; font-size: 12px; padding: 0 4px; }
QProgressBar { background: #2C313C; border: none; border-radius: 3px; max-height: 6px; min-height: 6px; }
QProgressBar::chunk { background: #E8B23E; border-radius: 3px; }
QCheckBox { font-size: 14px; spacing: 10px; }
QCheckBox::indicator { width: 40px; height: 22px; border-radius: 11px; background: #3A4050; }
QCheckBox::indicator:checked { background: #E8B23E; }
QScrollArea { background: transparent; border: none; }
QScrollArea > QWidget > QWidget { background: transparent; }
QToolTip { background: #1E222C; color: #F2F2F2; border: 1px solid #3A4050; }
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


def build_ui(QtWidgets, QtGui, QtCore, start_hidden=False):
    """الشباك الجديد (شكل 2): حالة الاتصال فوق + 3 تابات + دايرة السحب + آخر الملفات كمربعات"""
    Qt = QtCore.Qt
    icon = app_icon(QtGui, QtCore)
    settings = load_settings()

    class DropCircle(QtWidgets.QWidget):
        dropped = QtCore.Signal(list)
        clicked = QtCore.Signal()

        def __init__(self):
            super().__init__()
            self.setAcceptDrops(True)
            self.hot = False
            self.setMinimumSize(230, 230)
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
            w, h = 24, 40
            ph = QtCore.QRectF(cx - w / 2, cy - r2 * 0.70, w, h)
            p.setPen(QtGui.QPen(gold, 3.2))
            p.setBrush(Qt.NoBrush)
            p.drawRoundedRect(ph, 5, 5)
            p.drawLine(QtCore.QPointF(cx, ph.top() + 8), QtCore.QPointF(cx, ph.bottom() - 12))
            p.drawLine(QtCore.QPointF(cx, ph.bottom() - 11), QtCore.QPointF(cx - 6, ph.bottom() - 17))
            p.drawLine(QtCore.QPointF(cx, ph.bottom() - 11), QtCore.QPointF(cx + 6, ph.bottom() - 17))
            f = QtGui.QFont(self.font())
            f.setPixelSize(17)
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
            self.setMinimumHeight(74)
            lay = QtWidgets.QHBoxLayout(self)
            lay.setContentsMargins(12, 10, 10, 10)
            lay.setSpacing(10)
            self.badge = QtWidgets.QLabel()
            self.badge.setObjectName("badge")
            self.badge.setFixedSize(46, 46)
            self.badge.setAlignment(Qt.AlignCenter)
            lay.addWidget(self.badge)
            col = QtWidgets.QVBoxLayout()
            col.setSpacing(4)
            self.name = QtWidgets.QLabel()
            self.name.setSizePolicy(QtWidgets.QSizePolicy.Ignored, QtWidgets.QSizePolicy.Preferred)
            self.name.setStyleSheet("font-weight:700; font-size:13px;")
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
            show_bar = it["state"] in ("sending", "queued") and it.get("sent", 0) > 0
            self.bar.setVisible(show_bar)
            if show_bar:
                self.bar.setValue(int(1000 * it["sent"] / max(1, it["size"])))
            if it["state"] in ("failed", "cancelled") and it.get("path"):
                self.x.setText("↻")
                self.x.setToolTip("ابعته تاني")
            elif it["state"] in ("queued", "sending", "preparing"):
                self.x.setText("✕")
                self.x.setToolTip("الغي")
            else:
                self.x.setText("")
                self.x.setToolTip("")
            self.x.setEnabled(bool(self.x.text()))

    class Win(QtWidgets.QWidget):
        def __init__(self):
            super().__init__()
            self.setObjectName("root")
            self.setWindowTitle("A2R PC")
            self.setWindowIcon(icon)
            self.setLayoutDirection(Qt.RightToLeft)
            self.resize(720, 600)
            self.setMinimumSize(640, 560)
            self.setAcceptDrops(True)
            self.told = False
            self.quitting = False
            self._last_changed = -1
            self._last_tokens = None
            root = QtWidgets.QVBoxLayout(self)
            root.setContentsMargins(22, 18, 22, 18)
            root.setSpacing(14)

            # ---- فوق: الاسم واللوجو + حالة الاتصال
            top = QtWidgets.QHBoxLayout()
            logo = QtWidgets.QLabel()
            logo.setPixmap(icon.pixmap(56, 56))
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
            pl.setContentsMargins(16, 6, 16, 6)
            self.pill.setSizePolicy(QtWidgets.QSizePolicy.Maximum, QtWidgets.QSizePolicy.Maximum)
            self.dot = QtWidgets.QLabel("●")
            self.pill_t = QtWidgets.QLabel("")
            self.pill_t.setStyleSheet("font-size:14px;")
            pl.addWidget(self.dot)
            pl.addWidget(self.pill_t)
            top.addWidget(self.pill)
            root.addLayout(top)

            # ---- التابات
            tabs = QtWidgets.QFrame()
            tabs.setObjectName("tabs")
            tl = QtWidgets.QHBoxLayout(tabs)
            tl.setContentsMargins(8, 8, 8, 8)
            tl.setSpacing(6)
            self.stack = QtWidgets.QStackedWidget()
            self.group = QtWidgets.QButtonGroup(self)
            for i, name in enumerate(("ابعت للموبايل", "الربط والأجهزة", "الإعدادات")):
                b = QtWidgets.QPushButton(name)
                b.setObjectName("tab")
                b.setCheckable(True)
                b.setCursor(Qt.PointingHandCursor)
                self.group.addButton(b, i)
                tl.addWidget(b)
            self.group.button(0).setChecked(True)
            self.group.idClicked.connect(self.stack.setCurrentIndex)
            root.addWidget(tabs)
            root.addWidget(self.stack, 1)
            self.stack.addWidget(self._send_tab())
            self.stack.addWidget(self._pair_tab())
            self.stack.addWidget(self._settings_tab())
            self.refresh(force=True)

        # ================= تاب 1: ابعت للموبايل
        def _send_tab(self):
            w = QtWidgets.QWidget()
            v = QtWidgets.QVBoxLayout(w)
            v.setContentsMargins(0, 0, 0, 0)
            v.setSpacing(12)
            self.circle = DropCircle()
            self.circle.dropped.connect(self.add_paths)
            self.circle.clicked.connect(self.pick)
            v.addWidget(self.circle, 1)
            row = QtWidgets.QHBoxLayout()
            row.addStretch(1)
            pick = QtWidgets.QPushButton("اختار ملف")
            pick.setObjectName("gold")
            pick.setCursor(Qt.PointingHandCursor)
            pick.clicked.connect(self.pick)
            row.addWidget(pick)
            row.addSpacing(10)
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
            self.grid.setSpacing(10)
            self.tiles = []
            for i in range(3):  # آخر 3 (زي الشكل)
                tile = Tile(self)
                self.tiles.append(tile)
                self.grid.addWidget(tile, 0, i)
                self.grid.setColumnStretch(i, 1)
            v.addWidget(self.tiles_box)
            return w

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
            v.setSpacing(12)
            self.code_card = QtWidgets.QFrame()
            self.code_card.setObjectName("card")
            cl = QtWidgets.QVBoxLayout(self.code_card)
            cl.setContentsMargins(18, 14, 18, 14)
            a = QtWidgets.QLabel("كود الربط — اكتبه في A2R Home (تاب الكمبيوتر ← دوّر)")
            a.setObjectName("muted")
            a.setAlignment(Qt.AlignCenter)
            self.code_l = QtWidgets.QLabel("------")
            self.code_l.setObjectName("code")
            self.code_l.setAlignment(Qt.AlignCenter)
            self.code_info = QtWidgets.QLabel("")
            self.code_info.setObjectName("muted")
            self.code_info.setAlignment(Qt.AlignCenter)
            cl.addWidget(a)
            cl.addWidget(self.code_l)
            cl.addWidget(self.code_info)
            v.addWidget(self.code_card)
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
            v.addLayout(row)
            self.phones = QtWidgets.QVBoxLayout()
            self.phones.setSpacing(8)
            v.addLayout(self.phones)
            self.ip_l = QtWidgets.QLabel("")
            self.ip_l.setObjectName("muted")
            v.addWidget(self.ip_l)
            note = QtWidgets.QLabel("الربط بيتعمل مرة واحدة بس — بعد كده الموبايل بيلاقي الكمبيوتر لوحده أول ما يبقوا على واي فاي البيت، "
                                    "حتى بعد ريستارت أو تحديث البرنامج.")
            note.setObjectName("muted")
            note.setWordWrap(True)
            v.addWidget(note)
            v.addStretch(1)
            return w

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
                hl.setContentsMargins(14, 8, 10, 8)
                ts = State.seen.get(t)
                on = ts is not None and now - ts <= 75
                d = QtWidgets.QLabel("●")
                d.setStyleSheet("color:%s; font-size:16px;" % ("#4CD08A" if on else "#6B7180"))
                hl.addWidget(d)
                n = QtWidgets.QLabel(name)
                n.setStyleSheet("font-size:14px; font-weight:700;")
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

        def forget(self, tok, name):
            if QtWidgets.QMessageBox.question(self, "A2R PC", "تلغي ربط «%s»؟ هيحتاج يتربط تاني بكود جديد." % name) == QtWidgets.QMessageBox.Yes:
                State.pairing.forget(tok)
                save_tokens(State.pairing.tokens)
                log("اتلغى ربط " + name)
                self.refresh(force=True)

        # ================= تاب 3: الإعدادات
        def _settings_tab(self):
            w = QtWidgets.QWidget()
            v = QtWidgets.QVBoxLayout(w)
            v.setContentsMargins(0, 0, 0, 0)
            v.setSpacing(12)
            card = QtWidgets.QFrame()
            card.setObjectName("card")
            cl = QtWidgets.QVBoxLayout(card)
            cl.setContentsMargins(18, 14, 18, 14)
            cl.setSpacing(12)
            self.auto = QtWidgets.QCheckBox("يشتغل لوحده مع ويندوز (مستخبي جنب الساعة)")
            self.auto.setChecked(startup_get())
            self.auto.toggled.connect(self.set_auto)
            cl.addWidget(self.auto)
            fr = QtWidgets.QHBoxLayout()
            self.fw_l = QtWidgets.QLabel("")
            self.fw_l.setWordWrap(True)
            fr.addWidget(self.fw_l, 1)
            self.fw_b = QtWidgets.QPushButton("اسمح في الجدار الناري")
            self.fw_b.setObjectName("ghost")
            self.fw_b.clicked.connect(self.fw_do)
            fr.addWidget(self.fw_b)
            cl.addLayout(fr)
            rr = QtWidgets.QHBoxLayout()
            rl = QtWidgets.QLabel("فولدر اللي جاي من الموبايل:  " + RECV_DIR)
            rl.setObjectName("muted")
            rl.setWordWrap(True)
            rr.addWidget(rl, 1)
            ob = QtWidgets.QPushButton("افتح")
            ob.setObjectName("ghost")
            ob.clicked.connect(open_recv)
            rr.addWidget(ob)
            cl.addLayout(rr)
            v.addWidget(card)
            self.log_l = QtWidgets.QLabel("")
            self.log_l.setObjectName("muted")
            self.log_l.setWordWrap(True)
            v.addWidget(self.log_l)
            v.addStretch(1)
            q = QtWidgets.QPushButton("اقفل البرنامج خالص")
            q.setObjectName("danger")
            q.clicked.connect(self.ask_quit)
            v.addWidget(q, 0, Qt.AlignLeft)
            n = QtWidgets.QLabel("قفل الشباك (X) بيخبيه بس — البرنامج يفضل شغال جنب الساعة والموبايل يقدر يوصله.")
            n.setObjectName("muted")
            n.setWordWrap(True)
            v.addWidget(n)
            self.fw_refresh()
            return w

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
            self.new_b.setText("اقفل الكود" if (p.tokens and opened) else "اربط موبايل جديد")
            self.new_b.setVisible(bool(p.tokens))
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
            if force or State.outbox.changed != self._last_changed:
                self._last_changed = State.outbox.changed
                items = State.outbox.snapshot()[:3]
                self.empty.setVisible(not items)
                for i, tile in enumerate(self.tiles):
                    if i < len(items):
                        tile.show_item(items[i])
                        tile.setVisible(True)
                    else:
                        tile.setVisible(False)

    app = QtWidgets.QApplication.instance()
    app.setStyleSheet(QSS)
    app.setWindowIcon(icon)
    app.setQuitOnLastWindowClosed(False)
    tray = QtWidgets.QSystemTrayIcon(icon)
    win = Win()
    tray.setToolTip("A2R PC — شغال")
    menu = QtWidgets.QMenu()
    menu.addAction("افتح الشباك", win.show_front)
    menu.addAction("ابعت ملف للموبايل…", lambda: (win.show_front(), win.pick()))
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
            while True:
                m = State.events.get_nowait()
                win.log_l.setText(m)
        except queue.Empty:
            pass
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
        win.refresh()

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
    State.pairing = Pairing(load_tokens())
    State.outbox = Outbox(OUTBOX_FILE)
    srv = ThreadingHTTPServer(("0.0.0.0", HTTP_PORT), Handler)
    srv.daemon_threads = True
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    threading.Thread(target=udp_loop, daemon=True).start()
    threading.Thread(target=Usage.loop, daemon=True, name="a2r-usage").start()
    return srv


def main():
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
    srv = start_services()
    win = build_ui(QtWidgets, QtGui, QtCore, start_hidden="--tray" in sys.argv)
    app.exec()
    del win
    srv.shutdown()


if __name__ == "__main__":
    main()
