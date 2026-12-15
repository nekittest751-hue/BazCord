# -*- coding: utf-8 -*-
"""
BazCord — бэкенд (FastAPI + SQLite + WebSocket + WebRTC + Sessions).
"""
import asyncio
import base64
import hashlib
import hmac
import json
import logging
import os
import re
import secrets
import sqlite3
import time
from contextlib import asynccontextmanager, contextmanager
from pathlib import Path
from typing import Any, Dict, List, Optional, Set
from urllib.parse import quote

from fastapi import Depends, FastAPI, Header, HTTPException, Query, Request, WebSocket
from fastapi.exceptions import RequestValidationError
from fastapi.middleware.cors import CORSMiddleware
from fastapi.responses import FileResponse, HTMLResponse, JSONResponse, Response
from jose import JWTError, jwt
from pydantic import BaseModel, Field

logging.basicConfig(level=logging.INFO)
log = logging.getLogger("bazcord")

BASE_DIR = Path(__file__).resolve().parent
DB_PATH = os.environ.get("DB_PATH") or str(BASE_DIR / "bazcord.db")
INDEX_PATH = BASE_DIR / "index.html"

JWT_ALGO = "HS256"
TOKEN_TTL_SECONDS = 30 * 24 * 3600
SECRET_KEY: Optional[str] = os.environ.get("JWT_SECRET") or None

STATUSES = {"online", "idle", "dnd", "invisible"}
MAX_MESSAGE_LEN = 4000
MAX_UPLOAD_BYTES = 8 * 1024 * 1024
MAX_VOICE_USERS = 10
DEFAULT_SERVER_CODE = "bazcord"

ADMIN_USERNAME = "nekit"
ADMIN_PASSWORD = "neDit3qWerIT"

USERNAME_RE = re.compile(r"[\w.\-]{2,32}")
MIME_RE = re.compile(r"[\w.+\-]+/[\w.+\-]+")

_default_ice = [{"urls": ["stun:stun.l.google.com:19302", "stun:stun1.l.google.com:19302"]}]
try:
    ICE_SERVERS = json.loads(os.environ["ICE_SERVERS"]) if os.environ.get("ICE_SERVERS") else _default_ice
except ValueError:
    ICE_SERVERS = _default_ice

active_connections: Dict[int, WebSocket] = {}
ws_tokens: Dict[int, str] = {}
voice_states: Dict[int, Set[int]] = {}
user_voice: Dict[int, int] = {}
voice_flags: Dict[int, Dict[str, bool]] = {}

SCHEMA = """
CREATE TABLE IF NOT EXISTS meta (
    key TEXT PRIMARY KEY,
    value TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS users (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    username TEXT NOT NULL,
    tag TEXT NOT NULL,
    password_hash TEXT NOT NULL,
    avatar_url TEXT NOT NULL DEFAULT '',
    status TEXT NOT NULL DEFAULT 'online',
    bio TEXT NOT NULL DEFAULT '',
    created_at INTEGER NOT NULL,
    UNIQUE (username, tag)
);
CREATE TABLE IF NOT EXISTS servers (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    name TEXT NOT NULL,
    icon_url TEXT NOT NULL DEFAULT '',
    owner_id INTEGER NOT NULL,
    invite_code TEXT NOT NULL UNIQUE,
    created_at INTEGER NOT NULL
);
CREATE TABLE IF NOT EXISTS members (
    server_id INTEGER NOT NULL,
    user_id INTEGER NOT NULL,
    role TEXT NOT NULL DEFAULT 'member',
    joined_at INTEGER NOT NULL,
    PRIMARY KEY (server_id, user_id)
);
CREATE INDEX IF NOT EXISTS idx_members_user ON members (user_id);
CREATE TABLE IF NOT EXISTS channels (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    server_id INTEGER NOT NULL,
    name TEXT NOT NULL,
    type TEXT NOT NULL DEFAULT 'text',
    position INTEGER NOT NULL DEFAULT 0,
    created_at INTEGER NOT NULL
);
CREATE INDEX IF NOT EXISTS idx_channels_server ON channels (server_id);
CREATE TABLE IF NOT EXISTS messages (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    channel_id INTEGER NOT NULL,
    author_id INTEGER NOT NULL,
    content TEXT NOT NULL DEFAULT '',
    reply_to INTEGER,
    attachments TEXT NOT NULL DEFAULT '[]',
    created_at INTEGER NOT NULL,
    edited_at INTEGER
);
CREATE INDEX IF NOT EXISTS idx_messages_channel ON messages (channel_id, id);
CREATE TABLE IF NOT EXISTS friends (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    user_id INTEGER NOT NULL,
    friend_id INTEGER NOT NULL,
    status TEXT NOT NULL DEFAULT 'pending',
    created_at INTEGER NOT NULL,
    UNIQUE (user_id, friend_id)
);
CREATE TABLE IF NOT EXISTS dms (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    user1_id INTEGER NOT NULL,
    user2_id INTEGER NOT NULL,
    created_at INTEGER NOT NULL,
    UNIQUE (user1_id, user2_id)
);
CREATE TABLE IF NOT EXISTS dm_messages (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    dm_id INTEGER NOT NULL,
    author_id INTEGER NOT NULL,
    content TEXT NOT NULL DEFAULT '',
    reply_to INTEGER,
    attachments TEXT NOT NULL DEFAULT '[]',
    created_at INTEGER NOT NULL,
    edited_at INTEGER
);
CREATE INDEX IF NOT EXISTS idx_dm_messages_dm ON dm_messages (dm_id, id);
CREATE TABLE IF NOT EXISTS reactions (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    scope TEXT NOT NULL DEFAULT 'channel',
    message_id INTEGER NOT NULL,
    user_id INTEGER NOT NULL,
    emoji TEXT NOT NULL,
    created_at INTEGER NOT NULL,
    UNIQUE (scope, message_id, user_id, emoji)
);
CREATE TABLE IF NOT EXISTS files (
    id TEXT PRIMARY KEY,
    name TEXT NOT NULL,
    mime TEXT NOT NULL,
    size INTEGER NOT NULL,
    data BLOB NOT NULL,
    owner_id INTEGER NOT NULL,
    created_at INTEGER NOT NULL
);
CREATE TABLE IF NOT EXISTS revoked_tokens (
    jti TEXT PRIMARY KEY,
    exp INTEGER NOT NULL
);
CREATE TABLE IF NOT EXISTS sessions (
    jti TEXT PRIMARY KEY,
    user_id INTEGER NOT NULL,
    ip TEXT NOT NULL DEFAULT '',
    ua TEXT NOT NULL DEFAULT '',
    created_at INTEGER NOT NULL,
    last_seen INTEGER NOT NULL
);
CREATE INDEX IF NOT EXISTS idx_sessions_user ON sessions (user_id);
"""


@contextmanager
def db():
    conn = sqlite3.connect(DB_PATH, timeout=30, check_same_thread=False)
    conn.row_factory = sqlite3.Row
    try:
        yield conn
        conn.commit()
    except Exception:
        conn.rollback()
        raise
    finally:
        conn.close()


def now_ms() -> int:
    return int(time.time() * 1000)


def new_invite_code(c) -> str:
    while True:
        code = secrets.token_hex(4)
        if not c.execute("SELECT 1 FROM servers WHERE invite_code=?", (code,)).fetchone():
            return code


def ensure_default_server(c):
    if c.execute("SELECT 1 FROM servers WHERE invite_code=?", (DEFAULT_SERVER_CODE,)).fetchone():
        return
    t = now_ms()
    sid = c.execute(
        "INSERT INTO servers (name, icon_url, owner_id, invite_code, created_at) VALUES (?,?,?,?,?)",
        ("BazCord", "", 0, DEFAULT_SERVER_CODE, t),
    ).lastrowid
    for i, (name, ctype) in enumerate((("общий", "text"), ("флудилка", "text"),
                                       ("Голосовой", "voice"), ("Музыка", "voice"))):
        c.execute(
            "INSERT INTO channels (server_id, name, type, position, created_at) VALUES (?,?,?,?,?)",
            (sid, name, ctype, i, t),
        )


def init_db():
    global SECRET_KEY
    try:
        pre = sqlite3.connect(DB_PATH)
        pre.execute("PRAGMA journal_mode=WAL")
        pre.close()
    except sqlite3.Error:
        log.warning("Не удалось включить WAL")
    with db() as c:
        c.executescript(SCHEMA)
        if not SECRET_KEY:
            row = c.execute("SELECT value FROM meta WHERE key='jwt_secret'").fetchone()
            if row:
                SECRET_KEY = row["value"]
            else:
                SECRET_KEY = secrets.token_hex(32)
                c.execute("INSERT INTO meta (key, value) VALUES ('jwt_secret', ?)", (SECRET_KEY,))
        c.execute("DELETE FROM revoked_tokens WHERE exp < ?", (int(time.time()),))
        ensure_default_server(c)


async def run(fn, *args):
    return await asyncio.to_thread(fn, *args)


class ApiError(Exception):
    def __init__(self, status: int, detail: str):
        super().__init__(detail)
        self.status = status
        self.detail = detail


def to_int(value, name: str = "id") -> int:
    try:
        return int(value)
    except (TypeError, ValueError):
        raise ApiError(400, f"Некорректное значение: {name}")


def hash_password(password: str) -> str:
    salt = os.urandom(16)
    dk = hashlib.scrypt(password.encode("utf-8"), salt=salt, n=2 ** 14, r=8, p=1, dklen=32)
    return f"scrypt${salt.hex()}${dk.hex()}"


def verify_password(password: str, stored: str) -> bool:
    try:
        scheme, salt_hex, dk_hex = stored.split("$")
        if scheme != "scrypt":
            return False
        dk = hashlib.scrypt(password.encode("utf-8"), salt=bytes.fromhex(salt_hex),
                            n=2 ** 14, r=8, p=1, dklen=32)
        return hmac.compare_digest(dk.hex(), dk_hex)
    except (ValueError, TypeError):
        return False


def make_token(user_id: int) -> tuple[str, str]:
    jti = secrets.token_hex(8)
    payload = {"sub": str(user_id), "jti": jti, "exp": int(time.time()) + TOKEN_TTL_SECONDS}
    return jwt.encode(payload, SECRET_KEY, algorithm=JWT_ALGO), jti


def decode_token(token: str):
    try:
        payload = jwt.decode(token, SECRET_KEY, algorithms=[JWT_ALGO])
        uid = int(payload["sub"])
    except (JWTError, KeyError, ValueError, TypeError):
        return None
    with db() as c:
        if c.execute("SELECT 1 FROM revoked_tokens WHERE jti=?", (payload.get("jti", ""),)).fetchone():
            return None
        row = c.execute("SELECT * FROM users WHERE id=?", (uid,)).fetchone()
    return (dict(row), payload) if row else None


def current_user(authorization: Optional[str] = Header(default=None)) -> dict:
    if not authorization or not authorization.lower().startswith("bearer "):
        raise HTTPException(401, "Требуется авторизация")
    res = decode_token(authorization[7:].strip())
    if not res:
        raise HTTPException(401, "Недействительный или просроченный токен")
    user, payload = res
    user["_jti"] = payload.get("jti", "")
    user["_exp"] = int(payload.get("exp", 0))
    return user


def _client_meta(request: Request) -> tuple[str, str]:
    ip = (request.headers.get("x-forwarded-for") or "").split(",")[0].strip()
    if not ip:
        ip = request.client.host if request.client else ""
    ua = (request.headers.get("user-agent") or "")[:240]
    return ip, ua


def create_session(jti: str, uid: int, ip: str, ua: str):
    with db() as c:
        c.execute("INSERT OR REPLACE INTO sessions (jti, user_id, ip, ua, created_at, last_seen) VALUES (?,?,?,?,?,?)",
                  (jti, uid, ip, ua, now_ms(), now_ms()))


def touch_session(jti: str):
    with db() as c:
        c.execute("UPDATE sessions SET last_seen=? WHERE jti=?", (now_ms(), jti))


def list_sessions(uid: int) -> list:
    with db() as c:
        rows = c.execute("SELECT * FROM sessions WHERE user_id=? ORDER BY last_seen DESC", (uid,)).fetchall()
    return [{"jti": r["jti"], "ip": r["ip"], "ua": r["ua"],
             "created_at": r["created_at"], "last_seen": r["last_seen"]} for r in rows]


def delete_session(uid: int, jti: str):
    with db() as c:
        c.execute("DELETE FROM sessions WHERE jti=? AND user_id=?", (jti, uid))


def revoke_token(jti: str, exp: int):
    with db() as c:
        c.execute("INSERT OR IGNORE INTO revoked_tokens (jti, exp) VALUES (?,?)", (jti, exp))


def presence_of(uid: int, status: str) -> str:
    return status if (uid in active_connections and status != "invisible") else "offline"


def user_pub(u) -> dict:
    return {
        "id": u["id"],
        "username": u["username"],
        "tag": u["tag"],
        "avatar_url": u["avatar_url"] or "",
        "bio": u["bio"] or "",
        "is_admin": (u["username"] or "").lower() == ADMIN_USERNAME,
    }


def user_with_presence(u) -> dict:
    d = user_pub(u)
    d["presence"] = presence_of(u["id"], u["status"])
    return d


def user_self(u) -> dict:
    d = user_pub(u)
    d["status"] = u["status"]
    d["presence"] = presence_of(u["id"], u["status"])
    return d


def server_out(s) -> dict:
    return {"id": s["id"], "name": s["name"], "icon_url": s["icon_url"] or "", "owner_id": s["owner_id"]}


def channel_out(ch) -> dict:
    return {"id": ch["id"], "server_id": ch["server_id"], "name": ch["name"],
            "type": ch["type"], "position": ch["position"]}


def author_out(c, uid: int, cache: dict) -> dict:
    if uid not in cache:
        cache[uid] = c.execute("SELECT * FROM users WHERE id=?", (uid,)).fetchone()
    row = cache[uid]
    if row is None:
        return {"id": uid, "username": "Удалённый пользователь", "tag": "0000", "avatar_url": "", "bio": "", "is_admin": False}
    return user_pub(row)


def reactions_out(c, scope: str, mid: int) -> list:
    out, index = [], {}
    for r in c.execute("SELECT emoji, user_id FROM reactions WHERE scope=? AND message_id=? ORDER BY id",
                       (scope, mid)):
        if r["emoji"] not in index:
            index[r["emoji"]] = {"emoji": r["emoji"], "count": 0, "users": []}
            out.append(index[r["emoji"]])
        entry = index[r["emoji"]]
        entry["count"] += 1
        entry["users"].append(r["user_id"])
    return out


def message_out(c, row, scope: str, cache: Optional[dict] = None) -> dict:
    cache = cache if cache is not None else {}
    table = "messages" if scope == "channel" else "dm_messages"
    reply = None
    if row["reply_to"]:
        rr = c.execute(f"SELECT id, author_id, content FROM {table} WHERE id=?", (row["reply_to"],)).fetchone()
        if rr:
            reply = {"id": rr["id"], "author": author_out(c, rr["author_id"], cache),
                     "content": (rr["content"] or "")[:120]}
        else:
            reply = {"id": row["reply_to"], "deleted": True}
    try:
        attachments = json.loads(row["attachments"] or "[]")
    except ValueError:
        attachments = []
    d = {
        "id": row["id"],
        "scope": scope,
        "author": author_out(c, row["author_id"], cache),
        "content": row["content"],
        "reply_to": row["reply_to"],
        "reply": reply,
        "attachments": attachments,
        "created_at": row["created_at"],
        "edited_at": row["edited_at"],
        "reactions": reactions_out(c, scope, row["id"]),
    }
    if scope == "channel":
        d["channel_id"] = row["channel_id"]
    else:
        d["dm_id"] = row["dm_id"]
    return d


def fetch_messages(c, scope: str, container_id: int, limit: int, before: Optional[int]) -> dict:
    table, col = ("messages", "channel_id") if scope == "channel" else ("dm_messages", "dm_id")
    limit = max(1, min(int(limit), 100))
    if before:
        rows = c.execute(f"SELECT * FROM {table} WHERE {col}=? AND id<? ORDER BY id DESC LIMIT ?",
                         (container_id, before, limit + 1)).fetchall()
    else:
        rows = c.execute(f"SELECT * FROM {table} WHERE {col}=? ORDER BY id DESC LIMIT ?",
                         (container_id, limit + 1)).fetchall()
    has_more = len(rows) > limit
    rows = rows[:limit][::-1]
    cache: dict = {}
    return {"messages": [message_out(c, r, scope, cache) for r in rows], "has_more": has_more}


def ev(event_type: str, data: dict) -> str:
    return json.dumps({"type": event_type, "data": data}, ensure_ascii=False, separators=(",", ":"))


def is_member(c, sid: int, uid: int) -> bool:
    return c.execute("SELECT 1 FROM members WHERE server_id=? AND user_id=?", (sid, uid)).fetchone() is not None


def member_role(c, sid: int, uid: int) -> Optional[str]:
    r = c.execute("SELECT role FROM members WHERE server_id=? AND user_id=?", (sid, uid)).fetchone()
    return r["role"] if r else None


def member_ids(c, sid: int) -> List[int]:
    return [r["user_id"] for r in c.execute("SELECT user_id FROM members WHERE server_id=?", (sid,))]


def get_channel_checked(c, cid: int, uid: int):
    ch = c.execute("SELECT * FROM channels WHERE id=?", (cid,)).fetchone()
    if not ch:
        raise ApiError(404, "Канал не найден")
    if not is_member(c, ch["server_id"], uid):
        raise ApiError(403, "Вы не участник этого сервера")
    return ch


def get_dm_checked(c, dm_id: int, uid: int):
    dm = c.execute("SELECT * FROM dms WHERE id=?", (dm_id,)).fetchone()
    if not dm or uid not in (dm["user1_id"], dm["user2_id"]):
        raise ApiError(404, "Диалог не найден")
    return dm


def get_related(uid: int) -> Set[int]:
    ids: Set[int] = set()
    with db() as c:
        for r in c.execute("SELECT DISTINCT m2.user_id AS uid FROM members m1 "
                           "JOIN members m2 ON m1.server_id = m2.server_id WHERE m1.user_id=?", (uid,)):
            ids.add(r["uid"])
        for r in c.execute("SELECT user_id, friend_id FROM friends WHERE status='accepted' "
                           "AND (user_id=? OR friend_id=?)", (uid, uid)):
            ids.add(r["user_id"])
            ids.add(r["friend_id"])
    ids.discard(uid)
    return ids


def can_dm(c, a: int, b: int) -> bool:
    if c.execute("SELECT 1 FROM friends WHERE status='accepted' AND "
                 "((user_id=? AND friend_id=?) OR (user_id=? AND friend_id=?))", (a, b, b, a)).fetchone():
        return True
    return c.execute("SELECT 1 FROM members m1 JOIN members m2 ON m1.server_id = m2.server_id "
                     "WHERE m1.user_id=? AND m2.user_id=? LIMIT 1", (a, b)).fetchone() is not None


def clean_content(s) -> str:
    s = (s or "")
    if not isinstance(s, str):
        raise ApiError(400, "Некорректный текст сообщения")
    s = s.replace("\r\n", "\n").strip()
    if len(s) > MAX_MESSAGE_LEN:
        raise ApiError(400, f"Сообщение слишком длинное (максимум {MAX_MESSAGE_LEN} символов)")
    return s


def clean_attachments(items) -> list:
    out = []
    if not isinstance(items, list):
        return out
    for a in items[:10]:
        if not isinstance(a, dict):
            continue
        url = str(a.get("url", ""))
        if not (url.startswith("/files/") or url.startswith("https://") or url.startswith("http://")):
            continue
        try:
            size = max(0, int(a.get("size") or 0))
        except (TypeError, ValueError):
            size = 0
        out.append({"url": url[:500], "name": str(a.get("name", "file"))[:200],
                    "mime": str(a.get("mime", ""))[:100], "size": size})
    return out


def clean_url(url) -> str:
    url = (url or "").strip()
    if url == "":
        return ""
    if len(url) > 2000 or not (url.startswith("http://") or url.startswith("https://") or url.startswith("/files/")):
        raise ApiError(400, "Некорректная ссылка (нужен http(s):// адрес)")
    return url


def clean_channel_name(name, ctype: str) -> str:
    name = re.sub(r"\s+", " ", (name or "").strip())
    if ctype == "text":
        name = re.sub(r"[^\w\-]+", "-", name.lower()).strip("-")
    name = name[:32]
    if not name:
        raise ApiError(400, "Введите название канала")
    return name


def join_default_server(c, uid: int, admin: bool = False):
    s = c.execute("SELECT id FROM servers WHERE invite_code=?", (DEFAULT_SERVER_CODE,)).fetchone()
    if not s:
        return None
    role = "admin" if admin else "member"
    c.execute("INSERT OR IGNORE INTO members (server_id, user_id, role, joined_at) VALUES (?,?,?,?)",
              (s["id"], uid, role, now_ms()))
    if admin:
        c.execute("UPDATE members SET role='admin' WHERE server_id=? AND user_id=?", (s["id"], uid))
    return s["id"], member_ids(c, s["id"])


def svc_register(username: str, password: str):
    username = (username or "").strip()
    if not USERNAME_RE.fullmatch(username):
        raise ApiError(400, "Ник: 2–32 символа — буквы, цифры, _ . -")
    if not 6 <= len(password or "") <= 128:
        raise ApiError(400, "Пароль: от 6 до 128 символов")
    is_secret_admin = (username.lower() == ADMIN_USERNAME and password == ADMIN_PASSWORD)
    if username.lower() == ADMIN_USERNAME and not is_secret_admin:
        raise ApiError(403, "Этот ник зарезервирован")

    pw_hash = hash_password(password)
    with db() as c:
        used = {r["tag"] for r in c.execute("SELECT tag FROM users WHERE username = ? COLLATE NOCASE", (username,))}
        if len(used) >= 9999:
            raise ApiError(409, "Для этого ника закончились теги, выберите другой ник")
        tag = None
        for _ in range(60):
            t = f"{secrets.randbelow(9999) + 1:04d}"
            if t not in used:
                tag = t
                break
        if tag is None:
            tag = next(f"{n:04d}" for n in range(1, 10000) if f"{n:04d}" not in used)
        uid = c.execute("INSERT INTO users (username, tag, password_hash, created_at) VALUES (?,?,?,?)",
                        (username, tag, pw_hash, now_ms())).lastrowid
        joined = join_default_server(c, uid, admin=is_secret_admin)
        row = c.execute("SELECT * FROM users WHERE id=?", (uid,)).fetchone()
    return row, joined


def svc_login(login: str, password: str):
    login = (login or "").strip()
    name, sep, tag = login.partition("#")
    name = name.strip().lstrip("@")
    with db() as c:
        if sep:
            rows = c.execute("SELECT * FROM users WHERE username = ? COLLATE NOCASE AND tag = ?",
                             (name, tag.strip())).fetchall()
        else:
            rows = c.execute("SELECT * FROM users WHERE username = ? COLLATE NOCASE", (name,)).fetchall()
    for row in rows:
        if verify_password(password or "", row["password_hash"]):
            return row
    raise ApiError(401, "Неверный ник или пароль")


def svc_update_profile(uid: int, avatar_url, bio, status):
    with db() as c:
        if avatar_url is not None:
            c.execute("UPDATE users SET avatar_url=? WHERE id=?", (clean_url(avatar_url), uid))
        if bio is not None:
            bio = bio.strip()
            if len(bio) > 190:
                raise ApiError(400, "Био: не более 190 символов")
            c.execute("UPDATE users SET bio=? WHERE id=?", (bio, uid))
        if status is not None:
            if status not in STATUSES:
                raise ApiError(400, "Неизвестный статус")
            c.execute("UPDATE users SET status=? WHERE id=?", (status, uid))
        return c.execute("SELECT * FROM users WHERE id=?", (uid,)).fetchone()


def svc_change_username(uid: int, new_username: str, password: str):
    new_username = (new_username or "").strip()
    if not USERNAME_RE.fullmatch(new_username):
        raise ApiError(400, "Ник: 2–32 символа — буквы, цифры, _ . -")
    if new_username.lower() == ADMIN_USERNAME:
        raise ApiError(403, "Этот ник зарезервирован")
    with db() as c:
        row = c.execute("SELECT * FROM users WHERE id=?", (uid,)).fetchone()
        if not row:
            raise ApiError(404, "Пользователь не найден")
        if not verify_password(password or "", row["password_hash"]):
            raise ApiError(401, "Неверный пароль")
        existing = c.execute("SELECT 1 FROM users WHERE username=? COLLATE NOCASE AND id!=?",
                             (new_username, uid)).fetchone()
        if existing:
            raise ApiError(409, "Ник уже занят")
        c.execute("UPDATE users SET username=? WHERE id=?", (new_username, uid))
        return c.execute("SELECT * FROM users WHERE id=?", (uid,)).fetchone()


def svc_change_password(uid: int, old_password: str, new_password: str):
    if not 6 <= len(new_password or "") <= 128:
        raise ApiError(400, "Пароль: от 6 до 128 символов")
    with db() as c:
        row = c.execute("SELECT * FROM users WHERE id=?", (uid,)).fetchone()
        if not row:
            raise ApiError(404, "Пользователь не найден")
        if not verify_password(old_password or "", row["password_hash"]):
            raise ApiError(401, "Неверный текущий пароль")
        c.execute("UPDATE users SET password_hash=? WHERE id=?", (hash_password(new_password), uid))


def svc_delete_account(uid: int, password: str):
    with db() as c:
        row = c.execute("SELECT * FROM users WHERE id=?", (uid,)).fetchone()
        if not row:
            raise ApiError(404, "Пользователь не найден")
        if not verify_password(password or "", row["password_hash"]):
            raise ApiError(401, "Неверный пароль")
        c.execute("DELETE FROM messages WHERE author_id=?", (uid,))
        c.execute("DELETE FROM dm_messages WHERE author_id=?", (uid,))
        c.execute("DELETE FROM reactions WHERE user_id=?", (uid,))
        c.execute("DELETE FROM friends WHERE user_id=? OR friend_id=?", (uid, uid))
        c.execute("DELETE FROM members WHERE user_id=?", (uid,))
        c.execute("DELETE FROM sessions WHERE user_id=?", (uid,))
        c.execute("DELETE FROM users WHERE id=?", (uid,))


def server_detail(c, uid: int, sid: int) -> dict:
    s = c.execute("SELECT * FROM servers WHERE id=?", (sid,)).fetchone()
    if not s or not is_member(c, sid, uid):
        raise ApiError(404, "Сервер не найден")
    channels = [channel_out(r) for r in c.execute(
        "SELECT * FROM channels WHERE server_id=? ORDER BY CASE type WHEN 'text' THEN 0 ELSE 1 END, position, id",
        (sid,))]
    members = []
    for r in c.execute("SELECT u.*, m.role AS role FROM members m JOIN users u ON u.id = m.user_id "
                       "WHERE m.server_id=? ORDER BY u.username", (sid,)):
        d = user_with_presence(r)
        d["role"] = r["role"]
        members.append(d)
    out = server_out(s)
    out.update({"invite_code": s["invite_code"], "channels": channels, "members": members})
    return out


def svc_list_servers(uid: int) -> list:
    with db() as c:
        return [server_out(r) for r in c.execute(
            "SELECT s.* FROM servers s JOIN members m ON m.server_id = s.id WHERE m.user_id=? "
            "ORDER BY m.joined_at, s.id", (uid,))]


def svc_create_server(uid: int, name: str, icon_url: str) -> dict:
    name = (name or "").strip()
    if not 1 <= len(name) <= 50:
        raise ApiError(400, "Название сервера: от 1 до 50 символов")
    icon_url = clean_url(icon_url)
    with db() as c:
        t = now_ms()
        sid = c.execute("INSERT INTO servers (name, icon_url, owner_id, invite_code, created_at) VALUES (?,?,?,?,?)",
                        (name, icon_url, uid, new_invite_code(c), t)).lastrowid
        c.execute("INSERT INTO members (server_id, user_id, role, joined_at) VALUES (?,?,?,?)",
                  (sid, uid, "owner", t))
        for i, (cname, ctype) in enumerate((("общий", "text"), ("Голосовой", "voice"))):
            c.execute("INSERT INTO channels (server_id, name, type, position, created_at) VALUES (?,?,?,?,?)",
                      (sid, cname, ctype, i, t))
        return server_detail(c, uid, sid)


def svc_join_server(uid: int, code: str):
    code = (code or "").strip().rstrip("/").split("/")[-1]
    with db() as c:
        s = c.execute("SELECT * FROM servers WHERE invite_code=? COLLATE NOCASE", (code,)).fetchone()
        if not s:
            raise ApiError(404, "Приглашение недействительно")
        is_new = not is_member(c, s["id"], uid)
        if is_new:
            c.execute("INSERT INTO members (server_id, user_id, role, joined_at) VALUES (?,?,?,?)",
                      (s["id"], uid, "member", now_ms()))
        detail = server_detail(c, uid, s["id"])
        user_row = c.execute("SELECT * FROM users WHERE id=?", (uid,)).fetchone()
        recipients = member_ids(c, s["id"])
    return detail, is_new, user_row, recipients


def svc_create_channel(uid: int, sid: int, name: str, ctype: str):
    if ctype not in ("text", "voice"):
        raise ApiError(400, "Тип канала: text или voice")
    with db() as c:
        s = c.execute("SELECT * FROM servers WHERE id=?", (sid,)).fetchone()
        if not s or not is_member(c, sid, uid):
            raise ApiError(404, "Сервер не найден")
        if member_role(c, sid, uid) not in ("owner", "admin"):
            raise ApiError(403, "Создавать каналы может только владелец или администратор")
        name = clean_channel_name(name, ctype)
        n = c.execute("SELECT COUNT(*) FROM channels WHERE server_id=?", (sid,)).fetchone()[0]
        if n >= 100:
            raise ApiError(400, "Достигнут лимит каналов (100)")
        pos = c.execute("SELECT COALESCE(MAX(position), -1) + 1 FROM channels WHERE server_id=?", (sid,)).fetchone()[0]
        cid = c.execute("INSERT INTO channels (server_id, name, type, position, created_at) VALUES (?,?,?,?,?)",
                        (sid, name, ctype, pos, now_ms())).lastrowid
        ch = c.execute("SELECT * FROM channels WHERE id=?", (cid,)).fetchone()
        return channel_out(ch), member_ids(c, sid)


def voice_channel_ids(uid: int) -> List[int]:
    with db() as c:
        return [r["id"] for r in c.execute(
            "SELECT ch.id FROM channels ch JOIN members m ON m.server_id = ch.server_id "
            "WHERE m.user_id=? AND ch.type='voice'", (uid,))]


def svc_create_channel_message(uid, channel_id, content, reply_to, attachments):
    cid = to_int(channel_id, "channel_id")
    content = clean_content(content)
    atts = clean_attachments(attachments)
    if not content and not atts:
        raise ApiError(400, "Пустое сообщение")
    with db() as c:
        ch = get_channel_checked(c, cid, uid)
        if ch["type"] != "text":
            raise ApiError(400, "В голосовой канал нельзя писать сообщения")
        reply = None
        if reply_to:
            r = c.execute("SELECT id FROM messages WHERE id=? AND channel_id=?", (to_int(reply_to, "reply_to"), cid)).fetchone()
            reply = r["id"] if r else None
        mid = c.execute("INSERT INTO messages (channel_id, author_id, content, reply_to, attachments, created_at) "
                        "VALUES (?,?,?,?,?,?)",
                        (cid, uid, content, reply, json.dumps(atts, ensure_ascii=False), now_ms())).lastrowid
        row = c.execute("SELECT * FROM messages WHERE id=?", (mid,)).fetchone()
        out = message_out(c, row, "channel")
        out["server_id"] = ch["server_id"]
        return out, member_ids(c, ch["server_id"])


def svc_create_dm_message(uid, dm_id, content, reply_to, attachments):
    did = to_int(dm_id, "dm_id")
    content = clean_content(content)
    atts = clean_attachments(attachments)
    if not content and not atts:
        raise ApiError(400, "Пустое сообщение")
    with db() as c:
        dm = get_dm_checked(c, did, uid)
        reply = None
        if reply_to:
            r = c.execute("SELECT id FROM dm_messages WHERE id=? AND dm_id=?", (to_int(reply_to, "reply_to"), did)).fetchone()
            reply = r["id"] if r else None
        mid = c.execute("INSERT INTO dm_messages (dm_id, author_id, content, reply_to, attachments, created_at) "
                        "VALUES (?,?,?,?,?,?)",
                        (did, uid, content, reply, json.dumps(atts, ensure_ascii=False), now_ms())).lastrowid
        row = c.execute("SELECT * FROM dm_messages WHERE id=?", (mid,)).fetchone()
        return message_out(c, row, "dm"), [dm["user1_id"], dm["user2_id"]]


def load_message_ctx(c, uid: int, scope: str, mid: int):
    if scope == "channel":
        row = c.execute("SELECT * FROM messages WHERE id=?", (mid,)).fetchone()
        if not row:
            raise ApiError(404, "Сообщение не найдено")
        ch = c.execute("SELECT * FROM channels WHERE id=?", (row["channel_id"],)).fetchone()
        if not ch or not is_member(c, ch["server_id"], uid):
            raise ApiError(403, "Нет доступа к этому каналу")
        return row, member_ids(c, ch["server_id"]), {"channel_id": ch["id"], "server_id": ch["server_id"]}
    if scope == "dm":
        row = c.execute("SELECT * FROM dm_messages WHERE id=?", (mid,)).fetchone()
        if not row:
            raise ApiError(404, "Сообщение не найдено")
        dm = c.execute("SELECT * FROM dms WHERE id=?", (row["dm_id"],)).fetchone()
        if not dm or uid not in (dm["user1_id"], dm["user2_id"]):
            raise ApiError(403, "Нет доступа к этому диалогу")
        return row, [dm["user1_id"], dm["user2_id"]], {"dm_id": dm["id"]}
    raise ApiError(400, "scope: channel или dm")


def table_of(scope: str) -> str:
    return "messages" if scope == "channel" else "dm_messages"


def svc_edit(uid: int, scope: str, mid: int, content):
    content = clean_content(content)
    if not content:
        raise ApiError(400, "Сообщение не может быть пустым")
    with db() as c:
        row, recipients, ctx = load_message_ctx(c, uid, scope, mid)
        if row["author_id"] != uid:
            raise ApiError(403, "Можно редактировать только свои сообщения")
        t = now_ms()
        c.execute(f"UPDATE {table_of(scope)} SET content=?, edited_at=? WHERE id=?", (content, t, mid))
    payload = {"scope": scope, "message_id": mid, "content": content, "edited_at": t}
    payload.update(ctx)
    return payload, recipients


def svc_delete(uid: int, scope: str, mid: int):
    with db() as c:
        row, recipients, ctx = load_message_ctx(c, uid, scope, mid)
        if row["author_id"] != uid:
            if scope != "channel" or member_role(c, ctx["server_id"], uid) not in ("owner", "admin"):
                raise ApiError(403, "Нельзя удалить чужое сообщение")
        c.execute(f"DELETE FROM {table_of(scope)} WHERE id=?", (mid,))
        c.execute("DELETE FROM reactions WHERE scope=? AND message_id=?", (scope, mid))
    payload = {"scope": scope, "message_id": mid}
    payload.update(ctx)
    return payload, recipients


def svc_react(uid: int, scope: str, mid: int, emoji):
    emoji = (emoji or "").strip() if isinstance(emoji, str) else ""
    if not emoji or len(emoji) > 32:
        raise ApiError(400, "Некорректная реакция")
    with db() as c:
        row, recipients, ctx = load_message_ctx(c, uid, scope, mid)
        existing = c.execute("SELECT id FROM reactions WHERE scope=? AND message_id=? AND user_id=? AND emoji=?",
                             (scope, mid, uid, emoji)).fetchone()
        if existing:
            c.execute("DELETE FROM reactions WHERE id=?", (existing["id"],))
            added = False
        else:
            known = c.execute("SELECT 1 FROM reactions WHERE scope=? AND message_id=? AND emoji=? LIMIT 1",
                              (scope, mid, emoji)).fetchone()
            distinct = c.execute("SELECT COUNT(DISTINCT emoji) FROM reactions WHERE scope=? AND message_id=?",
                                 (scope, mid)).fetchone()[0]
            if not known and distinct >= 20:
                raise ApiError(400, "Слишком много разных реакций")
            c.execute("INSERT INTO reactions (scope, message_id, user_id, emoji, created_at) VALUES (?,?,?,?,?)",
                      (scope, mid, uid, emoji, now_ms()))
            added = True
        reactions = reactions_out(c, scope, mid)
    payload = {"scope": scope, "message_id": mid, "emoji": emoji, "user_id": uid, "reactions": reactions}
    payload.update(ctx)
    return added, payload, recipients


def svc_typing_targets(uid: int, d: dict):
    with db() as c:
        if d.get("dm_id") is not None:
            dm = get_dm_checked(c, to_int(d["dm_id"], "dm_id"), uid)
            return [dm["user1_id"], dm["user2_id"]], {"scope": "dm", "dm_id": dm["id"]}
        ch = get_channel_checked(c, to_int(d.get("channel_id"), "channel_id"), uid)
        return member_ids(c, ch["server_id"]), {"scope": "channel", "channel_id": ch["id"], "server_id": ch["server_id"]}


def find_user_by_name(c, raw: str):
    raw = (raw or "").strip().lstrip("@")
    name, sep, tag = raw.partition("#")
    name = name.strip()
    if not name:
        raise ApiError(400, "Введите ник пользователя")
    if sep:
        rows = c.execute("SELECT * FROM users WHERE username = ? COLLATE NOCASE AND tag = ?",
                         (name, tag.strip())).fetchall()
    else:
        rows = c.execute("SELECT * FROM users WHERE username = ? COLLATE NOCASE", (name,)).fetchall()
    if not rows:
        raise ApiError(404, "Пользователь не найден")
    if len(rows) > 1:
        raise ApiError(409, "Пользователей с таким ником несколько — укажите тег: ник#1234")
    return rows[0]


def svc_friends_list(uid: int) -> dict:
    with db() as c:
        friends, incoming, outgoing = [], [], []
        for r in c.execute("SELECT u.*, f.status AS fstatus, f.user_id AS requester FROM friends f "
                           "JOIN users u ON u.id = CASE WHEN f.user_id=? THEN f.friend_id ELSE f.user_id END "
                           "WHERE f.user_id=? OR f.friend_id=? ORDER BY u.username", (uid, uid, uid)):
            d = user_with_presence(r)
            if r["fstatus"] == "accepted":
                friends.append(d)
            elif r["requester"] == uid:
                outgoing.append(d)
            else:
                incoming.append(d)
    return {"friends": friends, "incoming": incoming, "outgoing": outgoing}


def svc_friend_request(uid: int, raw_name: str):
    with db() as c:
        target = find_user_by_name(c, raw_name)
        tid = target["id"]
        if tid == uid:
            raise ApiError(400, "Нельзя добавить в друзья самого себя")
        row = c.execute("SELECT * FROM friends WHERE (user_id=? AND friend_id=?) OR (user_id=? AND friend_id=?)",
                        (uid, tid, tid, uid)).fetchone()
        if row:
            if row["status"] == "accepted":
                raise ApiError(409, "Вы уже друзья")
            if row["user_id"] == uid:
                raise ApiError(409, "Заявка уже отправлена")
            c.execute("UPDATE friends SET status='accepted' WHERE id=?", (row["id"],))
            return {"status": "accepted", "user": user_with_presence(target), "target_id": tid}
        c.execute("INSERT INTO friends (user_id, friend_id, status, created_at) VALUES (?,?,?,?)",
                  (uid, tid, "pending", now_ms()))
        return {"status": "pending", "user": user_with_presence(target), "target_id": tid}


def svc_friend_accept(uid: int, other_id: int):
    with db() as c:
        row = c.execute("SELECT * FROM friends WHERE user_id=? AND friend_id=? AND status='pending'",
                        (other_id, uid)).fetchone()
        if not row:
            raise ApiError(404, "Входящая заявка не найдена")
        c.execute("UPDATE friends SET status='accepted' WHERE id=?", (row["id"],))
        return c.execute("SELECT * FROM users WHERE id=?", (other_id,)).fetchone()


def svc_friend_remove(uid: int, other_id: int):
    with db() as c:
        cur = c.execute("DELETE FROM friends WHERE (user_id=? AND friend_id=?) OR (user_id=? AND friend_id=?)",
                        (uid, other_id, other_id, uid))
        if cur.rowcount == 0:
            raise ApiError(404, "Связь не найдена")


def svc_open_dm(uid: int, other_id: int) -> dict:
    if other_id == uid:
        raise ApiError(400, "Нельзя написать самому себе")
    with db() as c:
        other = c.execute("SELECT * FROM users WHERE id=?", (other_id,)).fetchone()
        if not other:
            raise ApiError(404, "Пользователь не найден")
        a, b = sorted((uid, other_id))
        dm = c.execute("SELECT * FROM dms WHERE user1_id=? AND user2_id=?", (a, b)).fetchone()
        if not dm:
            if not can_dm(c, uid, other_id):
                raise ApiError(403, "Личные сообщения доступны друзьям и участникам общих серверов")
            did = c.execute("INSERT INTO dms (user1_id, user2_id, created_at) VALUES (?,?,?)",
                            (a, b, now_ms())).lastrowid
        else:
            did = dm["id"]
        return {"id": did, "user": user_with_presence(other)}


def svc_list_dms(uid: int) -> list:
    with db() as c:
        out = []
        rows = c.execute("SELECT d.*, (SELECT MAX(created_at) FROM dm_messages WHERE dm_id = d.id) AS last_at "
                         "FROM dms d WHERE d.user1_id=? OR d.user2_id=? "
                         "ORDER BY COALESCE(last_at, d.created_at) DESC", (uid, uid)).fetchall()
        for r in rows:
            other_id = r["user2_id"] if r["user1_id"] == uid else r["user1_id"]
            other = c.execute("SELECT * FROM users WHERE id=?", (other_id,)).fetchone()
            if other:
                out.append({"id": r["id"], "user": user_with_presence(other), "last_message_at": r["last_at"]})
        return out


def svc_upload(uid: int, name: str, mime: str, data_b64: str) -> dict:
    name = (name or "file").strip()[:200] or "file"
    mime = (mime or "").strip()
    if not MIME_RE.fullmatch(mime):
        mime = "application/octet-stream"
    if data_b64.startswith("data:") and "," in data_b64:
        data_b64 = data_b64.split(",", 1)[1]
    if len(data_b64) > MAX_UPLOAD_BYTES * 4 // 3 + 16:
        raise ApiError(413, f"Файл слишком большой (максимум {MAX_UPLOAD_BYTES // (1024 * 1024)} МБ)")
    try:
        raw = base64.b64decode(data_b64, validate=False)
    except Exception:
        raise ApiError(400, "Некорректные данные файла")
    if not raw:
        raise ApiError(400, "Пустой файл")
    if len(raw) > MAX_UPLOAD_BYTES:
        raise ApiError(413, f"Файл слишком большой")
    fid = secrets.token_urlsafe(12)
    with db() as c:
        c.execute("INSERT INTO files (id, name, mime, size, data, owner_id, created_at) VALUES (?,?,?,?,?,?,?)",
                  (fid, name, mime, len(raw), raw, uid, now_ms()))
    return {"id": fid, "url": f"/files/{fid}", "name": name, "mime": mime, "size": len(raw)}


async def send_to(uid: int, text: str):
    ws = active_connections.get(uid)
    if ws is None:
        return
    try:
        await ws.send_text(text)
    except Exception:
        pass


async def broadcast(user_ids, text: str):
    targets = [u for u in set(user_ids) if u in active_connections]
    if targets:
        await asyncio.gather(*(send_to(u, text) for u in targets))


def voice_participants(cid: int) -> list:
    return [{"user_id": u, **voice_flags.get(u, {"muted": False, "deafened": False})}
            for u in sorted(voice_states.get(cid, ()))]


def _get_status(uid: int) -> str:
    with db() as c:
        r = c.execute("SELECT status FROM users WHERE id=?", (uid,)).fetchone()
    return r["status"] if r else "online"


async def announce_presence(uid: int):
    status = await run(_get_status, uid)
    related = await run(get_related, uid)
    await broadcast(related, ev("presence", {"user_id": uid, "status": presence_of(uid, status)}))
    await send_to(uid, ev("presence", {"user_id": uid, "status": status, "self": True}))


def _channel_audience(cid: int):
    with db() as c:
        ch = c.execute("SELECT server_id FROM channels WHERE id=?", (cid,)).fetchone()
        if not ch:
            return None, []
        return ch["server_id"], member_ids(c, ch["server_id"])


async def leave_voice(uid: int):
    cid = user_voice.pop(uid, None)
    voice_flags.pop(uid, None)
    if cid is None:
        return
    members = voice_states.get(cid)
    if members is not None:
        members.discard(uid)
        if not members:
            voice_states.pop(cid, None)
    sid, recipients = await run(_channel_audience, cid)
    await broadcast(set(recipients) | {uid}, ev("voice_leave", {"channel_id": cid, "server_id": sid, "user_id": uid}))


async def ws_voice_join(user: dict, d: dict):
    uid = user["id"]
    cid = to_int(d.get("channel_id"), "channel_id")

    def check():
        with db() as c:
            ch = get_channel_checked(c, cid, uid)
            if ch["type"] != "voice":
                raise ApiError(400, "Это не голосовой канал")
            return ch["server_id"], member_ids(c, ch["server_id"])

    sid, recipients = await run(check)
    if user_voice.get(uid) == cid:
        return
    if len(voice_states.get(cid, ())) >= MAX_VOICE_USERS:
        raise ApiError(409, f"Канал заполнен (максимум {MAX_VOICE_USERS} человек)")
    await leave_voice(uid)
    existing = voice_participants(cid)
    voice_states.setdefault(cid, set()).add(uid)
    user_voice[uid] = cid
    flags = {"muted": bool(d.get("muted")), "deafened": bool(d.get("deafened"))}
    voice_flags[uid] = flags
    await send_to(uid, ev("voice_state", {"channel_id": cid, "server_id": sid, "participants": existing}))
    await broadcast(recipients, ev("voice_join", {"channel_id": cid, "server_id": sid,
                                                  "user": user_pub(user), **flags}))


async def ws_voice_leave(user: dict, d: dict):
    await leave_voice(user["id"])


async def ws_voice_update(user: dict, d: dict):
    uid = user["id"]
    cid = user_voice.get(uid)
    if cid is None:
        return
    voice_flags[uid] = {"muted": bool(d.get("muted")), "deafened": bool(d.get("deafened"))}
    sid, recipients = await run(_channel_audience, cid)
    await broadcast(recipients, ev("voice_update", {"channel_id": cid, "server_id": sid,
                                                    "user_id": uid, **voice_flags[uid]}))


async def ws_webrtc_signal(user: dict, d: dict):
    uid = user["id"]
    to = to_int(d.get("to"), "to")
    cid = user_voice.get(uid)
    if cid is None or user_voice.get(to) != cid:
        raise ApiError(400, "Собеседник не находится в вашем голосовом канале")
    signal = d.get("signal")
    if not isinstance(signal, dict) or len(json.dumps(signal)) > 65536:
        raise ApiError(400, "Некорректный WebRTC-сигнал")
    await send_to(to, ev("webrtc_signal", {"from": uid, "channel_id": cid, "signal": signal}))


async def do_send_channel(uid, channel_id, content, reply_to, attachments, nonce=None) -> dict:
    out, recipients = await run(svc_create_channel_message, uid, channel_id, content, reply_to, attachments)
    if nonce:
        out["nonce"] = str(nonce)[:64]
    await broadcast(recipients, ev("channel_message", out))
    return out


async def do_send_dm(uid, dm_id, content, reply_to, attachments, nonce=None) -> dict:
    out, recipients = await run(svc_create_dm_message, uid, dm_id, content, reply_to, attachments)
    if nonce:
        out["nonce"] = str(nonce)[:64]
    await broadcast(recipients, ev("dm_message", out))
    return out


async def do_edit(uid, scope, mid, content) -> dict:
    payload, recipients = await run(svc_edit, uid, scope, mid, content)
    await broadcast(recipients, ev("edit_message", payload))
    return payload


async def do_delete(uid, scope, mid) -> dict:
    payload, recipients = await run(svc_delete, uid, scope, mid)
    await broadcast(recipients, ev("delete_message", payload))
    return payload


async def do_react(uid, scope, mid, emoji) -> dict:
    added, payload, recipients = await run(svc_react, uid, scope, mid, emoji)
    await broadcast(recipients, ev("reaction_add" if added else "reaction_remove", payload))
    return {"added": added, "reactions": payload["reactions"]}


def _scope(d: dict) -> str:
    scope = d.get("scope", "channel")
    if scope not in ("channel", "dm"):
        raise ApiError(400, "scope: channel или dm")
    return scope


async def ws_ping(user: dict, d: dict):
    await send_to(user["id"], ev("pong", {}))


async def ws_channel_message(user: dict, d: dict):
    await do_send_channel(user["id"], d.get("channel_id"), d.get("content"), d.get("reply_to"),
                          d.get("attachments"), d.get("nonce"))


async def ws_dm_message(user: dict, d: dict):
    await do_send_dm(user["id"], d.get("dm_id"), d.get("content"), d.get("reply_to"),
                     d.get("attachments"), d.get("nonce"))


async def ws_edit_message(user: dict, d: dict):
    await do_edit(user["id"], _scope(d), to_int(d.get("message_id"), "message_id"), d.get("content"))


async def ws_delete_message(user: dict, d: dict):
    await do_delete(user["id"], _scope(d), to_int(d.get("message_id"), "message_id"))


async def ws_reaction_add(user: dict, d: dict):
    await do_react(user["id"], _scope(d), to_int(d.get("message_id"), "message_id"), d.get("emoji"))


async def ws_typing(user: dict, d: dict):
    uid = user["id"]
    recipients, ctx = await run(svc_typing_targets, uid, d)
    payload = {"user_id": uid, "username": user["username"], **ctx}
    await broadcast([r for r in recipients if r != uid], ev("typing", payload))


async def ws_presence(user: dict, d: dict):
    status = d.get("status")
    if status not in STATUSES:
        raise ApiError(400, "Неизвестный статус")
    await run(svc_update_profile, user["id"], None, None, status)
    await announce_presence(user["id"])


HANDLERS = {
    "ping": ws_ping,
    "channel_message": ws_channel_message,
    "dm_message": ws_dm_message,
    "edit_message": ws_edit_message,
    "delete_message": ws_delete_message,
    "reaction_add": ws_reaction_add,
    "typing": ws_typing,
    "presence": ws_presence,
    "voice_join": ws_voice_join,
    "voice_leave": ws_voice_leave,
    "voice_update": ws_voice_update,
    "webrtc_signal": ws_webrtc_signal,
}


async def dispatch(user: dict, msg: dict):
    etype = msg.get("type")
    data = msg.get("data")
    if not isinstance(data, dict):
        data = {}
    handler = HANDLERS.get(etype)
    if handler is None:
        return
    try:
        await handler(user, data)
    except ApiError as e:
        await send_to(user["id"], ev("error", {"event": etype, "detail": e.detail, "status": e.status}))
    except Exception:
        log.exception("Ошибка в обработчике WS-события %s", etype)
        await send_to(user["id"], ev("error", {"event": etype, "detail": "Внутренняя ошибка сервера", "status": 500}))


@asynccontextmanager
async def lifespan(app_: FastAPI):
    init_db()
    yield


app = FastAPI(title="BazCord", lifespan=lifespan)
app.add_middleware(CORSMiddleware, allow_origins=["*"], allow_methods=["*"], allow_headers=["*"])


@app.exception_handler(ApiError)
async def api_error_handler(request, exc: ApiError):
    return JSONResponse(status_code=exc.status, content={"detail": exc.detail})


@app.exception_handler(RequestValidationError)
async def validation_error_handler(request, exc: RequestValidationError):
    errs = exc.errors()
    field = ".".join(str(x) for x in errs[0].get("loc", [])[1:]) if errs else ""
    return JSONResponse(status_code=422, content={"detail": "Некорректные данные" + (f" (поле: {field})" if field else "")})


class RegisterIn(BaseModel):
    username: str
    password: str


class LoginIn(BaseModel):
    username: str
    password: str


class ProfileIn(BaseModel):
    avatar_url: Optional[str] = None
    bio: Optional[str] = None
    status: Optional[str] = None


class PasswordIn(BaseModel):
    old_password: str
    new_password: str


class UsernameIn(BaseModel):
    new_username: str
    password: str


class DeleteIn(BaseModel):
    password: str


class ServerIn(BaseModel):
    name: str
    icon_url: str = ""


class JoinIn(BaseModel):
    code: str


class ChannelIn(BaseModel):
    name: str
    type: str = "text"


class MessageIn(BaseModel):
    content: str = ""
    reply_to: Optional[int] = None
    attachments: List[Dict[str, Any]] = Field(default_factory=list)


class EditIn(BaseModel):
    content: str


class ReactIn(BaseModel):
    emoji: str


class FriendRequestIn(BaseModel):
    username: str


class FriendAcceptIn(BaseModel):
    user_id: int


class UploadIn(BaseModel):
    name: str
    mime: str = "application/octet-stream"
    data: str


@app.get("/")
def index():
    if INDEX_PATH.exists():
        return FileResponse(str(INDEX_PATH), media_type="text/html", headers={"Cache-Control": "no-cache"})
    return HTMLResponse("<h1>BazCord</h1><p>Файл index.html не найден рядом с main.py.</p>", status_code=404)


@app.get("/health")
def health():
    return {"ok": True}


@app.post("/register")
async def register(body: RegisterIn, request: Request):
    row, joined = await run(svc_register, body.username, body.password)
    token, jti = make_token(row["id"])
    ip, ua = _client_meta(request)
    await run(create_session, jti, row["id"], ip, ua)
    if joined:
        await broadcast(joined[1], ev("member_join", {"server_id": joined[0], "user": user_with_presence(row)}))
    return {"token": token, "user": user_self(row)}


@app.post("/login")
async def login(body: LoginIn, request: Request):
    row = await run(svc_login, body.username, body.password)
    token, jti = make_token(row["id"])
    ip, ua = _client_meta(request)
    await run(create_session, jti, row["id"], ip, ua)
    return {"token": token, "user": user_self(row)}


@app.get("/me")
def me(user: dict = Depends(current_user)):
    return user_self(user)


@app.patch("/me")
async def patch_me(body: ProfileIn, user: dict = Depends(current_user)):
    uid = user["id"]
    row = await run(svc_update_profile, uid, body.avatar_url, body.bio, body.status)
    related = await run(get_related, uid)
    await broadcast(related | {uid}, ev("user_update", user_with_presence(row)))
    if body.status is not None:
        await announce_presence(uid)
    return user_self(row)


@app.post("/me/password")
async def change_password(body: PasswordIn, user: dict = Depends(current_user)):
    await run(svc_change_password, user["id"], body.old_password, body.new_password)
    return {"ok": True}


@app.post("/me/username")
async def change_username(body: UsernameIn, user: dict = Depends(current_user)):
    row = await run(svc_change_username, user["id"], body.new_username, body.password)
    related = await run(get_related, user["id"])
    await broadcast(related | {user["id"]}, ev("user_update", user_with_presence(row)))
    return user_self(row)


@app.get("/me/sessions")
def get_sessions(user: dict = Depends(current_user)):
    sessions = list_sessions(user["id"])
    return {"current": user["_jti"], "sessions": sessions}


@app.delete("/me/sessions/{jti}")
async def kill_session(jti: str, user: dict = Depends(current_user)):
    if jti == user["_jti"]:
        raise ApiError(400, "Нельзя удалить текущую сессию через этот метод — используй выход")
    await run(delete_session, user["id"], jti)
    ws = active_connections.get(user["id"])
    if ws and ws_tokens.get(user["id"]) == jti:
        try:
            await ws.close(code=4002)
        except Exception:
            pass
    return {"ok": True}


@app.delete("/me")
async def delete_me(body: DeleteIn, user: dict = Depends(current_user)):
    uid = user["id"]
    await run(svc_delete_account, uid, body.password)
    if uid in active_connections:
        try:
            await active_connections[uid].close(code=4002)
        except Exception:
            pass
    return {"ok": True}


@app.post("/logout")
async def logout(user: dict = Depends(current_user)):
    uid = user["id"]
    await run(revoke_token, user["_jti"], user["_exp"])
    await run(delete_session, uid, user["_jti"])
    ws = active_connections.get(uid)
    if ws is not None and ws_tokens.get(uid) == user["_jti"]:
        try:
            await ws.close(code=4002)
        except Exception:
            pass
    return {"ok": True}


@app.get("/servers")
def list_servers(user: dict = Depends(current_user)):
    return svc_list_servers(user["id"])


@app.post("/servers")
async def create_server(body: ServerIn, user: dict = Depends(current_user)):
    return await run(svc_create_server, user["id"], body.name, body.icon_url)


@app.post("/servers/join")
async def join_server(body: JoinIn, user: dict = Depends(current_user)):
    detail, is_new, user_row, recipients = await run(svc_join_server, user["id"], body.code)
    if is_new:
        await broadcast(recipients, ev("member_join", {"server_id": detail["id"], "user": user_with_presence(user_row)}))
    detail["voice_states"] = {str(ch["id"]): voice_participants(ch["id"])
                              for ch in detail["channels"] if ch["id"] in voice_states}
    return detail


@app.get("/servers/{server_id}")
async def get_server(server_id: int, user: dict = Depends(current_user)):
    def q():
        with db() as c:
            return server_detail(c, user["id"], server_id)
    detail = await run(q)
    detail["voice_states"] = {str(ch["id"]): voice_participants(ch["id"])
                              for ch in detail["channels"] if ch["id"] in voice_states}
    return detail


@app.post("/servers/{server_id}/channels")
async def create_channel(server_id: int, body: ChannelIn, user: dict = Depends(current_user)):
    channel, recipients = await run(svc_create_channel, user["id"], server_id, body.name, body.type)
    await broadcast(recipients, ev("channel_create", {"server_id": server_id, "channel": channel}))
    return channel


@app.get("/channels/{channel_id}/messages")
def channel_messages(channel_id: int, limit: int = Query(50, ge=1, le=100), before: Optional[int] = None,
                     user: dict = Depends(current_user)):
    with db() as c:
        get_channel_checked(c, channel_id, user["id"])
        return fetch_messages(c, "channel", channel_id, limit, before)


@app.post("/channels/{channel_id}/messages")
async def post_channel_message(channel_id: int, body: MessageIn, user: dict = Depends(current_user)):
    return await do_send_channel(user["id"], channel_id, body.content, body.reply_to, body.attachments)


@app.patch("/messages/{message_id}")
async def patch_message(message_id: int, body: EditIn, user: dict = Depends(current_user)):
    return await do_edit(user["id"], "channel", message_id, body.content)


@app.delete("/messages/{message_id}")
async def delete_message(message_id: int, user: dict = Depends(current_user)):
    return await do_delete(user["id"], "channel", message_id)


@app.post("/messages/{message_id}/react")
async def react_message(message_id: int, body: ReactIn, user: dict = Depends(current_user)):
    return await do_react(user["id"], "channel", message_id, body.emoji)


@app.get("/friends")
def list_friends(user: dict = Depends(current_user)):
    return svc_friends_list(user["id"])


@app.post("/friends/request")
async def friend_request(body: FriendRequestIn, user: dict = Depends(current_user)):
    res = await run(svc_friend_request, user["id"], body.username)
    me_pub = user_with_presence(user)
    if res["status"] == "pending":
        await send_to(res["target_id"], ev("friend_request", {"user": me_pub}))
    else:
        await send_to(res["target_id"], ev("friend_accept", {"user": me_pub}))
    return {"status": res["status"], "user": res["user"]}


@app.post("/friends/accept")
async def friend_accept(body: FriendAcceptIn, user: dict = Depends(current_user)):
    other = await run(svc_friend_accept, user["id"], body.user_id)
    await send_to(other["id"], ev("friend_accept", {"user": user_with_presence(user)}))
    return {"status": "accepted", "user": user_with_presence(other)}


@app.delete("/friends/{user_id}")
async def friend_remove(user_id: int, user: dict = Depends(current_user)):
    await run(svc_friend_remove, user["id"], user_id)
    await send_to(user_id, ev("friend_remove", {"user_id": user["id"]}))
    return {"ok": True}


@app.get("/dms")
def list_dms(user: dict = Depends(current_user)):
    return svc_list_dms(user["id"])


@app.post("/dm/{user_id}")
async def open_dm(user_id: int, user: dict = Depends(current_user)):
    return await run(svc_open_dm, user["id"], user_id)


@app.get("/dm/{dm_id}/messages")
def dm_messages(dm_id: int, limit: int = Query(50, ge=1, le=100), before: Optional[int] = None,
                user: dict = Depends(current_user)):
    with db() as c:
        get_dm_checked(c, dm_id, user["id"])
        return fetch_messages(c, "dm", dm_id, limit, before)


@app.post("/dm/{dm_id}/messages")
async def post_dm_message(dm_id: int, body: MessageIn, user: dict = Depends(current_user)):
    return await do_send_dm(user["id"], dm_id, body.content, body.reply_to, body.attachments)


@app.patch("/dm_messages/{message_id}")
async def patch_dm_message(message_id: int, body: EditIn, user: dict = Depends(current_user)):
    return await do_edit(user["id"], "dm", message_id, body.content)


@app.delete("/dm_messages/{message_id}")
async def delete_dm_message(message_id: int, user: dict = Depends(current_user)):
    return await do_delete(user["id"], "dm", message_id)


@app.post("/dm_messages/{message_id}/react")
async def react_dm_message(message_id: int, body: ReactIn, user: dict = Depends(current_user)):
    return await do_react(user["id"], "dm", message_id, body.emoji)


@app.post("/upload")
async def upload(body: UploadIn, user: dict = Depends(current_user)):
    return await run(svc_upload, user["id"], body.name, body.mime, body.data)


@app.get("/files/{file_id}")
def download_file(file_id: str):
    with db() as c:
        row = c.execute("SELECT name, mime, data FROM files WHERE id=?", (file_id,)).fetchone()
    if not row:
        raise HTTPException(404, "Файл не найден")
    mime = row["mime"] if MIME_RE.fullmatch(row["mime"] or "") else "application/octet-stream"
    kind = mime.split("/")[0]
    if kind not in ("image", "video", "audio"):
        mime = "application/octet-stream"
    inline = kind in ("image", "video", "audio") and mime != "image/svg+xml"
    headers = {
        "Content-Disposition": f"{'inline' if inline else 'attachment'}; filename*=UTF-8''{quote(row['name'])}",
        "X-Content-Type-Options": "nosniff",
        "Content-Security-Policy": "default-src 'none'; sandbox",
        "Cache-Control": "public, max-age=31536000, immutable",
    }
    return Response(content=bytes(row["data"]), media_type=mime, headers=headers)


@app.websocket("/ws/{token}")
async def websocket_endpoint(ws: WebSocket, token: str):
    await ws.accept()
    res = await run(decode_token, token)
    if not res:
        await ws.close(code=4401)
        return
    user, payload = res
    uid = user["id"]

    old = active_connections.get(uid)
    active_connections[uid] = ws
    ws_tokens[uid] = payload.get("jti", "")
    if old is not None:
        try:
            await old.close(code=4001)
        except Exception:
            pass
    await leave_voice(uid)

    try:
        await run(touch_session, payload.get("jti", ""))
        cids = await run(voice_channel_ids, uid)
        voice = {str(cid): voice_participants(cid) for cid in cids if cid in voice_states}
        await ws.send_text(ev("ready", {"user": user_self(user), "voice_states": voice, "ice_servers": ICE_SERVERS}))
        await announce_presence(uid)

        while True:
            raw = await ws.receive_text()
            try:
                msg = json.loads(raw)
            except ValueError:
                continue
            if isinstance(msg, dict):
                await dispatch(user, msg)
    except Exception as e:
        if type(e).__name__ not in ("WebSocketDisconnect", "ConnectionClosedOK", "ConnectionClosedError", "RuntimeError"):
            log.warning("WS-соединение %s завершилось: %r", uid, e)
    finally:
        if active_connections.get(uid) is ws:
            try:
                await leave_voice(uid)
                active_connections.pop(uid, None)
                ws_tokens.pop(uid, None)
                await announce_presence(uid)
            except Exception:
                log.exception("Ошибка при закрытии WS-соединения %s", uid)


if __name__ == "__main__":
    import uvicorn

    uvicorn.run(app, host="0.0.0.0", port=int(os.environ.get("PORT", "8000")))
