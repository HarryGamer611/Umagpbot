import os
import io
import re
import json
import math
import time
import random
import hashlib
import asyncio
import logging
import zipfile
from difflib import SequenceMatcher
from urllib.parse import quote, urljoin
from datetime import datetime, timezone, timedelta
from email.utils import parsedate_to_datetime

import aiohttp
import feedparser
from bs4 import BeautifulSoup
from deep_translator import GoogleTranslator
from dotenv import load_dotenv
from google import genai
from google.genai import types
from PIL import Image, ImageDraw, ImageFont, ImageOps, ImageFilter

import discord
from discord import app_commands
from discord.ext import commands, tasks

load_dotenv()
logging.basicConfig(level=logging.INFO, format="[%(levelname)s] %(message)s")
log = logging.getLogger("umagp")

# ================= CẤU HÌNH CƠ BẢN =================
VN_TZ = timezone(timedelta(hours=7))

DISCORD_TOKEN = os.getenv("DISCORD_TOKEN", "").strip()
GEMINI_API_KEY = os.getenv("GEMINI_API_KEY", "").strip()
GEMINI_MODEL = os.getenv("GEMINI_MODEL", "gemini-3.5-flash-lite").strip()

NEWS_CHANNEL_ID = int(os.getenv("NEWS_CHANNEL_ID", "0") or 0)
GUILD_ID = int(os.getenv("GUILD_ID", "0") or 0)
PING_ROLE_ID = os.getenv("PING_ROLE_ID", "").strip()

X_ENG_RSS_URL = os.getenv("X_ENG_RSS_URL", "").strip()
X_JP_RSS_URL = os.getenv("X_JP_RSS_URL", "").strip()
FB_RSS_URL = os.getenv("FB_RSS_URL", "").strip()

POLL_MINUTES = int(os.getenv("POLL_MINUTES", "10") or 10)
MAX_ARTICLE_AGE_HOURS = 72
MAX_POSTS_PER_CYCLE = int(os.getenv("MAX_POSTS_PER_CYCLE", "3") or 3)

FALLBACK_BANNER = os.getenv(
    "FALLBACK_BANNER",
    "https://shared.fastly.steamstatic.com/store_item_assets/steam/apps/3224770/header.jpg",
).strip()

DB_FILE = "seen_news.json"
USER_DB_FILE = "user_data.json"
GACHA_CACHE_DIR = "gacha_cache"

ai_client = genai.Client(api_key=GEMINI_API_KEY) if GEMINI_API_KEY else None

# ================= TỪ KHÓA & DANH SÁCH 7 NGUỒN =================
UMAMUSUME_KEYWORDS = [
    "umamusume", "uma musume", "pretty derby", "uma ", "cygames",
    "tracen", "gold ship", "oguri", "special week", "kitasan",
    "tokai teio", "mejiro", "rice shower", "haru urara", "satono",
    "symboli", "daiwa scarlet", "vodka", "agnes tachyon", "manhattan cafe",
    "still in love", "gentildonna", "orfevre", "almond eye", "katsuragi",
    "daiichi ruby", "twin turbo", "mr. c.b",
]

EVENT_KEYWORDS = (
    "event", "champions meeting", "story event", "campaign", "login bonus",
    "legend race", "cup", "anniversary", "festival", "challenge", "mission",
    "showcase", "limited", "release", "update", "maintenance",
)

SOURCES = [
    {
        "id": "uma-official",
        "name": "Umamusume Official News",
        "type": "web_official",
        "lang": "en",
        "url": "https://umamusume.com/news/",
    },
    {
        "id": "game8-uma",
        "name": "Game8 Umamusume",
        "type": "web_game8",
        "lang": "en",
        "url": "https://game8.co/games/Umamusume-Pretty-Derby/archives/535883",
    },
    {
        "id": "yt-nosoydarku",
        "name": "YouTube • @nosoydarku",
        "type": "youtube",
        "lang": "en",
        "url": "https://www.youtube.com/@nosoydarku/shorts",
        "keyword_filter": UMAMUSUME_KEYWORDS,
    },
    {
        "id": "yt-atlasum4",
        "name": "YouTube • @AtlasUM4",
        "type": "youtube",
        "lang": "en",
        "url": "https://www.youtube.com/@AtlasUM4/shorts",
    },
    {
        "id": "x-umamusume-eng",
        "name": "X • @umamusume_eng",
        "type": "x",
        "handle": "umamusume_eng",
        "lang": "en",
        "url": X_ENG_RSS_URL or "https://x.com/umamusume_eng",
    },
    {
        "id": "x-uma-musu",
        "name": "X • @uma_musu (JP)",
        "type": "x",
        "handle": "uma_musu",
        "lang": "ja",
        "url": X_JP_RSS_URL or "https://x.com/uma_musu",
    },
    {
        "id": "fb-umamusume-eng",
        "name": "Facebook • Umamusume EN",
        "type": "facebook",
        "lang": "en",
        "url": FB_RSS_URL or "https://news.google.com/rss/search?q=site:facebook.com/umamusume.eng&hl=en-US&gl=US&ceid=US:en",
        "display_url": "https://www.facebook.com/umamusume.eng/",
    },
]

SOURCE_CHOICES = [
    app_commands.Choice(name="Umamusume Official News", value="uma-official"),
    app_commands.Choice(name="Game8 Umamusume", value="game8-uma"),
    app_commands.Choice(name="YouTube • @nosoydarku", value="yt-nosoydarku"),
    app_commands.Choice(name="YouTube • @AtlasUM4", value="yt-atlasum4"),
    app_commands.Choice(name="X • @umamusume_eng", value="x-umamusume-eng"),
    app_commands.Choice(name="X • @uma_musu (JP)", value="x-uma-musu"),
    app_commands.Choice(name="Facebook • Umamusume EN", value="fb-umamusume-eng"),
]

NITTER_MIRRORS = [
    "https://xcancel.com",
    "https://nitter.net",
    "https://nitter.poast.org",
    "https://nitter.privacydev.net",
]

YT_CHANNEL_CACHE: dict[str, str] = {}

HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
        "AppleWebKit/537.36 (KHTML, like Gecko) "
        "Chrome/126.0.0.0 Safari/537.36"
    ),
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,image/webp,*/*;q=0.8",
    "Accept-Language": "en-US,en;q=0.9",
}

# ================= CẤU HÌNH UMAPYOI API & TRẠNG THÁI MINI-GAME =================
UMAPYOI_BASE = "https://umapyoi.net/api/v1"
UMAPYOI_CHAR_CACHE: dict = {"ts": 0.0, "items": []}
UMAPYOI_IMG_URL_CACHE: dict[str, str] = {}
_BDAY_FAIL_STATE: dict = {"date": "", "count": 0}
ACTIVE_RACES: set[int] = set()

_MONTH_MAP = {
    "jan": 1, "feb": 2, "mar": 3, "apr": 4, "may": 5, "jun": 6,
    "jul": 7, "aug": 8, "sep": 9, "oct": 10, "nov": 11, "dec": 12,
}

# ================= POOL GACHA (TỰ ĐỘNG ĐỒNG BỘ TỪ UMAPYOI API + DỰ PHÒNG) =================
DEFAULT_POOL_3STAR = [
    "Special Week", "Silence Suzuka", "Tokai Teio", "Maruzensky", "Oguri Cap",
    "Taiki Shuttle", "Mejiro McQueen", "Symboli Rudolf", "Rice Shower", "TM Opera O",
    "Seiun Sky", "Narita Brian", "Tamamo Cross", "Kitasan Black", "Satono Diamond",
    "Fine Motion", "Curren Chan", "Mihono Bourbon", "Biwa Hayahide", "Manhattan Cafe",
    "Daiichi Ruby", "Gentildonna", "Orfevre", "Narita Taishin", "Smart Falcon",
    "Hishi Amazon", "Fuji Kiseki", "Gold City", "Meisho Doto", "Eishin Flash",
    "Kawakami Princess", "Tosen Jordan", "Admire Vega", "Air Shakur", "Sweep Tosho",
    "Ines Fujin", "Copano Rickey", "Seeking the Pearl", "Aston Machan", "Yamanin Zephyr",
    "Nakayama Festa", "Wonder Acute", "Zenno Rob Roy", "Hokko Tarumae", "Symboli Kris S",
    "Tanino Gimlet", "Mr. C.B.", "Sakura Laurel", "Neo Universe", "Hishi Miracle",
    "Jungle Pocket", "Katsuragi Ace", "Sirius Symboli", "Tap Dance City", "Mejiro Ramonu",
    "Narita Top Road", "Satono Crown", "Cheval Grand", "Vivlos", "Duramente",
    "Verxina", "Rhein Kraft", "Cesario", "Air Messiah", "Daring Tact",
    "Dantsu Flame", "Still in Love", "Dream Journey", "Buena Vista", "Almond Eye",
    "Chrono Genesis", "Loves Only You", "Gran Alegria", "Sounds of Earth", "Win Variation",
    "K.S. Miracle", "Calstone Light O", "Transcend", "Espoir City", "Furioso",
    "North Flight", "Marvelous Sunday", "Bubble Gum Fellow", "No Reason", "Royce and Royce",
]

POOL_2STAR = [
    "Gold Ship", "Daiwa Scarlet", "Vodka", "Grass Wonder", "El Condor Pasa",
    "Mayano Top Gun", "Super Creek", "Air Groove", "Mejiro Ryan", "Agnes Digital",
    "Matikanetannhauser", "Mejiro Palmer", "Daitaku Helios", "Mejiro Ardan", "Mejiro Bright",
    "Yukino Bijin", "Inari One", "Yaeno Muteki", "Bamboo Memory", "Nishino Flower",
]

POOL_1STAR = [
    "Haru Urara", "Agnes Tachyon", "Sakura Bakushin O", "Winning Ticket", "Matikanefukukitaru",
    "King Halo", "Nice Nature", "Mejiro Dober", "Twin Turbo", "Ikuno Dictus",
    "Tsurumaru Tsuyoshi", "Biko Pegasus", "Hishi Akebono", "Shinko Windy", "Sakura Chiyono O",
]

POOL_3STAR: list[str] = list(DEFAULT_POOL_3STAR)
ALL_GACHA_POOL: list[str] = POOL_3STAR + POOL_2STAR + POOL_1STAR

NPC_NAME_BLOCKLIST = (
    "tazuna", "hayakawa", "akikawa", "yayoi", "kiryuin", "kashimoto",
    "light hello", "mei satake", "ryoka tsurugi", "etsuko otonashi",
    "sasami anshinzawa", "sugar lights", "tucker bryne", "sonoda",
    "trainer", "director",
)

POOL_SYNC_INFO: dict = {
    "synced": False,
    "source": "Danh sách dự phòng (chưa đồng bộ API)",
    "last_sync": "Chưa có",
    "raw_api_count": 0,
    "npc_filtered": 0,
    "no_img_filtered": 0,
    "error": None,
}

# ================= LƯU TRỮ DB TIN TỨC & USER DATA =================
def load_db() -> dict:
    default = {
        "initialized": False,
        "seen": [],
        "recent_texts": [],
        "likes": {},
        "archive": [],
        "settings": {
            "disabled_sources": [],
            "auto_thread": False,
            "auto_digest": False,
            "digest_hour": 20,
            "last_digest_date": "",
            "auto_birthday": True,
            "last_birthday_date": "",
            "admin_log_channel_id": 0,
        },
    }
    if not os.path.exists(DB_FILE):
        return default
    try:
        with open(DB_FILE, "r", encoding="utf-8") as f:
            data = json.load(f)
        for k, v in default.items():
            data.setdefault(k, v)
        for sk, sv in default["settings"].items():
            data["settings"].setdefault(sk, sv)
        return data
    except Exception:
        return default

def save_db(data: dict):
    data["seen"] = data.get("seen", [])[-500:]
    data["recent_texts"] = data.get("recent_texts", [])[-60:]
    data["archive"] = data.get("archive", [])[-60:]
    likes = data.get("likes", {})
    if len(likes) > 400:
        keep_keys = list(likes.keys())[-400:]
        data["likes"] = {k: likes[k] for k in keep_keys}
    with open(DB_FILE, "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False, indent=2)

def load_users() -> dict:
    if not os.path.exists(USER_DB_FILE):
        return {}
    try:
        with open(USER_DB_FILE, "r", encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return {}

def save_users(users: dict):
    with open(USER_DB_FILE, "w", encoding="utf-8") as f:
        json.dump(users, f, ensure_ascii=False, indent=2)

def get_user_profile(users: dict, user_id: int) -> dict:
    uid = str(user_id)
    if uid not in users:
        users[uid] = {
            "carats": 15000,
            "pulls": 0,
            "ssr_count": 0,
            "last_daily": "",
            "quiz_score": 0,
            "quiz_played": 0,
            "bookmarks": [],
            "owned_chars": [],
        }
    else:
        users[uid].setdefault("carats", 15000)
        users[uid].setdefault("pulls", 0)
        users[uid].setdefault("ssr_count", 0)
        users[uid].setdefault("last_daily", "")
        users[uid].setdefault("quiz_score", 0)
        users[uid].setdefault("quiz_played", 0)
        users[uid].setdefault("bookmarks", [])
        users[uid].setdefault("owned_chars", [])
    return users[uid]

def get_target_channel_id(db: dict) -> int:
    return int(db.get("settings", {}).get("news_channel_id") or NEWS_CHANNEL_ID or 0)

def get_ping_role_id(db: dict) -> str:
    settings = db.get("settings", {})
    if "ping_role_id" in settings:
        return str(settings["ping_role_id"]).strip()
    return PING_ROLE_ID

def get_admin_log_channel_id(db: dict) -> int:
    return int(db.get("settings", {}).get("admin_log_channel_id") or 0)

# ================= TIỆN ÍCH VĂN BẢN & CHỐNG TRÙNG =================
def normalize_for_compare(text: str) -> str:
    text = text.lower()
    text = re.sub(r"https?://\S+", "", text)
    text = re.sub(r"#\w+|@\w+", "", text)
    text = re.sub(r"[^\w\s]", " ", text)
    return re.sub(r"\s+", " ", text).strip()

def is_duplicate_content(new_text: str, recent_texts: list[str]) -> bool:
    norm_new = normalize_for_compare(new_text)
    if len(norm_new) < 10:
        return False
    new_words = {w for w in norm_new.split() if len(w) > 2}

    for old in recent_texts:
        norm_old = normalize_for_compare(old)
        if not norm_old:
            continue
        if SequenceMatcher(None, norm_new, norm_old).ratio() >= 0.58:
            return True
        old_words = {w for w in norm_old.split() if len(w) > 2}
        if new_words and old_words:
            overlap = len(new_words & old_words) / min(len(new_words), len(old_words))
            if overlap >= 0.55:
                return True
    return False

def is_junk_title(title: str) -> bool:
    low = title.lower().strip()
    junk_exact = {
        "umamusume: pretty derby - facebook",
        "umamusume: pretty derby | facebook",
        "umamusume: pretty derby",
        "facebook",
        "x",
    }
    return low in junk_exact or len(low) < 8

def clean_text(text: str) -> str:
    if not text:
        return ""
    soup = BeautifulSoup(text, "html.parser")
    cleaned = soup.get_text(separator=" ", strip=True)
    cleaned = re.sub(r"https?://\S+", "", cleaned)
    return re.sub(r"\s+", " ", cleaned).strip()

def strip_hashtags(text: str) -> str:
    no_tags = re.sub(r"#\S+", "", text)
    return re.sub(r"\s+", " ", no_tags).strip() or text.strip()

def trim_sentences(text: str, max_chars: int = 800) -> str:
    text = text.strip()
    if len(text) <= max_chars:
        return text
    cut = text[:max_chars]
    last_end = max(cut.rfind(". "), cut.rfind("! "), cut.rfind("? "), cut.rfind("。"))
    if last_end > max_chars // 2:
        return cut[: last_end + 1].strip()
    return cut.rsplit(" ", 1)[0].strip() + "..."

def is_bad_image(url: str) -> bool:
    if not url or not url.startswith("http"):
        return True
    bad = [
        "googleusercontent.com", "gstatic.com", "news.google.com",
        "favicon", "gravatar", "pixel", "emoji", "blank.gif", "profile_images",
    ]
    lower = url.lower()
    return any(p in lower for p in bad)

def detect_category(title: str, body: str, source_type: str) -> tuple[str, int]:
    hay = f"{title} {body}".lower()
    if any(k in hay for k in ["maintenance", "compensation", "bug", "known issue", "emergency", "error"]):
        return "🚨 Bảo trì / Lưu ý", 0xE67E22
    if any(k in hay for k in ["scout", "banner", "trainee", "support card", "ssr", "gacha", "pick up"]):
        return "🎰 Banner / Scout", 0xD71920
    if any(k in hay for k in ["story event", "champions meeting", "cup", "campaign", "login bonus", "carats", "anniversary", "event"]):
        return "🎉 Sự kiện", 0xD71920
    if source_type == "youtube":
        return "🎬 Video / Shorts", 0xFF0033
    return "📰 Tin mới", 0xD71920

def parse_entry_date(entry) -> datetime | None:
    for key in ("published", "updated"):
        val = entry.get(key)
        if val:
            try:
                dt = parsedate_to_datetime(val)
                return dt if dt.tzinfo else dt.replace(tzinfo=timezone.utc)
            except Exception:
                try:
                    dt = datetime.fromisoformat(val.replace("Z", "+00:00"))
                    return dt if dt.tzinfo else dt.replace(tzinfo=timezone.utc)
                except Exception:
                    pass
    if entry.get("published_parsed"):
        try:
            return datetime.fromtimestamp(time.mktime(entry.published_parsed), tz=timezone.utc)
        except Exception:
            pass
    return None

def parse_json_safe(raw: str):
    if not raw:
        return None
    text = raw.strip()
    text = re.sub(r"^```(?:json)?\s*", "", text, flags=re.I)
    text = re.sub(r"\s*```$", "", text)
    try:
        return json.loads(text)
    except Exception:
        m = re.search(r"\{.*\}", text, flags=re.S)
        if m:
            try:
                return json.loads(m.group(0))
            except Exception:
                return None
    return None

# ================= TIỆN ÍCH GỌI UMAPYOI API & ĐỒNG BỘ POOL =================
def _as_list(data) -> list:
    if isinstance(data, list):
        return data
    if isinstance(data, dict):
        for k in ("data", "items", "results", "characters", "events", "gacha", "news", "supports"):
            if isinstance(data.get(k), list):
                return data[k]
        return [data]
    return []

def _pick(obj: dict, *keys, default: str = "") -> str:
    if not isinstance(obj, dict):
        return default
    for k in keys:
        val = obj.get(k)
        if val is not None and str(val).strip():
            return str(val).strip()
    return default

def _norm_char_key(name: str) -> str:
    return re.sub(r"[^a-z0-9]+", "", name.lower())

def _looks_like_image_url(url: str) -> bool:
    low = url.lower()
    if re.search(r"\.(png|jpg|jpeg|webp|gif)(\?|$)", low):
        return True
    return any(tok in low for tok in ("/image", "/images", "/img", "/media", "/thumb", "/banner", "/portrait", "gametora"))

def _extract_image_url(obj, strict_url: bool = False) -> str | None:
    if isinstance(obj, str):
        val = obj.strip()
        if val.startswith("/"):
            val = urljoin("https://umapyoi.net", val)
        if val.startswith("http") and not is_bad_image(val):
            if not strict_url or _looks_like_image_url(val):
                return val
        return None
    if isinstance(obj, list):
        for it in obj:
            found = _extract_image_url(it, strict_url=strict_url)
            if found:
                return found
    elif isinstance(obj, dict):
        for k in ("thumb_img", "image", "image_url", "card_img", "portrait", "banner", "icon", "img", "src"):
            if k in obj:
                found = _extract_image_url(obj[k], strict_url=False)
                if found:
                    return found
        if "url" in obj:
            found = _extract_image_url(obj["url"], strict_url=True)
            if found:
                return found
        for v in obj.values():
            found = _extract_image_url(v, strict_url=True)
            if found:
                return found
    return None

def _is_npc_character(ch: dict) -> bool:
    cat_en = _pick(ch, "category_label_en", "category_en").lower()
    cat_jp = _pick(ch, "category_label", "category")
    if cat_en == "umamusume" or cat_jp == "ウマ娘":
        return False
    if cat_en and any(k in cat_en for k in ("tracen", "staff", "other", "npc", "trainer", "director", "relation")):
        return True
    if cat_jp and any(k in cat_jp for k in ("関係者", "その他", "トレーナー", "学園")):
        return True

    gid = _pick(ch, "game_id")
    if gid.isdigit() and int(gid) >= 9000:
        return True

    name_low = f"{_pick(ch, 'name_en', 'name')} {_pick(ch, 'name_en_internal')}".lower()
    return any(npc in name_low for npc in NPC_NAME_BLOCKLIST)

def _format_api_time(val) -> str:
    if not val:
        return "Chưa rõ"
    try:
        if isinstance(val, (int, float)) or str(val).isdigit():
            ts = int(val)
            if ts > 10**12:
                ts //= 1000
            return f"<t:{ts}:f> (<t:{ts}:R>)"
        dt = datetime.fromisoformat(str(val).replace("Z", "+00:00"))
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        ts = int(dt.timestamp())
        return f"<t:{ts}:f> (<t:{ts}:R>)"
    except Exception:
        return str(val)

async def umapyoi_get_raw(session: aiohttp.ClientSession, path: str) -> tuple[object | None, str | None]:
    url = f"{UMAPYOI_BASE}/{path.lstrip('/')}"
    try:
        async with session.get(url, headers=HEADERS, timeout=aiohttp.ClientTimeout(total=10)) as resp:
            if resp.status != 200:
                msg = f"HTTP {resp.status} ({path})"
                log.warning(f"Umapyoi API {msg}")
                return None, msg
            data = await resp.json(content_type=None)
            return data, None
    except Exception as e:
        msg = f"{type(e).__name__}: {e}"
        log.warning(f"Umapyoi API error ({path}): {msg}")
        return None, msg

async def umapyoi_get(session: aiohttp.ClientSession, path: str):
    data, _ = await umapyoi_get_raw(session, path)
    return data

async def ensure_umapyoi_char_cache(session: aiohttp.ClientSession, force: bool = False) -> tuple[list, str | None]:
    now = time.time()
    if not force and UMAPYOI_CHAR_CACHE["items"] and now - UMAPYOI_CHAR_CACHE["ts"] <= 21600:
        return UMAPYOI_CHAR_CACHE["items"], None
    data, err = await umapyoi_get_raw(session, "character/list")
    if err:
        return UMAPYOI_CHAR_CACHE["items"], err
    items = _as_list(data)
    if items:
        UMAPYOI_CHAR_CACHE["items"] = items
        UMAPYOI_CHAR_CACHE["ts"] = now
    return items, None

async def sync_uma_pool_from_api(force: bool = False) -> dict:
    async with aiohttp.ClientSession() as session:
        items, err = await ensure_umapyoi_char_cache(session, force=force)

    now_str = datetime.now(VN_TZ).strftime("%H:%M %d/%m/%Y")
    if err and not items:
        POOL_SYNC_INFO.update({
            "last_sync": now_str,
            "error": err,
        })
        log.warning(f"Pool sync failed, keeping fallback ({len(ALL_GACHA_POOL)} Umas): {err}")
        return dict(POOL_SYNC_INFO)

    fixed_map = {_norm_char_key(n): n for n in (POOL_1STAR + POOL_2STAR)}
    seen_3star_keys: set[str] = set()
    api_3star: list[str] = []
    npc_filtered = 0
    no_img_filtered = 0

    for ch in items:
        if not isinstance(ch, dict):
            continue
        name = _pick(ch, "name_en", "name", "name_en_internal")
        if not name:
            continue
        if _is_npc_character(ch):
            npc_filtered += 1
            continue

        img_url = _extract_image_url(ch)
        if not img_url:
            no_img_filtered += 1
            continue

        key = _norm_char_key(name)
        if not key:
            continue

        if key in fixed_map:
            UMAPYOI_IMG_URL_CACHE[fixed_map[key]] = img_url
            continue

        if key not in seen_3star_keys:
            seen_3star_keys.add(key)
            api_3star.append(name)
            UMAPYOI_IMG_URL_CACHE[name] = img_url

    if len(api_3star) >= 20:
        POOL_3STAR[:] = sorted(api_3star)
        ALL_GACHA_POOL[:] = POOL_3STAR + POOL_2STAR + POOL_1STAR
        POOL_SYNC_INFO.update({
            "synced": True,
            "source": "Umapyoi API (Tự động)",
            "last_sync": now_str,
            "raw_api_count": len(items),
            "npc_filtered": npc_filtered,
            "no_img_filtered": no_img_filtered,
            "error": None,
        })
        log.info(
            f"Synced Uma pool from Umapyoi API: {len(ALL_GACHA_POOL)} total "
            f"({len(POOL_3STAR)} 3★, {len(POOL_2STAR)} 2★, {len(POOL_1STAR)} 1★; "
            f"raw={len(items)}, npc={npc_filtered}, no_img={no_img_filtered})"
        )
    else:
        POOL_SYNC_INFO.update({
            "last_sync": now_str,
            "raw_api_count": len(items),
            "npc_filtered": npc_filtered,
            "no_img_filtered": no_img_filtered,
            "error": f"Chỉ lọc được {len(api_3star)} Uma có ảnh từ API — giữ nguyên danh sách dự phòng.",
        })
        log.warning(POOL_SYNC_INFO["error"])

    return dict(POOL_SYNC_INFO)

async def find_umapyoi_character(query: str) -> tuple[dict | None, str | None]:
    async with aiohttp.ClientSession() as session:
        items, _ = await ensure_umapyoi_char_cache(session)
        q = query.lower().strip()
        matched = None
        best_score = 0.0
        for ch in items:
            if not isinstance(ch, dict):
                continue
            names = [
                _pick(ch, "name_en"),
                _pick(ch, "name_jp"),
                _pick(ch, "name_en_internal"),
                _pick(ch, "name"),
            ]
            for n in names:
                nl = n.lower()
                if not nl:
                    continue
                if q == nl:
                    matched, best_score = ch, 1.0
                    break
                score = 0.85 if q in nl else SequenceMatcher(None, q, nl).ratio()
                if score > best_score and score >= 0.55:
                    matched, best_score = ch, score
            if best_score == 1.0:
                break

        if not matched:
            return None, None

        img_url = _extract_image_url(matched)
        cid = _pick(matched, "id", "chara_id", "game_id")
        if cid:
            img_data = await umapyoi_get(session, f"character/images/{cid}")
            better_img = _extract_image_url(img_data)
            if better_img:
                img_url = better_img
        return matched, img_url

def _check_char_birthday(ch: dict, month: int, day: int) -> tuple[bool, bool]:
    bm = ch.get("birth_month")
    bd = ch.get("birth_day")
    if bm not in (None, "") and bd not in (None, ""):
        try:
            return True, (int(bm) == month and int(bd) == day)
        except Exception:
            pass

    raw = _pick(ch, "birthday", "birth_date", "dob")
    if not raw:
        return False, False

    low = raw.lower()
    m_txt = re.search(r"(jan|feb|mar|apr|may|jun|jul|aug|sep|oct|nov|dec)[a-z]*\s+(\d{1,2})", low)
    if m_txt:
        return True, (_MONTH_MAP[m_txt.group(1)] == month and int(m_txt.group(2)) == day)
    m_jp = re.search(r"(\d{1,2})月(\d{1,2})日", raw)
    if m_jp:
        return True, (int(m_jp.group(1)) == month and int(m_jp.group(2)) == day)
    m_num = re.search(r"(?:\d{4}[-/])?(\d{1,2})[-/](\d{1,2})", raw)
    if m_num:
        return True, (int(m_num.group(1)) == month and int(m_num.group(2)) == day)
    return True, False

async def find_birthdays_for_date(session: aiohttp.ClientSession, month: int, day: int) -> tuple[list[dict], str, str | None]:
    items, err = await ensure_umapyoi_char_cache(session)
    if err and not items:
        return [], "error", err
    if not items:
        return [], "error", "character/list trả về danh sách rỗng"

    matches = []
    any_field = False
    for ch in items:
        if not isinstance(ch, dict):
            continue
        has_field, is_match = _check_char_birthday(ch, month, day)
        if has_field:
            any_field = True
        if is_match:
            matches.append(ch)

    if not any_field:
        sample_keys = ", ".join(list(items[0].keys())[:15]) if isinstance(items[0], dict) else "trống"
        return [], "no_field", f"Keys trong character/list: {sample_keys}"
    return matches, "ok", None

# ================= TIỆN ÍCH ĐỒ HỌA PILLOW (GACHA, BỘ SƯU TẬP, ĐOÁN UMA) =================
def _load_font(size: int) -> ImageFont.FreeTypeFont | ImageFont.ImageFont:
    font_paths = [
        "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
        "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf",
        "/usr/share/fonts/truetype/freefont/FreeSansBold.ttf",
        "C:/Windows/Fonts/arialbd.ttf",
    ]
    for path in font_paths:
        if os.path.exists(path):
            try:
                return ImageFont.truetype(path, size)
            except Exception:
                pass
    try:
        return ImageFont.load_default(size=size)
    except TypeError:
        return ImageFont.load_default()

def _draw_star(draw: ImageDraw.ImageDraw, cx: float, cy: float, outer_r: float, inner_r: float, fill, outline):
    pts = []
    for i in range(10):
        angle = math.radians(-90 + i * 36)
        r = outer_r if i % 2 == 0 else inner_r
        pts.append((cx + r * math.cos(angle), cy + r * math.sin(angle)))
    draw.polygon(pts, fill=fill, outline=outline)

def _make_rainbow_card(w: int, h: int) -> Image.Image:
    stops = [
        (255, 95, 130),
        (255, 200, 75),
        (90, 235, 175),
        (80, 185, 255),
        (195, 115, 255),
    ]
    grad = Image.new("RGBA", (w, h))
    px = grad.load()
    denom = max(1, (w + h - 2))
    seg_n = len(stops) - 1
    for y in range(h):
        for x in range(w):
            t = ((x + y) / denom) * seg_n
            idx = min(int(t), seg_n - 1)
            f = t - idx
            c1, c2 = stops[idx], stops[idx + 1]
            px[x, y] = (
                int(c1[0] + (c2[0] - c1[0]) * f),
                int(c1[1] + (c2[1] - c1[1]) * f),
                int(c1[2] + (c2[2] - c1[2]) * f),
                255,
            )
    return grad

def _round_mask(size: tuple[int, int], radius: int) -> Image.Image:
    mask = Image.new("L", size, 0)
    ImageDraw.Draw(mask).rounded_rectangle((0, 0, size[0] - 1, size[1] - 1), radius=radius, fill=255)
    return mask

def _circle_mask(size: int) -> Image.Image:
    mask = Image.new("L", (size, size), 0)
    ImageDraw.Draw(mask).ellipse((0, 0, size - 1, size - 1), fill=255)
    return mask

async def _fetch_uma_thumb_bytes(session: aiohttp.ClientSession, char_name: str) -> bytes | None:
    os.makedirs(GACHA_CACHE_DIR, exist_ok=True)
    safe = re.sub(r"[^a-z0-9_]+", "_", char_name.lower()).strip("_")
    cache_path = os.path.join(GACHA_CACHE_DIR, f"{safe}.png")
    if os.path.exists(cache_path):
        try:
            with open(cache_path, "rb") as f:
                return f.read()
        except Exception:
            pass

    img_url = UMAPYOI_IMG_URL_CACHE.get(char_name)
    if not img_url:
        items, _ = await ensure_umapyoi_char_cache(session)
        q = char_name.lower().strip()
        q_norm = _norm_char_key(char_name)
        matched = None
        best_score = 0.0
        for ch in items:
            if not isinstance(ch, dict):
                continue
            for n in (_pick(ch, "name_en"), _pick(ch, "name"), _pick(ch, "name_en_internal")):
                nl = n.lower()
                if not nl:
                    continue
                if q == nl or (q_norm and q_norm == _norm_char_key(n)):
                    matched, best_score = ch, 1.0
                    break
                score = 0.88 if q in nl else SequenceMatcher(None, q, nl).ratio()
                if score > best_score and score >= 0.6:
                    matched, best_score = ch, score
            if best_score == 1.0:
                break

        if matched:
            img_url = _extract_image_url(matched)
            cid = _pick(matched, "id", "chara_id", "game_id")
            if not img_url and cid:
                img_data = await umapyoi_get(session, f"character/images/{cid}")
                img_url = _extract_image_url(img_data)
            if img_url:
                UMAPYOI_IMG_URL_CACHE[char_name] = img_url

    if not img_url:
        return None

    try:
        async with session.get(img_url, headers=HEADERS, timeout=aiohttp.ClientTimeout(total=8)) as resp:
            if resp.status == 200:
                raw = await resp.read()
                if len(raw) > 1000:
                    try:
                        with open(cache_path, "wb") as f:
                            f.write(raw)
                    except Exception:
                        pass
                    return raw
    except Exception:
        pass
    return None

def render_gacha_image_sync(pulls: list[dict]) -> io.BytesIO:
    is_multi = len(pulls) > 1
    W, H = (1020, 720) if is_multi else (520, 420)
    resample = getattr(Image, "Resampling", Image).LANCZOS

    canvas = Image.new("RGBA", (W, H), (242, 249, 255, 255))
    bg_draw = ImageDraw.Draw(canvas)
    for y in range(H):
        t = y / H
        bg_draw.line([(0, y), (W, y)], fill=(int(244 - 16 * t), int(250 - 6 * t), int(255 - 12 * t), 255))

    stripe_layer = Image.new("RGBA", (W, H), (0, 0, 0, 0))
    s_draw = ImageDraw.Draw(stripe_layer)
    for x in range(-H, W + H, 70):
        s_draw.line([(x, 0), (x + H, H)], fill=(255, 255, 255, 110), width=18)
    canvas = Image.alpha_composite(canvas, stripe_layer)

    draw = ImageDraw.Draw(canvas)
    header_h = 62
    draw.rectangle([(0, 0), (W, header_h)], fill=(96, 204, 62, 255))
    draw.rectangle([(0, header_h - 5), (W, header_h)], fill=(65, 168, 38, 255))
    f_header = _load_font(28)
    f_name = _load_font(15 if is_multi else 20)
    f_badge = _load_font(13 if is_multi else 16)

    title_txt = "RESULT  •  PRETTY DERBY SCOUT" if is_multi else "SCOUT RESULT"
    tb = draw.textbbox((0, 0), title_txt, font=f_header)
    draw.text(
        ((W - (tb[2] - tb[0])) // 2, (header_h - (tb[3] - tb[1])) // 2 - 4),
        title_txt,
        font=f_header,
        fill=(255, 255, 255, 255),
    )

    if is_multi:
        card_w, card_h = 180, 186
        gap_x, gap_y = 36, 20
        rows = [pulls[0:3], pulls[3:7], pulls[7:10]]
        positions = []
        start_y = 88
        for r_idx, row_items in enumerate(rows):
            row_w = len(row_items) * card_w + (len(row_items) - 1) * gap_x
            start_x = (W - row_w) // 2
            y = start_y + r_idx * (card_h + gap_y)
            for c_idx, item in enumerate(row_items):
                positions.append((start_x + c_idx * (card_w + gap_x), y, item))
    else:
        card_w, card_h = 250, 270
        positions = [((W - card_w) // 2, 102, pulls[0])]

    for (x, y, item) in positions:
        stars = item["stars"]
        name = item["name"]
        is_new = item.get("is_new", False)
        img_bytes = item.get("img_bytes")

        if stars == 3:
            glow = Image.new("RGBA", (card_w + 36, card_h + 36), (0, 0, 0, 0))
            rb = _make_rainbow_card(card_w + 16, card_h + 16)
            glow.paste(rb, (10, 10), _round_mask((card_w + 16, card_h + 16), 20))
            glow = glow.filter(ImageFilter.GaussianBlur(10))
            canvas.alpha_composite(glow, (x - 18, y - 18))
        elif stars == 2:
            glow = Image.new("RGBA", (card_w + 24, card_h + 24), (0, 0, 0, 0))
            ImageDraw.Draw(glow).rounded_rectangle(
                (6, 6, card_w + 17, card_h + 17), radius=18, fill=(255, 208, 66, 175)
            )
            glow = glow.filter(ImageFilter.GaussianBlur(6))
            canvas.alpha_composite(glow, (x - 12, y - 12))

        shadow = Image.new("RGBA", (card_w + 10, card_h + 10), (0, 0, 0, 0))
        ImageDraw.Draw(shadow).rounded_rectangle(
            (3, 5, card_w + 6, card_h + 7), radius=16, fill=(40, 60, 85, 55)
        )
        shadow = shadow.filter(ImageFilter.GaussianBlur(3))
        canvas.alpha_composite(shadow, (x - 2, y))

        if stars == 3:
            card_bg = _make_rainbow_card(card_w, card_h)
        elif stars == 2:
            card_bg = Image.new("RGBA", (card_w, card_h), (242, 186, 46, 255))
        else:
            card_bg = Image.new("RGBA", (card_w, card_h), (195, 205, 218, 255))

        border = 6 if stars == 3 else 5
        inner_w, inner_h = card_w - border * 2, card_h - border * 2
        inner = Image.new("RGBA", (inner_w, inner_h), (255, 255, 255, 255))
        card_bg.paste(inner, (border, border), _round_mask((inner_w, inner_h), 11))

        port_pad = border + 4
        port_w = card_w - port_pad * 2
        port_h = card_h - port_pad - (44 if is_multi else 56)

        portrait = None
        if img_bytes:
            try:
                raw_img = Image.open(io.BytesIO(img_bytes)).convert("RGBA")
                p_bg_color = (
                    (255, 244, 250, 255) if stars == 3
                    else ((255, 250, 232, 255) if stars == 2 else (240, 245, 252, 255))
                )
                p_bg = Image.new("RGBA", (port_w, port_h), p_bg_color)
                fitted = ImageOps.fit(raw_img, (port_w, port_h), method=resample, centering=(0.5, 0.18))
                p_bg.alpha_composite(fitted)
                portrait = p_bg
            except Exception:
                portrait = None

        if portrait is None:
            p_color = (
                (245, 210, 235, 255) if stars == 3
                else ((250, 235, 195, 255) if stars == 2 else (225, 233, 242, 255))
            )
            portrait = Image.new("RGBA", (port_w, port_h), p_color)
            p_draw = ImageDraw.Draw(portrait)
            initials = "".join(w[0] for w in name.split()[:2]).upper()
            f_init = _load_font(42 if is_multi else 56)
            ib = p_draw.textbbox((0, 0), initials, font=f_init)
            p_draw.text(
                ((port_w - (ib[2] - ib[0])) // 2, (port_h - (ib[3] - ib[1])) // 2 - 4),
                initials,
                font=f_init,
                fill=(90, 100, 120, 255),
            )

        card_bg.paste(portrait, (port_pad, port_pad), _round_mask((port_w, port_h), 8))

        c_draw = ImageDraw.Draw(card_bg)
        max_len = 17 if is_multi else 22
        label = name if len(name) <= max_len else name[: max_len - 2] + ".."
        nb = c_draw.textbbox((0, 0), label, font=f_name)
        name_y = port_pad + port_h + (13 if is_multi else 18)
        c_draw.text(((card_w - (nb[2] - nb[0])) // 2, name_y), label, font=f_name, fill=(68, 56, 52, 255))

        canvas.paste(card_bg, (x, y), _round_mask((card_w, card_h), 15))

        star_r = 11 if is_multi else 15
        star_gap = 24 if is_multi else 32
        star_y = y + port_pad + port_h - 4
        total_sw = (stars - 1) * star_gap
        start_sx = x + (card_w - total_sw) // 2
        for si in range(stars):
            fill_col = (255, 224, 64, 255)
            out_col = (210, 110, 20, 255) if stars < 3 else (220, 70, 160, 255)
            _draw_star(draw, start_sx + si * star_gap, star_y, star_r, star_r * 0.48, fill_col, out_col)

        if is_new:
            bw, bh = (52, 22) if is_multi else (66, 28)
            bx, by = x - 4, y - 6
            draw.rounded_rectangle(
                [(bx, by), (bx + bw, by + bh)],
                radius=8,
                fill=(255, 58, 122, 255),
                outline=(255, 255, 255, 255),
                width=2,
            )
            bb = draw.textbbox((0, 0), "NEW!", font=f_badge)
            draw.text(
                (bx + (bw - (bb[2] - bb[0])) // 2, by + (bh - (bb[3] - bb[1])) // 2 - 2),
                "NEW!",
                font=f_badge,
                fill=(255, 255, 255, 255),
            )

    out = io.BytesIO()
    canvas.convert("RGB").save(out, format="PNG", optimize=True)
    out.seek(0)
    return out

def render_collection_card_sync(
    display_name: str,
    avatar_bytes: bytes | None,
    profile: dict,
    showcase: list[tuple[str, int, bytes | None]],
) -> io.BytesIO:
    W, H = 940, 540
    resample = getattr(Image, "Resampling", Image).LANCZOS

    canvas = Image.new("RGBA", (W, H), (242, 249, 255, 255))
    bg_draw = ImageDraw.Draw(canvas)
    for y in range(H):
        t = y / H
        bg_draw.line([(0, y), (W, y)], fill=(int(242 - 18 * t), int(250 - 8 * t), int(255 - 10 * t), 255))

    stripe = Image.new("RGBA", (W, H), (0, 0, 0, 0))
    sd = ImageDraw.Draw(stripe)
    for x in range(-H, W + H, 75):
        sd.line([(x, 0), (x + H, H)], fill=(255, 255, 255, 115), width=20)
    canvas = Image.alpha_composite(canvas, stripe)

    draw = ImageDraw.Draw(canvas)
    draw.rectangle([(0, 0), (W, 66)], fill=(90, 198, 58, 255))
    draw.rectangle([(0, 61), (W, 66)], fill=(62, 162, 36, 255))
    f_hdr = _load_font(26)
    f_title = _load_font(28)
    f_sub = _load_font(17)
    f_stat_val = _load_font(22)
    f_stat_lbl = _load_font(13)
    f_mini = _load_font(13)

    draw.text((28, 17), "TRACEN ACADEMY  •  TRAINER COLLECTION CARD", font=f_hdr, fill=(255, 255, 255, 255))

    av_size = 124
    av_x, av_y = 34, 92
    draw.ellipse((av_x - 4, av_y - 4, av_x + av_size + 4, av_y + av_size + 4), fill=(90, 198, 58, 255))
    if avatar_bytes:
        try:
            av = ImageOps.fit(Image.open(io.BytesIO(avatar_bytes)).convert("RGBA"), (av_size, av_size), method=resample)
            canvas.paste(av, (av_x, av_y), _circle_mask(av_size))
        except Exception:
            draw.ellipse((av_x, av_y, av_x + av_size, av_y + av_size), fill=(210, 224, 238, 255))
    else:
        draw.ellipse((av_x, av_y, av_x + av_size, av_y + av_size), fill=(210, 224, 238, 255))

    owned_count = len(profile.get("owned_chars", []))
    total_pool = len(ALL_GACHA_POOL)
    pct = min(1.0, owned_count / max(1, total_pool))

    clean_name = display_name[:26]
    draw.text((184, 96), clean_name, font=f_title, fill=(52, 46, 56, 255))
    draw.text(
        (184, 134),
        f"Bo suu tam: {owned_count} / {total_pool} Uma ({int(pct * 100)}%)",
        font=f_sub,
        fill=(78, 92, 108, 255),
    )

    bar_x, bar_y, bar_w, bar_h = 184, 166, 716, 22
    draw.rounded_rectangle([(bar_x, bar_y), (bar_x + bar_w, bar_y + bar_h)], radius=11, fill=(218, 230, 240, 255))
    fill_w = max(22, int(bar_w * pct)) if owned_count > 0 else 0
    if fill_w > 0:
        draw.rounded_rectangle([(bar_x, bar_y), (bar_x + fill_w, bar_y + bar_h)], radius=11, fill=(96, 204, 62, 255))

    stats = [
        ("CARATS", f"{profile.get('carats', 0):,}", (235, 92, 136, 255)),
        ("TONG LUOT SCOUT", f"{profile.get('pulls', 0):,}", (66, 152, 235, 255)),
        ("SO LUONG 3-STAR", f"{profile.get('ssr_count', 0):,}", (238, 168, 32, 255)),
        ("DIEM QUIZ", f"{profile.get('quiz_score', 0):,}", (142, 96, 230, 255)),
    ]
    box_w, box_h, box_gap = 204, 72, 18
    start_bx, start_by = 34, 236
    for i, (lbl, val, accent) in enumerate(stats):
        bx = start_bx + i * (box_w + box_gap)
        draw.rounded_rectangle([(bx, start_by), (bx + box_w, start_by + box_h)], radius=12, fill=(255, 255, 255, 255), outline=(210, 222, 234, 255), width=2)
        draw.rounded_rectangle([(bx, start_by), (bx + 8, start_by + box_h)], radius=4, fill=accent)
        draw.text((bx + 18, start_by + 11), lbl, font=f_stat_lbl, fill=(110, 120, 134, 255))
        draw.text((bx + 18, start_by + 32), val, font=f_stat_val, fill=(46, 52, 64, 255))

    draw.text((34, 328), "DOI HINH TIEU BIEU (TOP SO HUU)", font=f_sub, fill=(66, 82, 98, 255))

    if not showcase:
        draw.rounded_rectangle([(34, 358), (W - 34, 512)], radius=14, fill=(255, 255, 255, 220), outline=(210, 222, 234, 255), width=2)
        empty_txt = "Chua co nhan vat nao - hay thu /uma-gacha de bat dau suu tam!"
        eb = draw.textbbox((0, 0), empty_txt, font=f_sub)
        draw.text(((W - (eb[2] - eb[0])) // 2, 424), empty_txt, font=f_sub, fill=(115, 126, 140, 255))
    else:
        cw, ch, cgap = 132, 152, 16
        sx = 34
        sy = 358
        for idx, (cname, stars, img_bytes) in enumerate(showcase[:6]):
            cx = sx + idx * (cw + cgap)
            if stars == 3:
                card = _make_rainbow_card(cw, ch)
            elif stars == 2:
                card = Image.new("RGBA", (cw, ch), (242, 186, 46, 255))
            else:
                card = Image.new("RGBA", (cw, ch), (195, 205, 218, 255))

            inner = Image.new("RGBA", (cw - 8, ch - 8), (255, 255, 255, 255))
            card.paste(inner, (4, 4), _round_mask((cw - 8, ch - 8), 9))

            pw, ph = cw - 14, ch - 42
            port = None
            if img_bytes:
                try:
                    raw_i = Image.open(io.BytesIO(img_bytes)).convert("RGBA")
                    p_bg = Image.new("RGBA", (pw, ph), (245, 248, 254, 255))
                    p_bg.alpha_composite(ImageOps.fit(raw_i, (pw, ph), method=resample, centering=(0.5, 0.18)))
                    port = p_bg
                except Exception:
                    port = None
            if port is None:
                port = Image.new("RGBA", (pw, ph), (230, 236, 244, 255))
                pd = ImageDraw.Draw(port)
                init_t = "".join(w[0] for w in cname.split()[:2]).upper()
                f_i = _load_font(32)
                ib = pd.textbbox((0, 0), init_t, font=f_i)
                pd.text(((pw - (ib[2] - ib[0])) // 2, (ph - (ib[3] - ib[1])) // 2 - 4), init_t, font=f_i, fill=(95, 108, 125, 255))

            card.paste(port, (7, 7), _round_mask((pw, ph), 7))
            cd = ImageDraw.Draw(card)
            short_n = cname if len(cname) <= 13 else cname[:11] + ".."
            nb = cd.textbbox((0, 0), short_n, font=f_mini)
            cd.text(((cw - (nb[2] - nb[0])) // 2, ph + 13), short_n, font=f_mini, fill=(60, 52, 50, 255))
            canvas.paste(card, (cx, sy), _round_mask((cw, ch), 12))

    out = io.BytesIO()
    canvas.convert("RGB").save(out, format="PNG", optimize=True)
    out.seek(0)
    return out

def render_guess_images_sync(img_bytes: bytes, char_name: str) -> tuple[io.BytesIO, io.BytesIO]:
    resample = getattr(Image, "Resampling", Image).LANCZOS
    size = 380
    raw = Image.open(io.BytesIO(img_bytes)).convert("RGBA")
    fitted = ImageOps.fit(raw, (size, size), method=resample, centering=(0.5, 0.18))

    clear_canvas = Image.new("RGBA", (size + 24, size + 70), (245, 250, 255, 255))
    clear_canvas.paste(Image.new("RGBA", (size, size), (255, 255, 255, 255)), (12, 12), _round_mask((size, size), 16))
    bg_clear = Image.new("RGBA", (size, size), (248, 244, 255, 255))
    bg_clear.alpha_composite(fitted)
    clear_canvas.paste(bg_clear, (12, 12), _round_mask((size, size), 16))
    cd = ImageDraw.Draw(clear_canvas)
    f_ans = _load_font(22)
    ab = cd.textbbox((0, 0), char_name, font=f_ans)
    cd.text(((size + 24 - (ab[2] - ab[0])) // 2, size + 24), char_name, font=f_ans, fill=(46, 54, 68, 255))

    small = bg_clear.resize((34, 34), resample=Image.BILINEAR)
    pixelated = small.resize((size, size), resample=Image.NEAREST)
    blurred = pixelated.filter(ImageFilter.GaussianBlur(radius=6))
    blur_canvas = Image.new("RGBA", (size + 24, size + 70), (32, 38, 52, 255))
    blur_canvas.paste(blurred, (12, 12), _round_mask((size, size), 16))
    bd = ImageDraw.Draw(blur_canvas)
    q_txt = "WHO IS THIS UMAMUSUME?"
    qb = bd.textbbox((0, 0), q_txt, font=f_ans)
    bd.text(((size + 24 - (qb[2] - qb[0])) // 2, size + 24), q_txt, font=f_ans, fill=(255, 224, 92, 255))

    blur_buf = io.BytesIO()
    blur_canvas.convert("RGB").save(blur_buf, format="PNG", optimize=True)
    blur_buf.seek(0)

    clear_buf = io.BytesIO()
    clear_canvas.convert("RGB").save(clear_buf, format="PNG", optimize=True)
    clear_buf.seek(0)
    return blur_buf, clear_buf

async def execute_gacha_roll(user_id: int, so_luot: int) -> tuple[discord.Embed | None, discord.File | None, str | None]:
    if not POOL_SYNC_INFO["synced"]:
        await sync_uma_pool_from_api(force=False)

    cost = so_luot * 150
    users = load_users()
    profile = get_user_profile(users, user_id)
    if profile["carats"] < cost:
        return None, None, (
            f"Không đủ Carats! Bạn cần **{cost:,}** 💎 nhưng chỉ có **{profile['carats']:,}** 💎. "
            "Dùng `/daily` để nhận thêm nhé!"
        )

    profile["carats"] -= cost
    profile["pulls"] += so_luot
    owned = set(profile.get("owned_chars", []))

    pulls = []
    ssr_hit = 0
    for i in range(so_luot):
        roll = random.random()
        if so_luot == 10 and i == 9 and roll >= 0.21:
            stars, name = 2, random.choice(POOL_2STAR)
        elif roll < 0.03:
            stars, name = 3, random.choice(POOL_3STAR)
            ssr_hit += 1
        elif roll < 0.21:
            stars, name = 2, random.choice(POOL_2STAR)
        else:
            stars, name = 1, random.choice(POOL_1STAR)

        is_new = name not in owned
        owned.add(name)
        pulls.append({"stars": stars, "name": name, "is_new": is_new, "img_bytes": None})

    profile["ssr_count"] += ssr_hit
    profile["owned_chars"] = sorted(owned)
    save_users(users)

    unique_names = list({p["name"] for p in pulls})
    async with aiohttp.ClientSession() as session:
        await ensure_umapyoi_char_cache(session)
        fetched = await asyncio.gather(*(_fetch_uma_thumb_bytes(session, n) for n in unique_names))
    thumb_map = dict(zip(unique_names, fetched))
    for p in pulls:
        p["img_bytes"] = thumb_map.get(p["name"])

    img_buf = await asyncio.to_thread(render_gacha_image_sync, pulls)
    file = discord.File(img_buf, filename="gacha_result.png")

    ssr_names = [f"🌈 **{p['name']}**" + (" *(NEW!)*" if p["is_new"] else "") for p in pulls if p["stars"] == 3]
    desc = "✨ **Trúng 3★:** " + ", ".join(ssr_names) if ssr_names else "Chúc may mắn hơn ở lượt Scout tiếp theo!"

    color = 0xFF66B2 if ssr_hit > 0 else 0x5EC940
    embed = discord.Embed(
        title=f"🎰 Kết quả Scout ({so_luot} lượt)" + (" — NỔ 3★!" if ssr_hit else ""),
        description=desc,
        color=color,
    )
    embed.set_image(url="attachment://gacha_result.png")
    embed.set_footer(
        text=f"Còn lại: {profile['carats']:,} Carats • Tổng 3★: {profile['ssr_count']} / {profile['pulls']} lượt • Sưu tầm: {len(owned)}/{len(ALL_GACHA_POOL)} Uma"
    )
    return embed, file, None

class GachaResultView(discord.ui.View):
    def __init__(self, owner_id: int):
        super().__init__(timeout=180)
        self.owner_id = owner_id

    async def _re_roll(self, interaction: discord.Interaction, so_luot: int):
        if interaction.user.id != self.owner_id:
            await interaction.response.send_message(
                "Bảng Scout này của người khác! Hãy gõ `/uma-gacha` để tự quay nhé.",
                ephemeral=True,
            )
            return
        await interaction.response.defer()
        embed, file, err = await execute_gacha_roll(interaction.user.id, so_luot)
        if err:
            await interaction.followup.send(err, ephemeral=True)
            return
        await interaction.followup.send(embed=embed, file=file, view=GachaResultView(self.owner_id))

    @discord.ui.button(label="Quay tiếp 10 lượt (1,500 💎)", style=discord.ButtonStyle.danger, emoji="🎰")
    async def scout_10(self, interaction: discord.Interaction, button: discord.ui.Button):
        await self._re_roll(interaction, 10)

    @discord.ui.button(label="Quay 1 lượt (150 💎)", style=discord.ButtonStyle.secondary, emoji="🎯")
    async def scout_1(self, interaction: discord.Interaction, button: discord.ui.Button):
        await self._re_roll(interaction, 1)

# ================= VIEW MINI-GAME: ĐUA NGỰA & ĐOÁN NHÂN VẬT =================
class RaceBetView(discord.ui.View):
    def __init__(self, runners: list[str], bet_amount: int):
        super().__init__(timeout=30)
        self.runners = runners
        self.bet_amount = bet_amount
        self.bets: dict[int, int] = {}
        icons = ["1️⃣", "2️⃣", "3️⃣", "4️⃣", "5️⃣"]
        for idx, name in enumerate(runners):
            btn = discord.ui.Button(
                label=f"{name[:22]}",
                emoji=icons[idx],
                style=discord.ButtonStyle.secondary,
                row=0 if idx < 3 else 1,
            )
            btn.callback = self._make_bet_cb(idx)
            self.add_item(btn)

    def _make_bet_cb(self, runner_idx: int):
        async def callback(interaction: discord.Interaction):
            uid = interaction.user.id
            if uid in self.bets:
                chosen = self.runners[self.bets[uid]]
                await interaction.response.send_message(
                    f"Bạn đã đặt cược cho **{chosen}** rồi! Chờ cuộc đua bắt đầu nhé.",
                    ephemeral=True,
                )
                return

            users = load_users()
            profile = get_user_profile(users, uid)
            if profile["carats"] < self.bet_amount:
                await interaction.response.send_message(
                    f"Bạn không đủ **{self.bet_amount:,}** 💎 Carats để cược (hiện có **{profile['carats']:,}** 💎).",
                    ephemeral=True,
                )
                return

            profile["carats"] -= self.bet_amount
            save_users(users)
            self.bets[uid] = runner_idx
            await interaction.response.send_message(
                f"✅ Đã cược **{self.bet_amount:,} 💎 Carats** cho **{self.runners[runner_idx]}**! "
                f"(Thắng nhận **{self.bet_amount * 3:,} 💎**)",
                ephemeral=True,
            )
        return callback

class GuessUmaView(discord.ui.View):
    def __init__(self, options: list[str], correct_name: str, clear_bytes: bytes):
        super().__init__(timeout=45)
        self.correct_name = correct_name
        self.clear_bytes = clear_bytes
        self.solved = False
        self.tried_users: set[int] = set()
        self.message: discord.Message | None = None
        labels = ["A", "B", "C", "D"]
        for idx, name in enumerate(options):
            btn = discord.ui.Button(
                label=f"{labels[idx]}. {name[:24]}",
                style=discord.ButtonStyle.secondary,
                row=idx // 2,
            )
            btn.callback = self._make_cb(name)
            self.add_item(btn)

    def _make_cb(self, picked_name: str):
        async def callback(interaction: discord.Interaction):
            if self.solved:
                await interaction.response.send_message("Vòng này đã có người đoán đúng rồi!", ephemeral=True)
                return
            if interaction.user.id in self.tried_users:
                await interaction.response.send_message("Bạn đã dùng lượt đoán của vòng này rồi!", ephemeral=True)
                return

            self.tried_users.add(interaction.user.id)
            if picked_name != self.correct_name:
                await interaction.response.send_message(
                    f"❌ **{picked_name}** chưa chính xác! Chờ người khác đoán hoặc chơi vòng mới nhé.",
                    ephemeral=True,
                )
                return

            self.solved = True
            for child in self.children:
                child.disabled = True
                if self.correct_name[:24] in (child.label or ""):
                    child.style = discord.ButtonStyle.success

            users = load_users()
            profile = get_user_profile(users, interaction.user.id)
            profile["carats"] += 200
            profile["quiz_score"] += 1
            save_users(users)

            clear_file = discord.File(io.BytesIO(self.clear_bytes), filename="uma_answer.png")
            embed = discord.Embed(
                title=f"🎉 Chính xác! Đó là {self.correct_name}!",
                description=(
                    f"🏆 {interaction.user.mention} đoán đúng nhanh nhất và nhận **+200 💎 Carats** (+1 điểm Quiz)!"
                ),
                color=0x2ECC71,
            )
            embed.set_image(url="attachment://uma_answer.png")
            await interaction.response.edit_message(embed=embed, attachments=[clear_file], view=self)
        return callback

    async def on_timeout(self):
        if self.solved or not self.message:
            return
        self.solved = True
        for child in self.children:
            child.disabled = True
            if self.correct_name[:24] in (child.label or ""):
                child.style = discord.ButtonStyle.success
        try:
            clear_file = discord.File(io.BytesIO(self.clear_bytes), filename="uma_answer.png")
            embed = discord.Embed(
                title=f"⏰ Hết giờ! Đáp án là {self.correct_name}",
                description="Không có ai đoán đúng trong 45 giây vừa qua.",
                color=0xE67E22,
            )
            embed.set_image(url="attachment://uma_answer.png")
            await self.message.edit(embed=embed, attachments=[clear_file], view=self)
        except Exception:
            pass

# ================= VIEW & MODAL CHO ADMIN =================
class AnnounceModal(discord.ui.Modal, title="📢 Soạn thông báo Embed (Admin)"):
    tieu_de = discord.ui.TextInput(
        label="Tiêu đề thông báo",
        placeholder="Ví dụ: Khởi tranh Giải Đua Champions Meeting tháng này!",
        max_length=200,
    )
    noi_dung = discord.ui.TextInput(
        label="Nội dung chi tiết",
        style=discord.TextStyle.paragraph,
        placeholder="Nhập nội dung thông báo (hỗ trợ Markdown của Discord)...",
        max_length=3500,
    )
    mau_sac = discord.ui.TextInput(
        label="Mã màu HEX (tuỳ chọn)",
        placeholder="Ví dụ: #D71920 hoặc #2ECC71 (để trống = đỏ UmaGP)",
        required=False,
        max_length=12,
    )
    anh_banner = discord.ui.TextInput(
        label="Link ảnh Banner (tuỳ chọn)",
        placeholder="https://...",
        required=False,
        max_length=500,
    )

    def __init__(self, target_channel: discord.TextChannel, ping_role: discord.Role | None):
        super().__init__()
        self.target_channel = target_channel
        self.ping_role = ping_role

    async def on_submit(self, interaction: discord.Interaction):
        color = 0xD71920
        raw_hex = (self.mau_sac.value or "").strip().lstrip("#")
        if re.fullmatch(r"[0-9a-fA-F]{6}", raw_hex):
            color = int(raw_hex, 16)

        embed = discord.Embed(
            title=self.tieu_de.value.strip(),
            description=self.noi_dung.value.strip(),
            color=color,
            timestamp=datetime.now(timezone.utc),
        )
        embed.set_author(name=f"THÔNG BÁO TỪ {interaction.user.display_name.upper()}")
        img = (self.anh_banner.value or "").strip()
        if img.startswith("http"):
            embed.set_image(url=img)
        embed.set_footer(text="UmaGP Official Announcement")

        content = self.ping_role.mention if self.ping_role else None
        mentions = discord.AllowedMentions(roles=True) if self.ping_role else discord.AllowedMentions.none()
        try:
            await self.target_channel.send(content=content, embed=embed, allowed_mentions=mentions)
            await interaction.response.send_message(
                f"✅ Đã đăng thông báo vào {self.target_channel.mention}.", ephemeral=True
            )
            await send_admin_log(
                interaction,
                "📢 Đăng thông báo Embed",
                f"Kênh: {self.target_channel.mention}\nTiêu đề: **{self.tieu_de.value.strip()[:120]}**",
            )
        except Exception as e:
            await interaction.response.send_message(f"❌ Không thể gửi thông báo: `{e}`", ephemeral=True)

class GiveawayView(discord.ui.View):
    def __init__(self):
        super().__init__(timeout=None)
        self.participants: set[int] = set()

    @discord.ui.button(label="Tham gia (0)", style=discord.ButtonStyle.success, emoji="🎉")
    async def join_btn(self, interaction: discord.Interaction, button: discord.ui.Button):
        uid = interaction.user.id
        if uid in self.participants:
            self.participants.remove(uid)
            note = "Bạn đã rút khỏi danh sách Giveaway."
        else:
            self.participants.add(uid)
            note = "🎉 Bạn đã đăng ký tham gia Giveaway thành công!"
        button.label = f"Tham gia ({len(self.participants)})"
        await interaction.response.edit_message(view=self)
        await interaction.followup.send(note, ephemeral=True)

# ================= BỘ DỊCH DỰ PHÒNG 3 LỚP =================
async def fallback_translate(session: aiohttp.ClientSession, text: str, target_lang: str, source_lang: str = "auto") -> str:
    clean_input = strip_hashtags(text)
    if not clean_input:
        return ""
    try:
        url = (
            f"https://translate.googleapis.com/translate_a/single"
            f"?client=gtx&sl={source_lang}&tl={target_lang}&dt=t&q={quote(clean_input[:2500])}"
        )
        async with session.get(url, headers=HEADERS, timeout=aiohttp.ClientTimeout(total=10)) as resp:
            if resp.status == 200:
                data = await resp.json(content_type=None)
                if isinstance(data, list) and data and isinstance(data[0], list):
                    translated = "".join(part[0] for part in data[0] if part and part[0]).strip()
                    if translated and translated.lower() != clean_input.lower():
                        return translated
    except Exception as e:
        log.warning(f"GTX translate error ({target_lang}): {e}")

    try:
        sl = "en" if source_lang == "auto" else source_lang
        mm_url = f"https://api.mymemory.translated.net/get?q={quote(clean_input[:480])}&langpair={sl}|{target_lang}"
        async with session.get(mm_url, headers=HEADERS, timeout=aiohttp.ClientTimeout(total=10)) as resp:
            if resp.status == 200:
                data = await resp.json(content_type=None)
                translated = (data.get("responseData") or {}).get("translatedText", "").strip()
                if translated and data.get("responseStatus") == 200 and translated.lower() != clean_input.lower():
                    return translated
    except Exception as e:
        log.warning(f"MyMemory translate error ({target_lang}): {e}")

    try:
        res = await asyncio.to_thread(
            lambda: GoogleTranslator(source=source_lang, target=target_lang).translate(clean_input[:3000])
        )
        if res and res.strip().lower() != clean_input.lower():
            return res.strip()
    except Exception as e:
        log.warning(f"deep-translator error ({target_lang}): {e}")

    return clean_input

# ================= CÁC HÀM GEMINI AI (CÓ TỰ RETRY KHI 503/429) =================
def _gemini_text(prompt: str, system: str = "", temperature: float = 0.5, json_mode: bool = False) -> str:
    if not ai_client:
        raise RuntimeError("Bot chưa được cấu hình GEMINI_API_KEY trong file .env.")
    cfg_kwargs: dict = {"temperature": temperature}
    if system:
        cfg_kwargs["system_instruction"] = system
    if json_mode:
        cfg_kwargs["response_mime_type"] = "application/json"
    cfg = types.GenerateContentConfig(**cfg_kwargs)

    last_exc = None
    for attempt in range(3):
        try:
            response = ai_client.models.generate_content(
                model=GEMINI_MODEL,
                contents=prompt,
                config=cfg,
            )
            return (response.text or "").strip()
        except Exception as e:
            last_exc = e
            err_str = str(e).upper()
            is_transient = any(code in err_str for code in ("503", "UNAVAILABLE", "429", "RESOURCE_EXHAUSTED"))
            if is_transient and attempt < 2:
                wait_s = 1.5 * (attempt + 1)
                log.warning(f"Gemini transient error (attempt {attempt + 1}/3), retry in {wait_s}s: {e}")
                time.sleep(wait_s)
                continue
            raise
    raise last_exc or RuntimeError("Không thể kết nối Gemini API.")

def gemini_edit_news_sync(title: str, body: str, source: str) -> dict | None:
    if not ai_client:
        return None
    prompt = f"""Bạn là biên tập viên tin tức chuyên nghiệp cho cộng đồng game Umamusume: Pretty Derby (UmaGP Newsroom).
Hãy đọc thông tin thô dưới đây và biên tập thành bản tin báo chí song ngữ Việt - Anh ngắn gọn, hấp dẫn, chuẩn thuật ngữ game.

Nguồn: {source}
Tiêu đề gốc: {title}
Nội dung gốc: {body[:1800]}

Trả về JSON đúng định dạng:
{{
  "category": "1 nhãn ngắn tiếng Việt (ví dụ: Sự kiện, Banner / Scout, Bảo trì / Lưu ý, Video / Shorts, Tin mới)",
  "vi_title": "Tiêu đề tiếng Việt hấp dẫn, súc tích (<150 ký tự, KHÔNG để nguyên tiếng Anh)",
  "vi_body": "Tóm tắt tiếng Việt đầy đủ ý (2-3 câu, <650 ký tự)",
  "en_title": "Tiêu đề tiếng Anh chuẩn xác (<150 ký tự)",
  "en_body": "Tóm tắt tiếng Anh tương ứng (2-3 câu, <650 ký tự, PHẢI là tiếng Anh 100%)"
}}"""
    try:
        raw = _gemini_text(prompt, temperature=0.3, json_mode=True)
        data = parse_json_safe(raw)
        if isinstance(data, dict) and data.get("vi_title") and data.get("en_title"):
            return data
    except Exception as e:
        log.warning(f"Gemini edit failed, using fallback translator: {e}")
    return None

def gemini_ask_sync(question: str) -> str:
    try:
        res = _gemini_text(
            question,
            system=(
                "Bạn là trợ lý AI của server Discord UmaGP chuyên về Umamusume: Pretty Derby. "
                "Trả lời bằng tiếng Việt tự nhiên, súc tích, rõ ràng, dễ đọc trên Discord (dưới 1800 ký tự)."
            ),
            temperature=0.6,
        )
        return (res or "Không có phản hồi từ Gemini.")[:1900]
    except Exception as e:
        return f"Lỗi khi gọi Gemini: {e}"

def gemini_digest_sync(articles: list[dict]) -> str:
    items_text = "\n".join(
        f"- [{a['source']}] {a['title']}: {a.get('body', '')[:200]}"
        for a in articles[:10]
    )
    prompt = (
        "Tổng hợp các tin tức và video Umamusume gần đây thành một Bản Tin Nhanh tiếng Việt gọn gàng cho Discord "
        "(dùng bullet points, in đậm ý chính, nhóm theo Sự kiện/Banner/Video nếu có, tối đa 1600 ký tự):\n\n"
        f"{items_text}"
    )
    try:
        return (_gemini_text(prompt, temperature=0.4) or "Không thể tạo bản tin tổng hợp.")[:1900]
    except Exception as e:
        return f"Lỗi khi tạo bản tin tổng hợp: {e}"

def gemini_explain_news_sync(title: str, description: str) -> str:
    prompt = f"""Đọc bản tin Umamusume dưới đây và tóm tắt thật dễ hiểu cho người chơi Việt Nam:
1. **Ý chính cần nhớ** (2-3 gạch đầu dòng ngắn gọn)
2. **Thuật ngữ / Nhân vật / Sự kiện đáng chú ý** (giải thích nhanh nếu có)
3. **Người chơi nên làm gì?** (1 câu ngắn)

Tiêu đề: {title}
Nội dung: {description[:2000]}"""
    try:
        return (_gemini_text(prompt, temperature=0.4) or "Không có giải thích.")[:1900]
    except Exception as e:
        return f"Lỗi Gemini: {e}"

def gemini_profile_sync(character: str) -> str:
    prompt = f"""Cung cấp hồ sơ ngắn gọn về nhân vật "{character}" trong Umamusume: Pretty Derby bằng tiếng Việt cho Discord (dưới 1500 ký tự):
- **Tên & Biệt danh**
- **Sở trường:** Cự ly, mặt sân (Turf/Dirt), chiến thuật chạy tốt nhất
- **Tính cách & Điểm nổi bật** (1-2 câu)
- **Mối liên hệ / Fun fact** (1 câu)
Nếu không chắc chi tiết nào thì ghi rõ là thông tin tổng quát, không bịa số liệu cụ thể."""
    try:
        return _gemini_text(prompt, temperature=0.5)[:1800]
    except Exception as e:
        return f"Lỗi khi gọi Gemini: {e}"

def gemini_build_sync(character: str, distance: str) -> str:
    dist_note = f" (ưu tiên cự ly: {distance})" if distance else ""
    prompt = f"""Hướng dẫn cách build huấn luyện (Training) cho "{character}"{dist_note} trong Umamusume: Pretty Derby bằng tiếng Việt, gọn gàng cho Discord (dưới 1600 ký tự):
- **Chiến thuật khuyến nghị** (Front / Pace / Late / End)
- **Ưu tiên chỉ số** (Speed / Stamina / Power / Guts / Wit — nêu mức mục tiêu tham khảo)
- **Gợi ý khung deck Support Card** (ví dụ: 3 Speed / 2 Stamina / 1 Wit...)
- **Loại kỹ năng nên ưu tiên** (kỹ năng hồi phục, tăng tốc, vị trí...)
- **Mẹo khi train** (2 gạch đầu dòng ngắn)"""
    try:
        return _gemini_text(prompt, temperature=0.4)[:1800]
    except Exception as e:
        return f"Lỗi khi gọi Gemini: {e}"

def gemini_skill_sync(skill_name: str) -> str:
    prompt = f"""Giải thích kỹ năng (Skill) "{skill_name}" trong Umamusume: Pretty Derby bằng tiếng Việt ngắn gọn cho Discord (dưới 1200 ký tự):
- **Tên gốc / Phân loại** (vàng/trắng/unique nếu biết rõ)
- **Hiệu ứng chính**
- **Điều kiện kích hoạt cơ bản**
- **Phù hợp với cự ly/chiến thuật nào?**
Không bịa con số chính xác nếu không chắc chắn."""
    try:
        return _gemini_text(prompt, temperature=0.4)[:1500]
    except Exception as e:
        return f"Lỗi khi gọi Gemini: {e}"

def gemini_quiz_sync() -> tuple[dict | None, str | None]:
    if not ai_client:
        return None, "Chưa cấu hình GEMINI_API_KEY trong file .env."

    topics = [
        "nhân vật và biệt danh", "hệ thống chỉ số & chiến thuật chạy",
        "các giải đua G1 nổi tiếng", "kỹ năng & Support Card",
        "anime Umamusume: Pretty Derby", "cơ chế đào tạo (Career/Training)",
    ]
    topic = random.choice(topics)
    prompt = f"""Tạo 1 câu hỏi trắc nghiệm vui về Umamusume: Pretty Derby (chủ đề: {topic}) bằng tiếng Việt.
Phải đảm bảo chính xác 100% và chỉ có 1 đáp án đúng duy nhất.
Chỉ trả về duy nhất 1 object JSON hợp lệ (không kèm chữ thừa) theo mẫu:
{{
  "question": "Nội dung câu hỏi ngắn gọn",
  "options": ["Đáp án A", "Đáp án B", "Đáp án C", "Đáp án D"],
  "correct_index": 0,
  "explanation": "Giải thích ngắn gọn 1-2 câu"
}}"""

    last_err = None
    for use_json_mode in (True, False):
        try:
            raw = _gemini_text(prompt, temperature=0.7, json_mode=use_json_mode)
            data = parse_json_safe(raw)
            if isinstance(data, list) and data and isinstance(data[0], dict):
                data = data[0]
            if not isinstance(data, dict):
                last_err = f"Sai định dạng JSON: {raw[:200]}"
                continue

            options = data.get("options")
            raw_idx = data.get("correct_index")
            if isinstance(raw_idx, str):
                s = raw_idx.strip().upper()
                if s in ("A", "B", "C", "D"):
                    raw_idx = ["A", "B", "C", "D"].index(s)
                elif s.isdigit():
                    raw_idx = int(s)

            if (
                data.get("question")
                and isinstance(options, list)
                and len(options) == 4
                and isinstance(raw_idx, int)
                and 0 <= raw_idx <= 3
            ):
                data["correct_index"] = raw_idx
                return data, None

            last_err = f"Thiếu trường JSON: {str(data)[:200]}"
        except Exception as e:
            last_err = str(e)
            log.warning(f"Gemini quiz failed (json_mode={use_json_mode}): {e}")

    return None, last_err or "Không rõ nguyên nhân"

# ================= BỘ CÀO SONG SONG 7 NGUỒN =================
def normalize_x_url(url: str) -> str:
    return re.sub(r"https?://(?:xcancel\.com|nitter\.[^/]+|twitter\.com)", "https://x.com", url)

def extract_tweet_id(url: str) -> str | None:
    m = re.search(r"/status/(\d+)", url)
    return m.group(1) if m else None

def extract_rss_image(entry) -> str | None:
    for key in ("media_content", "media_thumbnail"):
        for it in entry.get(key) or []:
            url = it.get("url")
            if url and not is_bad_image(url):
                return url
    blobs = []
    if entry.get("content"):
        blobs.append(entry.content[0].get("value", ""))
    if entry.get("summary"):
        blobs.append(entry.summary)
    for html_blob in blobs:
        soup = BeautifulSoup(html_blob, "html.parser")
        for img in soup.find_all("img"):
            src = img.get("src") or img.get("data-src")
            if src and not is_bad_image(src):
                return src
    return None

async def fetch_x_source(session: aiohttp.ClientSession, src: dict, cutoff: datetime, ignore_age: bool) -> list[dict]:
    items = []
    now = datetime.now(timezone.utc)
    handle = src["handle"]

    candidate_urls = []
    if src["url"].startswith("http") and "x.com/" not in src["url"]:
        candidate_urls.append(src["url"])
    for mirror in NITTER_MIRRORS:
        candidate_urls.append(f"{mirror}/{handle}/rss")
    candidate_urls.append(f"https://news.google.com/rss/search?q=site:x.com/{handle}&hl=en-US&gl=US&ceid=US:en")

    for rss_url in candidate_urls:
        try:
            async with session.get(rss_url, headers=HEADERS, timeout=aiohttp.ClientTimeout(total=4)) as resp:
                if resp.status != 200:
                    continue
                feed = feedparser.parse(await resp.text(errors="ignore"))
                if not feed.entries:
                    continue
                for entry in feed.entries[:10]:
                    raw_link = entry.get("link", "").strip()
                    title = clean_text(entry.get("title", ""))
                    if not raw_link or not title or title.startswith("RT by ") or is_junk_title(title):
                        continue
                    link = normalize_x_url(raw_link)
                    pub_dt = parse_entry_date(entry)
                    if not ignore_age and (not pub_dt or pub_dt < cutoff):
                        continue
                    body = clean_text(entry.get("summary", ""))
                    if body == title:
                        body = ""
                    items.append({
                        "id": hashlib.sha256(link.encode()).hexdigest(),
                        "title": title[:180],
                        "body": body[:850],
                        "url": link,
                        "source": src["name"],
                        "type": "x",
                        "lang": src["lang"],
                        "published_at": pub_dt or now,
                        "image": extract_rss_image(entry),
                    })
                if items:
                    break
        except Exception:
            continue
    return items

async def fetch_facebook_source(session: aiohttp.ClientSession, src: dict, cutoff: datetime, ignore_age: bool) -> list[dict]:
    items = []
    now = datetime.now(timezone.utc)
    try:
        async with session.get(src["url"], headers=HEADERS, timeout=aiohttp.ClientTimeout(total=8)) as resp:
            if resp.status != 200:
                return items
            feed = feedparser.parse(await resp.text(errors="ignore"))
            for entry in feed.entries[:10]:
                title = clean_text(entry.get("title", ""))
                link = entry.get("link", "").strip()
                if not title or not link or is_junk_title(title):
                    continue
                pub_dt = parse_entry_date(entry)
                if not ignore_age and (not pub_dt or pub_dt < cutoff):
                    continue
                body = clean_text(entry.get("summary", ""))
                if body == title:
                    body = ""
                items.append({
                    "id": hashlib.sha256(f"fb:{normalize_for_compare(title)}".encode()).hexdigest(),
                    "title": title[:180],
                    "body": body[:850],
                    "url": link,
                    "source": src["name"],
                    "type": "facebook",
                    "lang": src["lang"],
                    "published_at": pub_dt or now,
                    "image": extract_rss_image(entry),
                })
    except Exception as e:
        log.warning(f"Facebook source error: {e}")
    return items

async def resolve_youtube_channel_id(session: aiohttp.ClientSession, url: str) -> str | None:
    if url in YT_CHANNEL_CACHE:
        return YT_CHANNEL_CACHE[url]
    try:
        base_url = re.sub(r"/shorts/?$", "", url.strip())
        async with session.get(base_url, headers=HEADERS, timeout=aiohttp.ClientTimeout(total=8)) as resp:
            if resp.status != 200:
                return None
            html = await resp.text(errors="ignore")
        for pattern in [
            r'"channelId":"(UC[\w-]{20,})"',
            r'<meta itemprop="identifier" content="(UC[\w-]{20,})"',
            r'https://www\.youtube\.com/channel/(UC[\w-]{20,})',
        ]:
            m = re.search(pattern, html)
            if m:
                YT_CHANNEL_CACHE[url] = m.group(1)
                return m.group(1)
    except Exception as e:
        log.warning(f"Could not resolve YouTube channel ID for {url}: {e}")
    return None

async def fetch_youtube_source(session: aiohttp.ClientSession, src: dict, cutoff: datetime, ignore_age: bool) -> list[dict]:
    items = []
    channel_id = await resolve_youtube_channel_id(session, src["url"])
    if not channel_id:
        return items

    rss_url = f"https://www.youtube.com/feeds/videos.xml?channel_id={channel_id}"
    try:
        async with session.get(rss_url, headers=HEADERS, timeout=aiohttp.ClientTimeout(total=8)) as resp:
            if resp.status != 200:
                return items
            feed = feedparser.parse(await resp.text(errors="ignore"))
        kw_filter = src.get("keyword_filter")

        for entry in feed.entries[:15]:
            title = clean_text(entry.get("title", ""))
            link = entry.get("link", "").strip()
            if not title or not link:
                continue
            desc = clean_text(entry.get("summary", ""))
            if kw_filter:
                haystack = f"{title} {desc}".lower()
                if not any(kw in haystack for kw in kw_filter):
                    continue
            pub_dt = parse_entry_date(entry)
            if not ignore_age and (not pub_dt or pub_dt < cutoff):
                continue

            vid_id = entry.get("yt_videoid")
            if not vid_id:
                m = re.search(r"(?:v=|/shorts/)([\w-]{11})", link)
                vid_id = m.group(1) if m else None
            thumb = f"https://i.ytimg.com/vi/{vid_id}/hqdefault.jpg" if vid_id else None

            items.append({
                "id": hashlib.sha256(f"yt:{vid_id or link}".encode()).hexdigest(),
                "title": title[:200],
                "body": desc[:700],
                "url": link,
                "video_url": link,
                "source": src["name"],
                "type": "youtube",
                "lang": src["lang"],
                "published_at": pub_dt or datetime.now(timezone.utc),
                "image": thumb,
            })
    except Exception as e:
        log.warning(f"YouTube RSS error ({src['name']}): {e}")
    return items

async def fetch_umamusume_official(session: aiohttp.ClientSession, src: dict, cutoff: datetime, ignore_age: bool) -> list[dict]:
    items = []
    now = datetime.now(timezone.utc)
    try:
        async with session.get(src["url"], headers=HEADERS, timeout=aiohttp.ClientTimeout(total=8)) as resp:
            if resp.status == 200:
                soup = BeautifulSoup(await resp.text(errors="ignore"), "html.parser")
                seen_links = set()
                for a in soup.find_all("a", href=True):
                    href = a["href"]
                    if "/news/" not in href or href.rstrip("/").endswith("/news"):
                        continue
                    full_url = urljoin(src["url"], href)
                    if full_url in seen_links:
                        continue
                    title = clean_text(a.get_text(" ", strip=True))
                    if len(title) < 12:
                        continue
                    seen_links.add(full_url)
                    img_tag = a.find("img")
                    img_url = urljoin(src["url"], img_tag["src"]) if img_tag and img_tag.get("src") else None
                    items.append({
                        "id": hashlib.sha256(full_url.encode()).hexdigest(),
                        "title": title[:200],
                        "body": "",
                        "url": full_url,
                        "source": src["name"],
                        "type": "web_official",
                        "lang": "en",
                        "published_at": now,
                        "image": img_url if (img_url and not is_bad_image(img_url)) else None,
                    })
                    if len(items) >= 8:
                        break
    except Exception:
        pass

    if not items:
        try:
            gnews_url = "https://news.google.com/rss/search?q=site:umamusume.com/news&hl=en-US&gl=US&ceid=US:en"
            async with session.get(gnews_url, headers=HEADERS, timeout=aiohttp.ClientTimeout(total=8)) as resp:
                if resp.status == 200:
                    feed = feedparser.parse(await resp.text(errors="ignore"))
                    for entry in feed.entries[:8]:
                        title = clean_text(entry.get("title", ""))
                        link = entry.get("link", "").strip()
                        if not title or not link:
                            continue
                        pub_dt = parse_entry_date(entry)
                        if not ignore_age and (not pub_dt or pub_dt < cutoff):
                            continue
                        items.append({
                            "id": hashlib.sha256(normalize_for_compare(title).encode()).hexdigest(),
                            "title": title[:200],
                            "body": clean_text(entry.get("summary", ""))[:700],
                            "url": link,
                            "source": src["name"],
                            "type": "web_official",
                            "lang": "en",
                            "published_at": pub_dt or now,
                            "image": None,
                        })
        except Exception:
            pass
    return items

async def fetch_game8_source(session: aiohttp.ClientSession, src: dict) -> list[dict]:
    items = []
    now = datetime.now(timezone.utc)
    try:
        async with session.get(src["url"], headers=HEADERS, timeout=aiohttp.ClientTimeout(total=8)) as resp:
            if resp.status != 200:
                return items
            soup = BeautifulSoup(await resp.text(errors="ignore"), "html.parser")
        main = soup.select_one(".archive-style-wrapper") or soup
        for heading in main.find_all(["h3", "h2"]):
            title = clean_text(heading.get_text(" ", strip=True))
            if len(title) < 12 or re.search(r"table of contents|related|comment|guide|popular", title, re.I):
                continue
            body_parts = []
            img_url = None
            sib = heading.find_next_sibling()
            steps = 0
            while sib and sib.name not in ("h2", "h3") and steps < 6:
                if not img_url and hasattr(sib, "find"):
                    img = sib.find("img")
                    if img:
                        cand = img.get("data-src") or img.get("src")
                        if cand and not is_bad_image(cand):
                            img_url = urljoin(src["url"], cand)
                txt = clean_text(sib.get_text(" ", strip=True)) if hasattr(sib, "get_text") else ""
                if len(txt) > 25:
                    body_parts.append(txt)
                sib = sib.find_next_sibling()
                steps += 1
            body = trim_sentences(" ".join(body_parts), 800)
            if not body and not img_url:
                continue
            anchor_id = heading.get("id")
            item_url = f"{src['url']}#{anchor_id}" if anchor_id else src["url"]
            items.append({
                "id": hashlib.sha256(f"game8:{normalize_for_compare(title)}".encode()).hexdigest(),
                "title": title[:200],
                "body": body,
                "url": item_url,
                "source": src["name"],
                "type": "web_game8",
                "lang": "en",
                "published_at": now,
                "image": img_url,
            })
            if len(items) >= 6:
                break
    except Exception as e:
        log.warning(f"Game8 scrape failed: {e}")
    return items

async def enrich_article(session: aiohttp.ClientSession, article: dict) -> dict:
    if article["type"] == "x":
        tweet_id = extract_tweet_id(article["url"])
        if tweet_id:
            try:
                async with session.get(f"https://api.fxtwitter.com/status/{tweet_id}", headers=HEADERS, timeout=aiohttp.ClientTimeout(total=8)) as resp:
                    if resp.status == 200:
                        tweet = (await resp.json(content_type=None)).get("tweet") or {}
                        if tweet.get("text"):
                            full_text = clean_text(tweet["text"])
                            parts = [p.strip() for p in tweet["text"].split("\n") if p.strip()]
                            article["title"] = clean_text(parts[0])[:180] if parts else full_text[:120]
                            article["body"] = full_text
                        media = tweet.get("media") or {}
                        photos = media.get("photos") or []
                        videos = media.get("videos") or []
                        if photos and photos[0].get("url"):
                            article["image"] = photos[0]["url"]
                        elif videos:
                            if videos[0].get("thumbnail_url"):
                                article["image"] = videos[0]["thumbnail_url"]
                            if videos[0].get("url"):
                                article["video_url"] = videos[0]["url"]
                        return article
            except Exception:
                pass

    if article["type"] in ("youtube", "web_game8"):
        return article
    if article.get("image") and len(article.get("body", "")) > 150:
        return article

    try:
        async with session.get(article["url"], headers=HEADERS, timeout=aiohttp.ClientTimeout(total=8), allow_redirects=True) as resp:
            if resp.status != 200:
                return article
            final_url = str(resp.url)
            if "news.google.com" not in final_url:
                article["url"] = final_url
            soup = BeautifulSoup(await resp.text(errors="ignore"), "html.parser")
    except Exception:
        return article

    if not article.get("image"):
        for prop in ("og:image", "twitter:image"):
            tag = soup.find("meta", attrs={"property": prop}) or soup.find("meta", attrs={"name": prop})
            if tag and tag.get("content") and not is_bad_image(tag["content"]):
                article["image"] = tag["content"]
                break

    if len(article.get("body", "")) < 150:
        paragraphs = [clean_text(p.get_text()) for p in soup.find_all("p") if len(clean_text(p.get_text())) > 45]
        if paragraphs:
            article["body"] = trim_sentences(" ".join(paragraphs[:3]), 850)
    return article

async def download_image_file(session: aiohttp.ClientSession, url: str) -> discord.File | None:
    if not url or is_bad_image(url):
        return None
    try:
        async with session.get(url, headers=HEADERS, timeout=aiohttp.ClientTimeout(total=8)) as resp:
            if resp.status != 200:
                return None
            ctype = (resp.headers.get("Content-Type") or "").lower()
            if not ctype.startswith("image/"):
                return None
            data = await resp.read()
            if len(data) < 3000 or len(data) > 8 * 1024 * 1024:
                return None
            ext = "png" if "png" in ctype else ("webp" if "webp" in ctype else "jpg")
            return discord.File(io.BytesIO(data), filename=f"umagp_news.{ext}")
    except Exception:
        return None

async def fetch_articles(ignore_age: bool = False, ignore_disabled: bool = False) -> list[dict]:
    now = datetime.now(timezone.utc)
    cutoff = now - timedelta(hours=MAX_ARTICLE_AGE_HOURS)
    db = load_db()
    disabled = set() if ignore_disabled else set(db.get("settings", {}).get("disabled_sources", []))
    active_sources = [s for s in SOURCES if s["id"] not in disabled]

    async def fetch_one(session: aiohttp.ClientSession, src: dict) -> list[dict]:
        try:
            if src["type"] == "youtube":
                return await fetch_youtube_source(session, src, cutoff, ignore_age)
            elif src["type"] == "web_official":
                return await fetch_umamusume_official(session, src, cutoff, ignore_age)
            elif src["type"] == "web_game8":
                return await fetch_game8_source(session, src)
            elif src["type"] == "x":
                return await fetch_x_source(session, src, cutoff, ignore_age)
            elif src["type"] == "facebook":
                return await fetch_facebook_source(session, src, cutoff, ignore_age)
        except Exception as e:
            log.warning(f"Source {src['id']} failed: {e}")
        return []

    async with aiohttp.ClientSession() as session:
        results = await asyncio.gather(*(fetch_one(session, s) for s in active_sources))

    articles = [item for sub in results for item in sub]
    articles.sort(key=lambda x: x["published_at"], reverse=True)
    return articles

# ================= GIAO DIỆN NÚT TƯƠNG TÁC (PERSISTENT VIEW) =================
class PersistentNewsView(discord.ui.View):
    def __init__(self, source_url: str | None = None, like_count: int = 0):
        super().__init__(timeout=None)
        self.like_btn.label = f"Thích ({like_count})" if like_count > 0 else "Thích"
        if isinstance(source_url, str) and source_url.startswith("http"):
            self.add_item(
                discord.ui.Button(
                    label="Mở bài gốc",
                    style=discord.ButtonStyle.link,
                    emoji="🔗",
                    url=source_url,
                )
            )

    @discord.ui.button(label="Thích", style=discord.ButtonStyle.secondary, emoji="❤️", custom_id="umagp:like")
    async def like_btn(self, interaction: discord.Interaction, button: discord.ui.Button):
        msg_id = str(interaction.message.id)
        db = load_db()
        likes = db.setdefault("likes", {})
        likers = list(likes.get(msg_id, []))
        uid = str(interaction.user.id)
        if uid in likers:
            likers.remove(uid)
        else:
            likers.append(uid)
        likes[msg_id] = likers
        save_db(db)

        src_url = interaction.message.embeds[0].url if interaction.message.embeds else None
        new_view = PersistentNewsView(source_url=src_url, like_count=len(likers))
        await interaction.response.edit_message(view=new_view)

    @discord.ui.button(label="Lưu tin", style=discord.ButtonStyle.secondary, emoji="⭐", custom_id="umagp:save")
    async def save_btn(self, interaction: discord.Interaction, button: discord.ui.Button):
        await interaction.response.defer(ephemeral=True)
        if not interaction.message.embeds:
            await interaction.followup.send("Không tìm thấy nội dung bản tin để lưu.", ephemeral=True)
            return

        embed = interaction.message.embeds[0]
        users = load_users()
        profile = get_user_profile(users, interaction.user.id)
        entry = {
            "title": (embed.title or "Bản tin Umamusume")[:180],
            "url": embed.url or "",
            "saved_at": datetime.now(VN_TZ).strftime("%d/%m/%Y %H:%M"),
        }
        if not any(b.get("url") == entry["url"] and b.get("title") == entry["title"] for b in profile["bookmarks"]):
            profile["bookmarks"].append(entry)
            profile["bookmarks"] = profile["bookmarks"][-30:]
            save_users(users)

        dm_note = "đã lưu vào `/my-bookmarks` và gửi bản sao qua tin nhắn riêng (DM)."
        try:
            await interaction.user.send(content="⭐ **Bản tin bạn đã lưu:**", embed=embed)
        except Exception:
            dm_note = "đã lưu vào `/my-bookmarks` (không gửi được DM vì bạn đang khóa tin nhắn riêng)."
        await interaction.followup.send(f"Đã lưu thành công — {dm_note}", ephemeral=True)

    @discord.ui.button(label="AI Giải thích", style=discord.ButtonStyle.primary, emoji="🧠", custom_id="umagp:explain")
    async def explain_btn(self, interaction: discord.Interaction, button: discord.ui.Button):
        await interaction.response.defer(ephemeral=True)
        if not interaction.message.embeds:
            await interaction.followup.send("Không tìm thấy nội dung để phân tích.", ephemeral=True)
            return
        embed = interaction.message.embeds[0]
        answer = await asyncio.to_thread(gemini_explain_news_sync, embed.title or "", embed.description or "")
        out = discord.Embed(
            title=f"🧠 Giải thích nhanh: {(embed.title or '')[:180]}",
            description=answer,
            color=0x5865F2,
        )
        out.set_footer(text=f"UmaGP AI • {GEMINI_MODEL}")
        await interaction.followup.send(embed=out, ephemeral=True)

class QuizView(discord.ui.View):
    def __init__(self, options: list[str], correct_index: int, explanation: str, owner_id: int):
        super().__init__(timeout=120)
        self.correct_index = correct_index
        self.explanation = explanation
        self.owner_id = owner_id
        self.answered = False
        self.message: discord.Message | None = None
        labels = ["A", "B", "C", "D"]
        for i, _opt in enumerate(options):
            btn = discord.ui.Button(
                label=labels[i],
                style=discord.ButtonStyle.secondary,
                custom_id=f"quiz:{i}",
                row=0,
            )
            btn.callback = self._make_callback(i)
            self.add_item(btn)

    def _make_callback(self, idx: int):
        async def callback(interaction: discord.Interaction):
            if interaction.user.id != self.owner_id:
                await interaction.response.send_message(
                    "Câu hỏi này của người khác! Hãy gõ `/uma-quiz` để nhận câu riêng nhé.",
                    ephemeral=True,
                )
                return
            if self.answered:
                await interaction.response.send_message("Bạn đã trả lời câu này rồi.", ephemeral=True)
                return

            self.answered = True
            for i, child in enumerate(self.children):
                child.disabled = True
                if i == self.correct_index:
                    child.style = discord.ButtonStyle.success
                elif i == idx and idx != self.correct_index:
                    child.style = discord.ButtonStyle.danger

            users = load_users()
            profile = get_user_profile(users, interaction.user.id)
            profile["quiz_played"] += 1
            if idx == self.correct_index:
                profile["quiz_score"] += 1
                profile["carats"] += 100
                verdict = "✅ **Chính xác!** (+1 điểm Quiz, +100 💎 Carats)"
                color = 0x2ECC71
            else:
                labels = ["A", "B", "C", "D"]
                verdict = f"❌ **Chưa đúng rồi!** Đáp án đúng là **{labels[self.correct_index]}**."
                color = 0xE74C3C
            save_users(users)

            embed = interaction.message.embeds[0]
            embed.color = color
            embed.add_field(
                name="Kết quả",
                value=f"{verdict}\n{self.explanation}"[:1024],
                inline=False,
            )
            await interaction.response.edit_message(embed=embed, view=self)
        return callback

    async def on_timeout(self):
        if self.answered or not self.message:
            return
        for child in self.children:
            child.disabled = True
        try:
            await self.message.edit(view=self)
        except Exception:
            pass

# ================= ĐÓNG GÓI BẢN TIN SONG NGỮ =================
async def build_news_payload(article: dict, ping_role_id: str = "") -> tuple[str | None, discord.Embed, discord.File | None, dict]:
    async with aiohttp.ClientSession() as session:
        article = await enrich_article(session, dict(article))
        image_url = article.get("image") or FALLBACK_BANNER
        image_file = await download_image_file(session, image_url)

        raw_title = article["title"]
        raw_body = article.get("body", "").strip()
        src_lang = article.get("lang", "en")

        default_cat, embed_color = detect_category(raw_title, raw_body, article["type"])
        ai_result = await asyncio.to_thread(
            gemini_edit_news_sync, raw_title, raw_body or raw_title, article["source"]
        )

        if ai_result:
            category = ai_result.get("category") or default_cat
            vi_title = ai_result["vi_title"]
            vi_body = ai_result["vi_body"]
            en_title = ai_result["en_title"]
            en_body = ai_result["en_body"]
            ai_badge = f"✨ Gemini AI ({GEMINI_MODEL})"
        else:
            category = default_cat
            vi_title = await fallback_translate(session, raw_title, "vi", source_lang=src_lang)
            if raw_body:
                vi_body = trim_sentences(await fallback_translate(session, raw_body, "vi", source_lang=src_lang), 700)
            else:
                vi_body = (
                    f"Video mới nhất vừa được đăng tải trên kênh {article['source']}."
                    if article["type"] == "youtube"
                    else f"Thông tin mới nhất vừa được cập nhật từ {article['source']}."
                )

            if src_lang == "en":
                en_title = strip_hashtags(raw_title)
                en_body = trim_sentences(raw_body, 700) if raw_body else (
                    f"Latest video uploaded on {article['source']}."
                    if article["type"] == "youtube"
                    else f"Latest update published on {article['source']}."
                )
            else:
                en_title = await fallback_translate(session, raw_title, "en", source_lang=src_lang)
                en_body = (
                    trim_sentences(await fallback_translate(session, raw_body, "en", source_lang=src_lang), 700)
                    if raw_body
                    else f"Latest update published on {article['source']}."
                )
            ai_badge = "Auto Translate"

    vi_section = f"🇻🇳 **Tiếng Việt**\n{vi_body}"
    en_section = f"🇬🇧 **English**\n**{en_title}**\n{en_body}"

    embed = discord.Embed(
        title=f"[{category}] {vi_title[:210]}",
        url=article["url"],
        description=f"{vi_section}\n\n{en_section}"[:4000],
        color=embed_color,
        timestamp=article.get("published_at") or datetime.now(timezone.utc),
    )
    embed.set_author(name=f"UMAGP NEWS • {article['source'].upper()}")
    embed.set_footer(text=f"Uma Grand Prix Newsroom • {ai_badge} • Nguồn: {article['source']}")

    if image_file:
        embed.set_image(url=f"attachment://{image_file.filename}")
    elif image_url and not is_bad_image(image_url):
        embed.set_image(url=image_url)

    content_lines = []
    if ping_role_id:
        content_lines.append(f"<@&{ping_role_id}>")
    if article.get("video_url"):
        content_lines.append(f"▶️ **Xem video:** {article['video_url']}")

    content = "\n".join(content_lines) if content_lines else None
    meta = {
        "title": vi_title[:160],
        "en_title": en_title[:160],
        "url": article["url"],
        "source": article["source"],
        "category": category,
        "snippet": vi_body[:220],
        "date": datetime.now(VN_TZ).strftime("%d/%m/%Y %H:%M"),
        "fingerprint": f"{en_title} {en_body}",
    }
    return content, embed, image_file, meta

# ================= DISCORD BOT, AUDIT LOG & TÁC VỤ NỀN =================
intents = discord.Intents.default()
bot = commands.Bot(command_prefix="!", intents=intents)
last_check_time: str = "Chưa có"

async def send_admin_log(interaction: discord.Interaction, action: str, detail: str):
    db = load_db()
    log_ch_id = get_admin_log_channel_id(db)
    if not log_ch_id:
        return
    try:
        ch = bot.get_channel(log_ch_id) or await bot.fetch_channel(log_ch_id)
        embed = discord.Embed(
            title=f"🛡️ Audit Log: {action}",
            description=detail[:3500],
            color=0x34495E,
            timestamp=datetime.now(timezone.utc),
        )
        embed.add_field(name="Người thực hiện", value=f"{interaction.user.mention} (`{interaction.user.id}`)", inline=True)
        if interaction.channel:
            embed.add_field(name="Tại kênh", value=interaction.channel.mention, inline=True)
        embed.set_footer(text="UmaGP Admin Audit Log")
        await ch.send(embed=embed)
    except Exception as e:
        log.warning(f"Audit log send failed: {e}")

async def run_news_check(force: bool = False) -> int:
    global last_check_time
    last_check_time = datetime.now(VN_TZ).strftime("%H:%M:%S %d/%m/%Y")

    db = load_db()
    target_ch_id = get_target_channel_id(db)
    if not target_ch_id:
        log.warning("Chưa cấu hình NEWS_CHANNEL_ID.")
        return 0

    channel = bot.get_channel(target_ch_id) or await bot.fetch_channel(target_ch_id)
    ping_role_id = get_ping_role_id(db)
    auto_thread = db.get("settings", {}).get("auto_thread", False)

    seen_set = set(db.get("seen", []))
    recent_texts = list(db.get("recent_texts", []))
    archive = list(db.get("archive", []))
    articles = await fetch_articles(ignore_age=False)

    if not db.get("initialized") and not force:
        for art in articles:
            seen_set.add(art["id"])
            recent_texts.append(f"{art['title']} {art.get('body', '')}")
        db["seen"] = list(seen_set)
        db["recent_texts"] = recent_texts
        db["initialized"] = True
        save_db(db)
        log.info(f"First run: seeded {len(articles)} items.")
        return 0

    posted = 0
    for art in articles:
        if posted >= MAX_POSTS_PER_CYCLE:
            break
        if art["id"] in seen_set:
            continue
        if is_duplicate_content(f"{art['title']} {art.get('body', '')}", recent_texts):
            seen_set.add(art["id"])
            continue

        try:
            content, embed, img_file, meta = await build_news_payload(art, ping_role_id=ping_role_id)
            if is_duplicate_content(meta["fingerprint"], recent_texts):
                seen_set.add(art["id"])
                continue

            mentions = discord.AllowedMentions(roles=True) if ping_role_id else discord.AllowedMentions.none()
            view = PersistentNewsView(source_url=art["url"], like_count=0)
            kwargs = {"embed": embed, "view": view, "allowed_mentions": mentions}
            if content:
                kwargs["content"] = content
            if img_file:
                kwargs["file"] = img_file

            msg = await channel.send(**kwargs)
            if auto_thread and isinstance(channel, discord.TextChannel):
                try:
                    await msg.create_thread(name=f"💬 {meta['title'][:85]}", auto_archive_duration=1440)
                except Exception as te:
                    log.warning(f"Cannot create thread: {te}")

            seen_set.add(art["id"])
            recent_texts.append(meta["fingerprint"])
            archive.append({k: v for k, v in meta.items() if k != "fingerprint"})
            posted += 1
            await asyncio.sleep(2)
        except Exception as e:
            log.error(f"Failed to post '{art['title']}': {e}")

    db["seen"] = list(seen_set)
    db["recent_texts"] = recent_texts
    db["archive"] = archive
    db["initialized"] = True
    save_db(db)
    return posted

@tasks.loop(minutes=POLL_MINUTES)
async def news_loop():
    await run_news_check(force=False)

@news_loop.before_loop
async def before_news_loop():
    await bot.wait_until_ready()

@tasks.loop(hours=12)
async def pool_sync_loop():
    await sync_uma_pool_from_api(force=True)

@pool_sync_loop.before_loop
async def before_pool_sync_loop():
    await bot.wait_until_ready()

@tasks.loop(minutes=1)
async def daily_digest_loop():
    db = load_db()
    settings = db.get("settings", {})
    if not settings.get("auto_digest"):
        return
    now_vn = datetime.now(VN_TZ)
    today = now_vn.strftime("%Y-%m-%d")
    target_hour = int(settings.get("digest_hour", 20))
    if now_vn.hour != target_hour or now_vn.minute != 0 or settings.get("last_digest_date") == today:
        return

    target_ch_id = get_target_channel_id(db)
    if not target_ch_id:
        return

    settings["last_digest_date"] = today
    save_db(db)

    try:
        channel = bot.get_channel(target_ch_id) or await bot.fetch_channel(target_ch_id)
        articles = await fetch_articles(ignore_age=True)
        if not articles:
            return
        summary = await asyncio.to_thread(gemini_digest_sync, articles)
        embed = discord.Embed(
            title=f"🗞️ Bản Tin Cuối Ngày ({now_vn.strftime('%d/%m/%Y')})",
            description=summary,
            color=0xD71920,
            timestamp=datetime.now(timezone.utc),
        )
        embed.set_footer(text=f"UmaGP Daily Digest • Powered by {GEMINI_MODEL}")
        await channel.send(embed=embed)
    except Exception as e:
        log.error(f"Auto-digest failed: {e}")

@daily_digest_loop.before_loop
async def before_digest_loop():
    await bot.wait_until_ready()

@tasks.loop(minutes=5)
async def birthday_loop():
    db = load_db()
    settings = db.get("settings", {})
    if not settings.get("auto_birthday", True):
        return

    now_vn = datetime.now(VN_TZ)
    today = now_vn.strftime("%Y-%m-%d")
    if now_vn.hour < 8 or settings.get("last_birthday_date") == today:
        return

    if _BDAY_FAIL_STATE["date"] != today:
        _BDAY_FAIL_STATE["date"] = today
        _BDAY_FAIL_STATE["count"] = 0
    if _BDAY_FAIL_STATE["count"] >= 3:
        return

    target_ch_id = get_target_channel_id(db)
    if not target_ch_id:
        return

    async with aiohttp.ClientSession() as session:
        bday_list, status, info = await find_birthdays_for_date(session, now_vn.month, now_vn.day)
        if status == "error":
            _BDAY_FAIL_STATE["count"] += 1
            log.warning(f"Auto-birthday API error ({_BDAY_FAIL_STATE['count']}/3): {info}")
            return
        if status == "no_field":
            log.warning(f"Auto-birthday chưa đọc được ngày sinh từ character/list ({info}).")
            settings["last_birthday_date"] = today
            save_db(db)
            return

        settings["last_birthday_date"] = today
        save_db(db)
        if not bday_list:
            return

        try:
            channel = bot.get_channel(target_ch_id) or await bot.fetch_channel(target_ch_id)
            for item in bday_list[:5]:
                name_en = _pick(item, "name_en", "name", "chara_name", default="Uma Musume")
                name_jp = _pick(item, "name_jp", "jp_name")
                cid = _pick(item, "id", "chara_id")
                img = _extract_image_url(item)
                if not img and cid:
                    img = _extract_image_url(await umapyoi_get(session, f"character/images/{cid}"))

                title_name = f"{name_en} ({name_jp})" if name_jp else name_en
                embed = discord.Embed(
                    title=f"🎂 Chúc mừng sinh nhật {title_name}!",
                    description=(
                        f"Hôm nay (**{now_vn.strftime('%d/%m')}**) là ngày sinh nhật của **{name_en}**! "
                        "Cùng gửi lời chúc mừng tại Học viện Tracen nhé! 🎉"
                    ),
                    color=0xFF69B4,
                    timestamp=datetime.now(timezone.utc),
                )
                if img:
                    embed.set_image(url=img)
                embed.set_footer(text="UmaGP Birthday Alert • Data by Umapyoi API")
                await channel.send(embed=embed)
                await asyncio.sleep(1.5)
        except Exception as e:
            _BDAY_FAIL_STATE["count"] += 1
            log.error(f"Auto-birthday post failed: {e}")

@birthday_loop.before_loop
async def before_birthday_loop():
    await bot.wait_until_ready()

@bot.tree.error
async def on_app_command_error(interaction: discord.Interaction, error: app_commands.AppCommandError):
    if isinstance(error, app_commands.MissingPermissions):
        msg = "🚫 Lệnh này chỉ dành cho **Admin**."
    elif isinstance(error, app_commands.BotMissingPermissions):
        msg = f"🚫 Bot thiếu quyền thực thi trên server: `{', '.join(error.missing_permissions)}`"
    else:
        log.error(f"Slash command error: {error}")
        msg = f"❌ Đã xảy ra lỗi: `{error}`"
    try:
        if interaction.response.is_done():
            await interaction.followup.send(msg, ephemeral=True)
        else:
            await interaction.response.send_message(msg, ephemeral=True)
    except Exception:
        pass

@bot.event
async def on_ready():
    log.info(f"Logged in as {bot.user} (Gemini: {'ON - ' + GEMINI_MODEL if ai_client else 'OFF'})")
    if not getattr(bot, "_views_added", False):
        bot.add_view(PersistentNewsView())
        bot._views_added = True
    try:
        if GUILD_ID:
            guild = discord.Object(id=GUILD_ID)
            bot.tree.copy_global_to(guild=guild)
            synced = await bot.tree.sync(guild=guild)
        else:
            synced = await bot.tree.sync()
        log.info(f"Synced {len(synced)} slash commands.")
    except Exception as e:
        log.error(f"Slash command sync failed: {e}")

    if not pool_sync_loop.is_running():
        pool_sync_loop.start()
    if not news_loop.is_running():
        news_loop.start()
    if not daily_digest_loop.is_running():
        daily_digest_loop.start()
    if not birthday_loop.is_running():
        birthday_loop.start()

# ================= NHÓM LỆNH AI & TRA CỨU GAME (MEMBER) =================
@bot.tree.command(name="ask", description="Hỏi đáp Gemini AI về Umamusume: Pretty Derby")
@app_commands.describe(cau_hoi="Nhập câu hỏi của bạn")
async def ask_cmd(interaction: discord.Interaction, cau_hoi: str):
    await interaction.response.defer()
    answer = await asyncio.to_thread(gemini_ask_sync, cau_hoi)
    embed = discord.Embed(title=f"💬 {cau_hoi[:200]}", description=answer, color=0xD71920)
    embed.set_footer(text=f"UmaGP AI Assistant • Powered by {GEMINI_MODEL}")
    await interaction.followup.send(embed=embed)

@bot.tree.command(name="uma-profile", description="Tra cứu hồ sơ nhân vật Umamusume kèm ảnh thật (Umapyoi + AI)")
@app_commands.describe(ten_nhan_vat="Ví dụ: Oguri Cap, Kitasan Black, Gold Ship")
async def uma_profile(interaction: discord.Interaction, ten_nhan_vat: str):
    await interaction.response.defer()
    info, (char_data, img_url) = await asyncio.gather(
        asyncio.to_thread(gemini_profile_sync, ten_nhan_vat),
        find_umapyoi_character(ten_nhan_vat),
    )

    color = 0xD71920
    display_name = ten_nhan_vat[:120]
    if isinstance(char_data, dict):
        en = _pick(char_data, "name_en", "name")
        jp = _pick(char_data, "name_jp")
        if en:
            display_name = f"{en} ({jp})" if jp else en
        hex_color = _pick(char_data, "color_main", "color").lstrip("#")
        if re.fullmatch(r"[0-9a-fA-F]{6}", hex_color):
            color = int(hex_color, 16)

    embed = discord.Embed(
        title=f"🐎 Hồ sơ Uma: {display_name}",
        description=info,
        color=color,
    )
    if img_url:
        embed.set_thumbnail(url=img_url)
    embed.set_footer(text=f"UmaGP Wiki AI ({GEMINI_MODEL}) • Ảnh từ Umapyoi API")
    await interaction.followup.send(embed=embed)

@bot.tree.command(name="uma-banner", description="Xem các Banner Gacha (Trainee & Support) đang mở hiện tại")
async def uma_banner(interaction: discord.Interaction):
    await interaction.response.defer()
    async with aiohttp.ClientSession() as session:
        gacha_raw, support_raw = await asyncio.gather(
            umapyoi_get(session, "gacha/current"),
            umapyoi_get(session, "support/current"),
        )

    gacha_items = _as_list(gacha_raw)
    support_items = _as_list(support_raw)

    if not gacha_items and not support_items:
        await interaction.followup.send("Hiện không lấy được dữ liệu Banner từ Umapyoi API.")
        return

    embed = discord.Embed(
        title="🎰 Banner đang mở hiện tại (Umapyoi API)",
        color=0xD71920,
        timestamp=datetime.now(timezone.utc),
    )
    banner_img = None

    if gacha_items:
        lines = []
        for g in gacha_items[:6]:
            if not isinstance(g, dict):
                continue
            name = _pick(g, "name", "title", "name_en", "name_jp", default="Banner Scout")
            end_t = _format_api_time(_pick(g, "end_date", "end_time", "end"))
            lines.append(f"• **{name}**\n  Kết thúc: {end_t}")
            if not banner_img:
                banner_img = _extract_image_url(g)
        if lines:
            embed.add_field(name="🐎 Gacha / Scout", value="\n".join(lines)[:1024], inline=False)

    if support_items:
        s_lines = []
        for s in support_items[:6]:
            if not isinstance(s, dict):
                continue
            name = _pick(s, "title_en", "name_en", "title", "name_jp", default="Support Card")
            rarity = _pick(s, "rarity_string", "rarity")
            prefix = f"[{rarity}] " if rarity else ""
            s_lines.append(f"• {prefix}**{name}**")
            if not banner_img:
                banner_img = _extract_image_url(s)
        if s_lines:
            embed.add_field(name="🃏 Support Card nổi bật", value="\n".join(s_lines)[:1024], inline=False)

    if banner_img:
        embed.set_image(url=banner_img)
    embed.set_footer(text="Data by Umapyoi API")
    await interaction.followup.send(embed=embed)

@bot.tree.command(name="uma-event", description="Xem các sự kiện & thông báo event mới nhất (Umapyoi + Official)")
async def uma_event(interaction: discord.Interaction):
    await interaction.response.defer()
    events = []
    source_label = "Umapyoi API (/news/en/latest/32/)"
    api_err = None

    async with aiohttp.ClientSession() as session:
        raw, api_err = await umapyoi_get_raw(session, "news/en/latest/32/")
        news_items = _as_list(raw) if raw is not None else []
        for item in news_items:
            if not isinstance(item, dict):
                continue
            title = _pick(item, "title", "headline", "name_en", "name")
            body = clean_text(_pick(item, "message", "body", "content", "summary", "text"))
            hay = f"{title} {body}".lower()
            if title and any(kw in hay for kw in EVENT_KEYWORDS):
                events.append({
                    "title": title,
                    "url": _pick(item, "url", "link"),
                    "time": _pick(item, "post_at", "time_posted", "published_at", "date", "created_at", "start_date"),
                    "img": _extract_image_url(item),
                    "snippet": body[:160],
                })
            if len(events) >= 6:
                break

    if not events:
        try:
            scraped = await asyncio.wait_for(fetch_articles(ignore_age=True), timeout=15)
            for art in scraped:
                hay = f"{art['title']} {art.get('body', '')}".lower()
                if any(kw in hay for kw in EVENT_KEYWORDS):
                    events.append({
                        "title": art["title"],
                        "url": art.get("url", ""),
                        "time": int(art["published_at"].timestamp()) if art.get("published_at") else "",
                        "img": art.get("image"),
                        "snippet": art.get("body", "")[:160],
                    })
                if len(events) >= 6:
                    break
            if events:
                source_label = f"Nguồn dự phòng (Umapyoi lỗi: {api_err})" if api_err else "Nguồn Official/Game8"
        except asyncio.TimeoutError:
            pass

    if not events:
        detail = f" (`{api_err}`)" if api_err else ""
        await interaction.followup.send(f"Hiện chưa lọc được sự kiện mới nào{detail}.")
        return

    embed = discord.Embed(
        title="🎉 Sự kiện & Thông báo nổi bật (Umamusume)",
        color=0x2ECC71,
        timestamp=datetime.now(timezone.utc),
    )
    ev_img = None
    for ev in events[:6]:
        time_txt = _format_api_time(ev["time"]) if ev["time"] else "Xem chi tiết bài viết"
        lines = [f"Thời gian: {time_txt}"]
        if ev["snippet"]:
            lines.append(ev["snippet"])
        if ev["url"] and ev["url"].startswith("http"):
            lines.append(f"[Xem chi tiết]({ev['url']})")
        embed.add_field(name=f"📌 {ev['title'][:240]}", value="\n".join(lines)[:1024], inline=False)
        if not ev_img and ev["img"] and not is_bad_image(ev["img"]):
            ev_img = ev["img"]

    if ev_img:
        embed.set_image(url=ev_img)
    embed.set_footer(text=f"Data by {source_label}"[:200])
    await interaction.followup.send(embed=embed)

@bot.tree.command(name="uma-birthday", description="Kiểm tra sinh nhật nhân vật Umamusume (bỏ trống để xem hôm nay)")
@app_commands.describe(ngay="Ngày (1-31, tuỳ chọn để tra thử)", thang="Tháng (1-12, tuỳ chọn để tra thử)")
async def uma_birthday(interaction: discord.Interaction, ngay: int | None = None, thang: int | None = None):
    await interaction.response.defer()
    now_vn = datetime.now(VN_TZ)
    day = ngay if ngay is not None else now_vn.day
    month = thang if thang is not None else now_vn.month

    try:
        datetime(2024, month, day)
    except ValueError:
        await interaction.followup.send(f"Ngày/tháng không hợp lệ (**{day:02d}/{month:02d}**).")
        return

    async with aiohttp.ClientSession() as session:
        bday_list, status, info = await find_birthdays_for_date(session, month, day)
        if status == "error":
            await interaction.followup.send(f"❌ Không tải được `character/list` từ Umapyoi API: `{info}`")
            return
        if status == "no_field":
            await interaction.followup.send(
                "Danh sách `character/list` chưa có trường ngày sinh để tự lọc.\n"
                f"Thông tin kiểm tra: `{info}`"
            )
            return

        if not bday_list:
            await interaction.followup.send(
                f"Ngày **{day:02d}/{month:02d}** không có sinh nhật nhân vật Umamusume nào trong `character/list` "
                "(đa số nhân vật sinh vào tháng 1–6; thử `/uma-birthday ngay:6 thang:3` để kiểm tra Gold Ship)."
            )
            return

        lines = []
        img = None
        for item in bday_list[:8]:
            en = _pick(item, "name_en", "name", default="Uma Musume")
            jp = _pick(item, "name_jp")
            lines.append(f"🎂 **{en}**" + (f" ({jp})" if jp else ""))
            if not img:
                img = _extract_image_url(item)
                cid = _pick(item, "id", "chara_id")
                if not img and cid:
                    img = _extract_image_url(await umapyoi_get(session, f"character/images/{cid}"))

    embed = discord.Embed(
        title=f"🎉 Sinh nhật ngày {day:02d}/{month:02d} tại Học viện Tracen",
        description="\n".join(lines),
        color=0xFF69B4,
        timestamp=datetime.now(timezone.utc),
    )
    if img:
        embed.set_image(url=img)
    embed.set_footer(text="Data by Umapyoi API (character/list)")
    await interaction.followup.send(embed=embed)

@bot.tree.command(name="uma-pool", description="Xem số lượng Umamusume hiện có trong bể Gacha & trạng thái đồng bộ Umapyoi API")
async def uma_pool(interaction: discord.Interaction):
    await interaction.response.defer()
    if not POOL_SYNC_INFO["synced"]:
        await sync_uma_pool_from_api(force=False)

    embed = discord.Embed(
        title="📚 Thông tin bể nhân vật Umamusume",
        color=0x5EC940 if POOL_SYNC_INFO["synced"] else 0xE67E22,
        timestamp=datetime.now(timezone.utc),
    )
    embed.add_field(name="Tổng số Uma", value=f"**{len(ALL_GACHA_POOL)}** nhân vật", inline=True)
    embed.add_field(
        name="Phân bổ độ hiếm",
        value=f"🌈 **3★:** {len(POOL_3STAR)}\n⭐ **2★:** {len(POOL_2STAR)}\n🔹 **1★:** {len(POOL_1STAR)}",
        inline=True,
    )
    embed.add_field(
        name="Nguồn dữ liệu",
        value=f"{POOL_SYNC_INFO['source']}\nCập nhật: `{POOL_SYNC_INFO['last_sync']}`",
        inline=True,
    )
    embed.add_field(
        name="Thống kê lọc từ Umapyoi API",
        value=(
            f"• Tổng mục API trả về: **{POOL_SYNC_INFO['raw_api_count']}**\n"
            f"• Đã lọc bỏ NPC: **{POOL_SYNC_INFO['npc_filtered']}**\n"
            f"• Bỏ qua do chưa có ảnh: **{POOL_SYNC_INFO['no_img_filtered']}**\n"
            f"• Đã lưu link ảnh sẵn: **{len(UMAPYOI_IMG_URL_CACHE)}**"
        ),
        inline=False,
    )
    if POOL_SYNC_INFO.get("error"):
        embed.add_field(name="⚠️ Ghi chú đồng bộ", value=POOL_SYNC_INFO["error"][:500], inline=False)

    sample = random.sample(POOL_3STAR, min(12, len(POOL_3STAR)))
    embed.add_field(name="✨ Một vài nhân vật 3★ trong bể", value=", ".join(sample), inline=False)
    embed.set_footer(text="Tự động đồng bộ từ Umapyoi API mỗi 12 giờ • Dùng cho /uma-gacha, /uma-race, /uma-guess")
    await interaction.followup.send(embed=embed)

@bot.tree.command(name="uma-build", description="Gợi ý cách build chỉ số và Support Card cho nhân vật")
@app_commands.describe(ten_nhan_vat="Tên nhân vật", cu_ly="Cự ly ưu tiên (tuỳ chọn)")
@app_commands.choices(cu_ly=[
    app_commands.Choice(name="Sprint (Ngắn)", value="Sprint"),
    app_commands.Choice(name="Mile (Trung ngắn)", value="Mile"),
    app_commands.Choice(name="Medium (Trung bình)", value="Medium"),
    app_commands.Choice(name="Long (Dài)", value="Long"),
])
async def uma_build(interaction: discord.Interaction, ten_nhan_vat: str, cu_ly: str = ""):
    await interaction.response.defer()
    guide = await asyncio.to_thread(gemini_build_sync, ten_nhan_vat, cu_ly)
    title_suffix = f" ({cu_ly})" if cu_ly else ""
    embed = discord.Embed(
        title=f"🏋️ Hướng dẫn Build: {ten_nhan_vat[:100]}{title_suffix}",
        description=guide,
        color=0x2E86DE,
    )
    embed.set_footer(text=f"UmaGP Coach AI • Powered by {GEMINI_MODEL}")
    await interaction.followup.send(embed=embed)

@bot.tree.command(name="uma-skill", description="Giải thích hiệu ứng và điều kiện kích hoạt Skill")
@app_commands.describe(ten_skill="Ví dụ: Swinging Maestro, Angling and Scheming")
async def uma_skill(interaction: discord.Interaction, ten_skill: str):
    await interaction.response.defer()
    info = await asyncio.to_thread(gemini_skill_sync, ten_skill)
    embed = discord.Embed(
        title=f"📘 Phân tích Skill: {ten_skill[:120]}",
        description=info,
        color=0x9B59B6,
    )
    embed.set_footer(text=f"UmaGP Skill AI • Powered by {GEMINI_MODEL}")
    await interaction.followup.send(embed=embed)

@bot.tree.command(name="uma-translate", description="Dịch nhanh đoạn văn Nhật/Anh sang Tiếng Việt chuẩn thuật ngữ game")
@app_commands.describe(van_ban="Dán câu thông báo, tweet hoặc mô tả kỹ năng")
async def uma_translate(interaction: discord.Interaction, van_ban: str):
    await interaction.response.defer()
    result = None
    engine = "Auto Translate"
    if ai_client:
        try:
            prompt = (
                "Dịch văn bản sau sang tiếng Việt tự nhiên, chuẩn thuật ngữ Umamusume: Pretty Derby "
                "(chỉ trả về bản dịch, không giải thích thêm):\n\n"
                f"{van_ban[:2000]}"
            )
            result = await asyncio.to_thread(_gemini_text, prompt, "", 0.2)
            engine = f"✨ Gemini AI ({GEMINI_MODEL})"
        except Exception as e:
            log.warning(f"Gemini translate failed: {e}")

    if not result:
        async with aiohttp.ClientSession() as session:
            result = await fallback_translate(session, van_ban, "vi")

    embed = discord.Embed(title="🌐 Bản dịch nhanh (JP/EN → VI)", color=0x1ABC9C)
    embed.add_field(name="Gốc", value=van_ban[:1000], inline=False)
    embed.add_field(name="🇻🇳 Tiếng Việt", value=result[:1000], inline=False)
    embed.set_footer(text=f"UmaGP Translator • {engine}")
    await interaction.followup.send(embed=embed)

# ================= NHÓM LỆNH MINI-GAME & CỘNG ĐỒNG (MEMBER) =================
@bot.tree.command(name="daily", description="Điểm danh nhận 3.000 Carats mỗi ngày để quay Gacha")
async def daily_cmd(interaction: discord.Interaction):
    users = load_users()
    profile = get_user_profile(users, interaction.user.id)
    today = datetime.now(VN_TZ).strftime("%Y-%m-%d")
    if profile["last_daily"] == today:
        await interaction.response.send_message(
            f"Bạn đã điểm danh hôm nay rồi! Số dư hiện tại: **{profile['carats']:,}** 💎 Carats.",
            ephemeral=True,
        )
        return
    profile["last_daily"] = today
    profile["carats"] += 3000
    save_users(users)
    embed = discord.Embed(
        title="🎁 Điểm danh thành công!",
        description=(
            f"Bạn nhận được **+3,000 💎 Carats**!\n"
            f"Số dư hiện tại: **{profile['carats']:,} 💎 Carats** (quay được **{profile['carats'] // 150}** lượt `/uma-gacha`)."
        ),
        color=0x2ECC71,
    )
    await interaction.response.send_message(embed=embed)

@bot.tree.command(name="uma-gacha", description="Giả lập quay Pretty Derby Scout kèm ảnh kết quả 3-4-3")
@app_commands.choices(so_luot=[
    app_commands.Choice(name="1 lượt (150 Carats)", value=1),
    app_commands.Choice(name="10 lượt (1,500 Carats)", value=10),
])
async def uma_gacha(interaction: discord.Interaction, so_luot: int = 10):
    await interaction.response.defer()
    embed, file, err = await execute_gacha_roll(interaction.user.id, so_luot)
    if err:
        await interaction.followup.send(err, ephemeral=True)
        return
    await interaction.followup.send(embed=embed, file=file, view=GachaResultView(interaction.user.id))

@bot.tree.command(name="uma-collection", description="Xem Thẻ Hồ Sơ Huấn Luyện Viên và bộ sưu tập nhân vật Uma")
@app_commands.describe(thanh_vien="Chọn thành viên muốn xem (bỏ trống để xem của chính bạn)")
async def uma_collection(interaction: discord.Interaction, thanh_vien: discord.Member | None = None):
    await interaction.response.defer()
    if not POOL_SYNC_INFO["synced"]:
        await sync_uma_pool_from_api(force=False)

    target = thanh_vien or interaction.user
    users = load_users()
    profile = get_user_profile(users, target.id)
    owned = list(profile.get("owned_chars", []))

    pool2 = set(POOL_2STAR)
    pool1 = set(POOL_1STAR)
    ranked_owned = sorted(
        owned,
        key=lambda n: (2 if n in pool1 else (1 if n in pool2 else 0), n),
    )[:6]

    avatar_bytes = None
    try:
        avatar_bytes = await target.display_avatar.with_size(256).read()
    except Exception:
        pass

    showcase = []
    if ranked_owned:
        async with aiohttp.ClientSession() as session:
            await ensure_umapyoi_char_cache(session)
            thumbs = await asyncio.gather(*(_fetch_uma_thumb_bytes(session, n) for n in ranked_owned))
        for n, tb in zip(ranked_owned, thumbs):
            st = 1 if n in pool1 else (2 if n in pool2 else 3)
            showcase.append((n, st, tb))

    img_buf = await asyncio.to_thread(
        render_collection_card_sync,
        target.display_name,
        avatar_bytes,
        profile,
        showcase,
    )
    file = discord.File(img_buf, filename="uma_collection.png")
    embed = discord.Embed(
        title=f"🪪 Bộ sưu tập Uma của {target.display_name}",
        color=0x5EC940,
    )
    embed.set_image(url="attachment://uma_collection.png")
    if owned:
        owned_3 = [n for n in owned if n not in pool1 and n not in pool2]
        if owned_3:
            embed.add_field(
                name=f"🌈 Danh sách 3★ đang sở hữu ({len(owned_3)}/{len(POOL_3STAR)})",
                value=", ".join(owned_3)[:1000],
                inline=False,
            )
    await interaction.followup.send(embed=embed, file=file)

@bot.tree.command(name="uma-race", description="Mở giải đua ngựa Umamusume đặt cược Carats trực tiếp (thắng x3)")
@app_commands.describe(tien_cuoc="Số Carats mỗi người đặt cược (100 - 5,000, mặc định 500)")
async def uma_race(interaction: discord.Interaction, tien_cuoc: int = 500):
    ch_id = interaction.channel_id
    if ch_id in ACTIVE_RACES:
        await interaction.response.send_message("🏁 Đang có một giải đua diễn ra tại kênh này, chờ xong đã nhé!", ephemeral=True)
        return
    if tien_cuoc < 100 or tien_cuoc > 5000:
        await interaction.response.send_message("Mức cược hợp lệ nằm trong khoảng **100** đến **5,000** 💎 Carats.", ephemeral=True)
        return

    ACTIVE_RACES.add(ch_id)
    try:
        runners = random.sample(POOL_3STAR + POOL_2STAR, 5)
        icons = ["1️⃣", "2️⃣", "3️⃣", "4️⃣", "5️⃣"]
        view = RaceBetView(runners, tien_cuoc)
        end_ts = int(time.time()) + 20

        bet_embed = discord.Embed(
            title="🏁 TRACEN GRAND PRIX — MỞ CỬA ĐẶT CƯỢC!",
            description=(
                f"Chọn **1 tay đua** bên dưới để đặt cược **{tien_cuoc:,} 💎 Carats** (đoán đúng Quán quân nhận **x3 = {tien_cuoc * 3:,} 💎**).\n"
                f"⏱️ Đóng cược và xuất phát: <t:{end_ts}:R>\n\n"
                + "\n".join(f"{icons[i]} **{runners[i]}**" for i in range(5))
            ),
            color=0x2ECC71,
        )
        await interaction.response.send_message(embed=bet_embed, view=view)
        msg = await interaction.original_response()

        await asyncio.sleep(20)
        for child in view.children:
            child.disabled = True
        view.stop()

        track_len = 20
        positions = [0] * 5
        events_log = ["📣 **XUẤT PHÁT!** 5 tay đua đồng loạt lao ra khỏi cổng!"]

        def build_track_text() -> str:
            lines = []
            for i in range(5):
                p = min(track_len, positions[i])
                rem = track_len - p
                bar = "▬" * p + "🏇" + "·" * rem + "🏁"
                lines.append(f"{icons[i]} `{bar}` **{runners[i]}**")
            return "\n".join(lines)

        race_embed = discord.Embed(
            title="🏇 GIẢI ĐUA ĐANG DIỄN RA!",
            description=f"{build_track_text()}\n\n{events_log[-1]}",
            color=0xF39C12,
        )
        race_embed.set_footer(text=f"Tổng người tham gia cược: {len(view.bets)} • Mức cược: {tien_cuoc:,} Carats")
        await msg.edit(embed=race_embed, view=view)

        while max(positions) < track_len:
            await asyncio.sleep(1.5)
            highlight = ""
            for i in range(5):
                roll = random.random()
                if roll < 0.14:
                    step = 4
                    highlight = f"🔥 **{runners[i]}** kích hoạt *Last Spurt* bứt tốc cực mạnh!"
                elif roll < 0.24:
                    step = 0
                    highlight = f"💦 **{runners[i]}** hơi hụt nhịp ở khúc cua!"
                else:
                    step = random.randint(1, 3)
                positions[i] += step

            if highlight:
                events_log.append(highlight)

            race_embed.description = f"{build_track_text()}\n\n{events_log[-1]}"
            try:
                await msg.edit(embed=race_embed)
            except Exception:
                break

        ranking = sorted(range(5), key=lambda i: positions[i], reverse=True)
        winner_idx = ranking[0]
        winner_name = runners[winner_idx]

        winners_mentions = []
        payout = tien_cuoc * 3
        if view.bets:
            users = load_users()
            for uid, picked in view.bets.items():
                if picked == winner_idx:
                    prof = get_user_profile(users, uid)
                    prof["carats"] += payout
                    winners_mentions.append(f"<@{uid}>")
            save_users(users)

        podium = (
            f"🥇 **Quán quân:** {icons[ranking[0]]} **{runners[ranking[0]]}**\n"
            f"🥈 **Á quân:** {icons[ranking[1]]} {runners[ranking[1]]}\n"
            f"🥉 **Hạng 3:** {icons[ranking[2]]} {runners[ranking[2]]}"
        )
        if winners_mentions:
            reward_txt = f"💎 **Người thắng cược (+{payout:,} Carats):** " + ", ".join(winners_mentions)
        elif view.bets:
            reward_txt = f"😅 Không ai đặt cược vào **{winner_name}** ở chặng này!"
        else:
            reward_txt = "Chặng đua biểu diễn (không có ai đặt cược)."

        finish_embed = discord.Embed(
            title=f"🏆 KẾT QUẢ: {winner_name.upper()} VỀ ĐÍCH ĐẦU TIÊN!",
            description=f"{build_track_text()}\n\n{podium}\n\n{reward_txt}",
            color=0xF1C40F,
        )
        finish_embed.set_footer(text=f"Tổng người cược: {len(view.bets)} • Mức cược: {tien_cuoc:,} Carats")
        await msg.edit(embed=finish_embed, view=view)
    finally:
        ACTIVE_RACES.discard(ch_id)

@bot.tree.command(name="uma-guess", description="Mini-game đoán tên nhân vật Umamusume qua ảnh làm mờ (+200 Carats)")
async def uma_guess(interaction: discord.Interaction):
    await interaction.response.defer()
    if not POOL_SYNC_INFO["synced"]:
        await sync_uma_pool_from_api(force=False)

    candidates = random.sample(ALL_GACHA_POOL, min(6, len(ALL_GACHA_POOL)))
    target_name = None
    target_bytes = None

    async with aiohttp.ClientSession() as session:
        await ensure_umapyoi_char_cache(session)
        for name in candidates:
            raw = await _fetch_uma_thumb_bytes(session, name)
            if raw:
                target_name = name
                target_bytes = raw
                break

    if not target_name or not target_bytes:
        await interaction.followup.send("❌ Không tải được ảnh nhân vật từ Umapyoi API lúc này. Thử lại sau nhé!")
        return

    distractors = random.sample([n for n in ALL_GACHA_POOL if n != target_name], 3)
    options = distractors + [target_name]
    random.shuffle(options)

    blur_buf, clear_buf = await asyncio.to_thread(render_guess_images_sync, target_bytes, target_name)
    clear_bytes = clear_buf.getvalue()

    file = discord.File(blur_buf, filename="uma_blur.png")
    embed = discord.Embed(
        title="🕵️ ĐOÁN NHÂN VẬT UMAMUSUME!",
        description=(
            "Nhìn hình làm mờ bên dưới và bấm chọn đúng tên nhân vật!\n"
            "⚡ Ai chọn đúng **nhanh nhất** nhận **+200 💎 Carats** (mỗi người chỉ có 1 lượt đoán, hết giờ sau **45 giây**)."
        ),
        color=0x5865F2,
    )
    embed.set_image(url="attachment://uma_blur.png")

    view = GuessUmaView(options=options, correct_name=target_name, clear_bytes=clear_bytes)
    view.message = await interaction.followup.send(embed=embed, file=file, view=view)

@bot.tree.command(name="uma-quiz", description="Mini-game đố vui trắc nghiệm Umamusume (cộng Carats)")
async def uma_quiz(interaction: discord.Interaction):
    await interaction.response.defer()
    data, err = await asyncio.to_thread(gemini_quiz_sync)
    if not data:
        await interaction.followup.send(
            f"❌ Không tạo được câu hỏi từ Gemini (model `{GEMINI_MODEL}`):\n```{(err or 'Unknown error')[:900]}```"
        )
        return
    labels = ["A", "B", "C", "D"]
    opts_text = "\n".join(f"**{labels[i]}.** {opt}" for i, opt in enumerate(data["options"]))
    embed = discord.Embed(
        title="❓ Đố vui Umamusume",
        description=f"**{data['question']}**\n\n{opts_text}",
        color=0x5865F2,
    )
    embed.set_footer(text="Bạn có 2 phút để chọn đáp án đúng (+1 điểm Quiz & +100 Carats)")
    view = QuizView(
        options=data["options"],
        correct_index=data["correct_index"],
        explanation=data.get("explanation", ""),
        owner_id=interaction.user.id,
    )
    view.message = await interaction.followup.send(embed=embed, view=view)

@bot.tree.command(name="uma-rank", description="Xem bảng xếp hạng Quiz & Gacha 3★ của server")
async def uma_rank(interaction: discord.Interaction):
    users = load_users()
    if not users:
        await interaction.response.send_message("Chưa có dữ liệu bảng xếp hạng. Thử `/uma-quiz` hoặc `/uma-gacha` trước nhé!", ephemeral=True)
        return

    quiz_top = sorted(users.items(), key=lambda x: x[1].get("quiz_score", 0), reverse=True)[:5]
    ssr_top = sorted(users.items(), key=lambda x: x[1].get("ssr_count", 0), reverse=True)[:5]

    quiz_lines = [f"`#{i + 1}` <@{uid}> — **{p.get('quiz_score', 0)}** điểm" for i, (uid, p) in enumerate(quiz_top) if p.get("quiz_score", 0) > 0]
    ssr_lines = [f"`#{i + 1}` <@{uid}> — **{p.get('ssr_count', 0)}** 3★ ({p.get('pulls', 0)} lượt)" for i, (uid, p) in enumerate(ssr_top) if p.get("pulls", 0) > 0]

    embed = discord.Embed(title="🏆 Bảng xếp hạng UmaGP", color=0xF1C40F)
    embed.add_field(name="🧠 Top Đố vui", value="\n".join(quiz_lines) or "Chưa có ai ghi điểm.", inline=False)
    embed.add_field(name="🌈 Top Sưu tầm 3★", value="\n".join(ssr_lines) or "Chưa có ai quay gacha.", inline=False)
    await interaction.response.send_message(embed=embed)

@bot.tree.command(name="my-bookmarks", description="Xem danh sách các bản tin bạn đã bấm Lưu tin")
async def my_bookmarks(interaction: discord.Interaction):
    users = load_users()
    profile = get_user_profile(users, interaction.user.id)
    bms = profile.get("bookmarks", [])
    if not bms:
        await interaction.response.send_message("Bạn chưa lưu tin nào. Bấm nút **⭐ Lưu tin** dưới các bản tin để lưu lại nhé!", ephemeral=True)
        return
    lines = [f"• [{b['title']}]({b['url']}) *({b.get('saved_at', '')})*" if b.get("url") else f"• {b['title']}" for b in reversed(bms[-10:])]
    embed = discord.Embed(
        title="⭐ Tin đã lưu của bạn (10 gần nhất)",
        description="\n".join(lines)[:4000],
        color=0xF1C40F,
    )
    await interaction.response.send_message(embed=embed, ephemeral=True)

# ================= NHÓM LỆNH ADMIN NÂNG CAO (ẨN HOÀN TOÀN VỚI MEMBER) =================
@bot.tree.command(name="admin-sync-pool", description="Ép đồng bộ lại toàn bộ danh sách Umamusume mới nhất từ Umapyoi API (Admin)")
@app_commands.default_permissions(administrator=True)
@app_commands.checks.has_permissions(administrator=True)
async def admin_sync_pool(interaction: discord.Interaction):
    await interaction.response.defer(ephemeral=True)
    UMAPYOI_IMG_URL_CACHE.clear()
    info = await sync_uma_pool_from_api(force=True)
    status_txt = "✅ Thành công" if info["synced"] and not info.get("error") else f"⚠️ Dùng dự phòng ({info.get('error')})"
    summary = (
        f"**Trạng thái:** {status_txt}\n"
        f"• Tổng bể hiện tại: **{len(ALL_GACHA_POOL)} Uma** "
        f"(🌈 3★: **{len(POOL_3STAR)}** | ⭐ 2★: **{len(POOL_2STAR)}** | 🔹 1★: **{len(POOL_1STAR)}**)\n"
        f"• API trả về: **{info['raw_api_count']}** | Đã lọc NPC: **{info['npc_filtered']}** | Thiếu ảnh: **{info['no_img_filtered']}**"
    )
    await interaction.followup.send(summary, ephemeral=True)
    await send_admin_log(interaction, "🔄 Đồng bộ Pool Uma từ API", summary)

@bot.tree.command(name="admin-clear", description="Xóa nhanh tin nhắn trong kênh hiện tại (Admin)")
@app_commands.default_permissions(administrator=True)
@app_commands.checks.has_permissions(administrator=True)
@app_commands.describe(so_luong="Số lượng tin cần xóa (1 - 100)", thanh_vien="Chỉ xóa tin của người này (tuỳ chọn)")
async def admin_clear(interaction: discord.Interaction, so_luong: int, thanh_vien: discord.Member | None = None):
    if so_luong < 1 or so_luong > 100:
        await interaction.response.send_message("Số lượng phải từ **1** đến **100**.", ephemeral=True)
        return
    if not isinstance(interaction.channel, discord.TextChannel):
        await interaction.response.send_message("Lệnh này chỉ dùng được trong kênh văn bản.", ephemeral=True)
        return

    await interaction.response.defer(ephemeral=True)
    try:
        check_fn = (lambda m: m.author.id == thanh_vien.id) if thanh_vien else None
        deleted = await interaction.channel.purge(limit=so_luong, check=check_fn)
        target_txt = f" của {thanh_vien.mention}" if thanh_vien else ""
        await interaction.followup.send(f"🧹 Đã xóa **{len(deleted)}** tin nhắn{target_txt}.", ephemeral=True)
        await send_admin_log(
            interaction,
            "🧹 Xóa tin nhắn",
            f"Đã xóa **{len(deleted)}** tin nhắn{target_txt} tại {interaction.channel.mention}.",
        )
    except discord.Forbidden:
        await interaction.followup.send("🚫 Bot thiếu quyền `Manage Messages` để xóa tin nhắn.", ephemeral=True)

@bot.tree.command(name="admin-lock", description="Khóa chat tạm thời tại kênh hiện tại (Admin)")
@app_commands.default_permissions(administrator=True)
@app_commands.checks.has_permissions(administrator=True)
@app_commands.describe(ly_do="Lý do khóa kênh (tuỳ chọn)")
async def admin_lock(interaction: discord.Interaction, ly_do: str = ""):
    if not interaction.guild or not isinstance(interaction.channel, discord.TextChannel):
        await interaction.response.send_message("Lệnh này chỉ dùng trong kênh văn bản của server.", ephemeral=True)
        return
    try:
        overwrite = interaction.channel.overwrites_for(interaction.guild.default_role)
        overwrite.send_messages = False
        await interaction.channel.set_permissions(interaction.guild.default_role, overwrite=overwrite, reason=ly_do or "Admin lock")
        note = f"\nLý do: *{ly_do}*" if ly_do else ""
        await interaction.response.send_message(f"🔒 Kênh này đã bị **khóa chat** bởi {interaction.user.mention}.{note}")
        await send_admin_log(interaction, "🔒 Khóa kênh", f"Kênh: {interaction.channel.mention}{note}")
    except discord.Forbidden:
        await interaction.response.send_message("🚫 Bot thiếu quyền `Manage Channels` để khóa kênh.", ephemeral=True)

@bot.tree.command(name="admin-unlock", description="Mở lại quyền chat cho kênh hiện tại (Admin)")
@app_commands.default_permissions(administrator=True)
@app_commands.checks.has_permissions(administrator=True)
async def admin_unlock(interaction: discord.Interaction):
    if not interaction.guild or not isinstance(interaction.channel, discord.TextChannel):
        await interaction.response.send_message("Lệnh này chỉ dùng trong kênh văn bản của server.", ephemeral=True)
        return
    try:
        overwrite = interaction.channel.overwrites_for(interaction.guild.default_role)
        overwrite.send_messages = None
        await interaction.channel.set_permissions(interaction.guild.default_role, overwrite=overwrite, reason="Admin unlock")
        await interaction.response.send_message(f"🔓 Kênh này đã được **mở khóa chat** bởi {interaction.user.mention}.")
        await send_admin_log(interaction, "🔓 Mở khóa kênh", f"Kênh: {interaction.channel.mention}")
    except discord.Forbidden:
        await interaction.response.send_message("🚫 Bot thiếu quyền `Manage Channels` để mở khóa kênh.", ephemeral=True)

@bot.tree.command(name="admin-slowmode", description="Cài chế độ chat chậm cho kênh hiện tại (0 = tắt) (Admin)")
@app_commands.default_permissions(administrator=True)
@app_commands.checks.has_permissions(administrator=True)
@app_commands.describe(giay="Số giây giãn cách giữa mỗi tin nhắn (0 - 21600)")
async def admin_slowmode(interaction: discord.Interaction, giay: int):
    if giay < 0 or giay > 21600:
        await interaction.response.send_message("Giá trị hợp lệ từ **0** đến **21600** giây (6 giờ).", ephemeral=True)
        return
    if not isinstance(interaction.channel, discord.TextChannel):
        await interaction.response.send_message("Lệnh này chỉ dùng trong kênh văn bản.", ephemeral=True)
        return
    try:
        await interaction.channel.edit(slowmode_delay=giay)
        msg = f"🐢 Đã bật chế độ chat chậm **{giay} giây**." if giay > 0 else "⚡ Đã **tắt** chế độ chat chậm."
        await interaction.response.send_message(msg)
        await send_admin_log(interaction, "🐢 Đổi Slowmode", f"Kênh: {interaction.channel.mention} → **{giay}s**")
    except discord.Forbidden:
        await interaction.response.send_message("🚫 Bot thiếu quyền `Manage Channels`.", ephemeral=True)

@bot.tree.command(name="admin-timeout", description="Cấm chat tạm thời một thành viên (Admin)")
@app_commands.default_permissions(administrator=True)
@app_commands.checks.has_permissions(administrator=True)
@app_commands.describe(thanh_vien="Thành viên cần xử lý", phut="Số phút timeout (1 - 40320)", ly_do="Lý do xử lý")
async def admin_timeout(interaction: discord.Interaction, thanh_vien: discord.Member, phut: int, ly_do: str = "Vi phạm nội quy server"):
    if phut < 1 or phut > 40320:
        await interaction.response.send_message("Thời gian timeout hợp lệ từ **1** đến **40,320** phút (28 ngày).", ephemeral=True)
        return
    if thanh_vien.id == interaction.user.id:
        await interaction.response.send_message("Bạn không thể tự timeout chính mình.", ephemeral=True)
        return
    try:
        await thanh_vien.timeout(timedelta(minutes=phut), reason=ly_do)
        await interaction.response.send_message(
            f"🔇 Đã cấm chat {thanh_vien.mention} trong **{phut} phút**.\nLý do: *{ly_do}*"
        )
        await send_admin_log(
            interaction,
            "🔇 Timeout thành viên",
            f"Đối tượng: {thanh_vien.mention} (`{thanh_vien.id}`)\nThời hạn: **{phut} phút**\nLý do: *{ly_do}*",
        )
    except discord.Forbidden:
        await interaction.response.send_message(
            "🚫 Bot thiếu quyền `Moderate Members` hoặc vai trò của bot thấp hơn thành viên này.",
            ephemeral=True,
        )

@bot.tree.command(name="admin-announce", description="Mở form soạn thông báo Embed chuyên nghiệp (Admin)")
@app_commands.default_permissions(administrator=True)
@app_commands.checks.has_permissions(administrator=True)
@app_commands.describe(kenh="Kênh đăng thông báo (bỏ trống = kênh hiện tại)", ping_role="Role muốn ping kèm (tuỳ chọn)")
async def admin_announce(
    interaction: discord.Interaction,
    kenh: discord.TextChannel | None = None,
    ping_role: discord.Role | None = None,
):
    target_ch = kenh or interaction.channel
    if not isinstance(target_ch, discord.TextChannel):
        await interaction.response.send_message("Vui lòng chọn một kênh văn bản hợp lệ.", ephemeral=True)
        return
    await interaction.response.send_modal(AnnounceModal(target_ch, ping_role))

@bot.tree.command(name="admin-giveaway", description="Tạo sự kiện Giveaway bấm nút tham gia và tự bốc thăm (Admin)")
@app_commands.default_permissions(administrator=True)
@app_commands.checks.has_permissions(administrator=True)
@app_commands.describe(phan_thuong="Tên phần thưởng", so_phut="Thời gian diễn ra (1 - 1440 phút)", so_nguoi_thang="Số người trúng giải (1 - 10)")
async def admin_giveaway(interaction: discord.Interaction, phan_thuong: str, so_phut: int, so_nguoi_thang: int = 1):
    if so_phut < 1 or so_phut > 1440:
        await interaction.response.send_message("Thời gian Giveaway hợp lệ từ **1** đến **1,440** phút (24 giờ).", ephemeral=True)
        return
    if so_nguoi_thang < 1 or so_nguoi_thang > 10:
        await interaction.response.send_message("Số người thắng hợp lệ từ **1** đến **10**.", ephemeral=True)
        return

    end_ts = int(time.time()) + so_phut * 60
    view = GiveawayView()
    embed = discord.Embed(
        title=f"🎁 GIVEAWAY: {phan_thuong[:200]}",
        description=(
            f"Bấm nút **🎉 Tham gia** bên dưới để đăng ký nhận thưởng!\n\n"
            f"• **Số giải:** {so_nguoi_thang}\n"
            f"• **Kết thúc:** <t:{end_ts}:f> (<t:{end_ts}:R>)\n"
            f"• **Tổ chức bởi:** {interaction.user.mention}"
        ),
        color=0xFF66B2,
        timestamp=datetime.now(timezone.utc),
    )
    embed.set_footer(text="UmaGP Giveaway • Chúc các Huấn luyện viên may mắn!")
    await interaction.response.send_message(embed=embed, view=view)
    msg = await interaction.original_response()

    await send_admin_log(
        interaction,
        "🎁 Tạo Giveaway",
        f"Phần thưởng: **{phan_thuong}**\nThời lượng: **{so_phut} phút** | Số giải: **{so_nguoi_thang}**",
    )

    async def finish_giveaway():
        await asyncio.sleep(so_phut * 60)
        for child in view.children:
            child.disabled = True
        view.stop()

        pool = list(view.participants)
        if pool:
            picked = random.sample(pool, min(so_nguoi_thang, len(pool)))
            win_str = ", ".join(f"<@{u}>" for u in picked)
            result_txt = f"🏆 **Chúc mừng người thắng giải:** {win_str}\n🎁 Phần thưởng: **{phan_thuong}**"
        else:
            win_str = "Không có ai tham gia."
            result_txt = f"😢 Giveaway **{phan_thuong}** đã kết thúc nhưng không có người tham gia."

        done_embed = discord.Embed(
            title=f"🎊 GIVEAWAY ĐÃ KẾT THÚC: {phan_thuong[:180]}",
            description=(
                f"• **Tổng người tham gia:** {len(pool)}\n"
                f"• **Người thắng giải:** {win_str}\n"
                f"• **Tổ chức bởi:** {interaction.user.mention}"
            ),
            color=0x95A5A6,
            timestamp=datetime.now(timezone.utc),
        )
        try:
            await msg.edit(embed=done_embed, view=view)
            await msg.reply(result_txt)
        except Exception as e:
            log.warning(f"Giveaway finish error: {e}")

    asyncio.create_task(finish_giveaway())

@bot.tree.command(name="admin-carats", description="Cộng, trừ hoặc đặt lại số dư Carats của thành viên (Admin)")
@app_commands.default_permissions(administrator=True)
@app_commands.checks.has_permissions(administrator=True)
@app_commands.choices(hanh_dong=[
    app_commands.Choice(name="Cộng thêm (Add)", value="add"),
    app_commands.Choice(name="Trừ bớt (Remove)", value="remove"),
    app_commands.Choice(name="Đặt chính xác (Set)", value="set"),
])
@app_commands.describe(hanh_dong="Chọn thao tác", thanh_vien="Thành viên mục tiêu", so_luong="Số lượng Carats")
async def admin_carats(interaction: discord.Interaction, hanh_dong: str, thanh_vien: discord.Member, so_luong: int):
    if so_luong < 0:
        await interaction.response.send_message("Số lượng Carats không được âm.", ephemeral=True)
        return

    users = load_users()
    profile = get_user_profile(users, thanh_vien.id)
    old_val = profile["carats"]
    if hanh_dong == "add":
        profile["carats"] += so_luong
        verb = f"cộng **+{so_luong:,}**"
    elif hanh_dong == "remove":
        profile["carats"] = max(0, profile["carats"] - so_luong)
        verb = f"trừ **-{so_luong:,}**"
    else:
        profile["carats"] = so_luong
        verb = f"đặt lại thành **{so_luong:,}**"
    save_users(users)

    await interaction.response.send_message(
        f"💎 Đã {verb} Carats cho {thanh_vien.mention} (`{old_val:,}` → **{profile['carats']:,}** 💎).",
        ephemeral=True,
    )
    await send_admin_log(
        interaction,
        "💎 Chỉnh sửa Carats",
        f"Thành viên: {thanh_vien.mention}\nThao tác: {verb}\nSố dư: `{old_val:,}` → **{profile['carats']:,}** 💎",
    )

@bot.tree.command(name="admin-gift-all", description="Phát quà Carats đồng loạt cho toàn bộ người chơi đã tham gia (Admin)")
@app_commands.default_permissions(administrator=True)
@app_commands.checks.has_permissions(administrator=True)
@app_commands.describe(so_luong="Số Carats tặng mỗi người", ly_do="Lời nhắn đi kèm (tuỳ chọn)")
async def admin_gift_all(interaction: discord.Interaction, so_luong: int, ly_do: str = "Quà tặng từ Ban Quản Trị UmaGP!"):
    if so_luong <= 0:
        await interaction.response.send_message("Số lượng quà phải lớn hơn 0.", ephemeral=True)
        return

    users = load_users()
    if not users:
        await interaction.response.send_message("Chưa có dữ liệu thành viên nào trong hệ thống.", ephemeral=True)
        return

    for uid in users:
        users[uid]["carats"] = users[uid].get("carats", 0) + so_luong
    save_users(users)

    embed = discord.Embed(
        title="🎁 PHÁT QUÀ CARATS TOÀN SERVER!",
        description=(
            f"Ban Quản Trị đã gửi tặng **+{so_luong:,} 💎 Carats** tới toàn bộ **{len(users)}** Huấn luyện viên!\n"
            f"💌 *{ly_do}*"
        ),
        color=0xF1C40F,
        timestamp=datetime.now(timezone.utc),
    )
    await interaction.response.send_message(embed=embed)
    await send_admin_log(
        interaction,
        "🎁 Phát quà toàn server",
        f"Mức tặng: **+{so_luong:,} 💎** cho **{len(users)}** người.\nLý do: *{ly_do}*",
    )

@bot.tree.command(name="admin-log", description="Cài kênh Audit Log ghi lại mọi thao tác của Admin (bỏ trống = tắt)")
@app_commands.default_permissions(administrator=True)
@app_commands.checks.has_permissions(administrator=True)
@app_commands.describe(kenh="Chọn kênh lưu nhật ký Admin (bỏ trống để tắt)")
async def admin_log(interaction: discord.Interaction, kenh: discord.TextChannel | None = None):
    db = load_db()
    db["settings"]["admin_log_channel_id"] = kenh.id if kenh else 0
    save_db(db)
    msg = f"🛡️ Đã bật **Audit Log** tại {kenh.mention}." if kenh else "🛡️ Đã **tắt** kênh Audit Log."
    await interaction.response.send_message(msg, ephemeral=True)

@bot.tree.command(name="admin-backup", description="Nén và sao lưu toàn bộ dữ liệu JSON của bot gửi về DM (Admin)")
@app_commands.default_permissions(administrator=True)
@app_commands.checks.has_permissions(administrator=True)
async def admin_backup(interaction: discord.Interaction):
    await interaction.response.defer(ephemeral=True)
    buf = io.BytesIO()
    packed = []
    with zipfile.ZipFile(buf, "w", compression=zipfile.ZIP_DEFLATED) as zf:
        for fname in (DB_FILE, USER_DB_FILE):
            if os.path.exists(fname):
                zf.write(fname, arcname=fname)
                packed.append(fname)

    if not packed:
        await interaction.followup.send("Chưa có file dữ liệu nào để sao lưu.", ephemeral=True)
        return

    buf.seek(0)
    stamp = datetime.now(VN_TZ).strftime("%Y%m%d_%H%M")
    zip_name = f"umagp_backup_{stamp}.zip"

    try:
        await interaction.user.send(
            content=f"💾 **Bản sao lưu dữ liệu UmaGP Bot** (`{stamp}` — gồm: {', '.join(packed)})",
            file=discord.File(buf, filename=zip_name),
        )
        await interaction.followup.send(f"✅ Đã gửi file sao lưu `{zip_name}` qua tin nhắn riêng (DM) của bạn!", ephemeral=True)
    except Exception:
        buf.seek(0)
        await interaction.followup.send(
            content="⚠️ Không gửi được DM (có thể bạn đang khóa tin nhắn riêng), nhận file sao lưu trực tiếp tại đây:",
            file=discord.File(buf, filename=zip_name),
            ephemeral=True,
        )
    await send_admin_log(interaction, "💾 Sao lưu dữ liệu", f"File: `{zip_name}` ({', '.join(packed)})")

# ================= NHÓM LỆNH TIN TỨC & QUẢN TRỊ TIN =================
@bot.tree.command(name="news-digest", description="Nhờ Gemini tóm tắt tin & video Umamusume nổi bật gần đây")
async def news_digest(interaction: discord.Interaction):
    await interaction.response.defer()
    try:
        articles = await asyncio.wait_for(fetch_articles(ignore_age=True), timeout=25)
    except asyncio.TimeoutError:
        await interaction.followup.send("⚠️ Quét tin quá thời gian (25s). Vui lòng thử lại sau nhé!")
        return
    if not articles:
        await interaction.followup.send("Hiện chưa lấy được tin tức nào để tổng hợp.")
        return
    summary = await asyncio.to_thread(gemini_digest_sync, articles)
    embed = discord.Embed(
        title="🗞️ Bản Tin Tổng Hợp Umamusume (AI Digest)",
        description=summary,
        color=0xD71920,
        timestamp=datetime.now(timezone.utc),
    )
    embed.set_footer(text=f"Uma Grand Prix Newsroom • Powered by {GEMINI_MODEL}")
    await interaction.followup.send(embed=embed)

@bot.tree.command(name="news-search", description="Tìm kiếm bản tin Umamusume theo từ khóa")
@app_commands.describe(tu_khoa="Ví dụ: Daiichi, Grandmasters, Schedule, Maintenance")
async def news_search(interaction: discord.Interaction, tu_khoa: str):
    await interaction.response.defer()
    q = tu_khoa.lower().strip()
    db = load_db()
    hits = []

    for item in reversed(db.get("archive", [])):
        blob = f"{item.get('title', '')} {item.get('en_title', '')} {item.get('snippet', '')}".lower()
        if q in blob:
            hits.append(f"• [{item['title']}]({item['url']}) — *{item['source']} ({item['date']})*")
            if len(hits) >= 6:
                break

    if len(hits) < 6:
        try:
            articles = await asyncio.wait_for(fetch_articles(ignore_age=True), timeout=20)
            for art in articles:
                if q in f"{art['title']} {art.get('body', '')}".lower():
                    line = f"• [{art['title'][:120]}]({art['url']}) — *{art['source']}*"
                    if art["url"] not in "\n".join(hits):
                        hits.append(line)
                if len(hits) >= 6:
                    break
        except asyncio.TimeoutError:
            pass

    if not hits:
        await interaction.followup.send(f"Không tìm thấy tin nào khớp với từ khóa **`{tu_khoa}`**.")
        return

    embed = discord.Embed(
        title=f"🔎 Kết quả tìm kiếm: {tu_khoa}",
        description="\n".join(hits)[:4000],
        color=0xD71920,
    )
    await interaction.followup.send(embed=embed)

@bot.tree.command(name="news-test", description="Xem trước giao diện bản tin kèm nút tương tác (Admin)")
@app_commands.default_permissions(administrator=True)
@app_commands.checks.has_permissions(administrator=True)
async def news_test(interaction: discord.Interaction):
    await interaction.response.defer()
    try:
        articles = await asyncio.wait_for(fetch_articles(ignore_age=True), timeout=25)
        sample = next((a for a in articles if a.get("image")), None) or (articles[0] if articles else None)
        if not sample:
            await interaction.followup.send("Hiện chưa lấy được bài viết/video nào từ các nguồn đang bật.")
            return

        content, embed, img_file, _ = await build_news_payload(sample)
        view = PersistentNewsView(source_url=sample["url"], like_count=0)
        kwargs = {"embed": embed, "view": view}
        if content:
            kwargs["content"] = content
        if img_file:
            kwargs["file"] = img_file
        await interaction.followup.send(**kwargs)
    except asyncio.TimeoutError:
        await interaction.followup.send("⚠️ Quét tin quá thời gian (25s). Có nguồn đang phản hồi chậm, thử lại sau nhé!")

@bot.tree.command(name="news-check", description="Quét và đăng tin mới ngay lập tức (Admin)")
@app_commands.default_permissions(administrator=True)
@app_commands.checks.has_permissions(administrator=True)
async def news_check(interaction: discord.Interaction):
    await interaction.response.defer(ephemeral=True)
    posted = await run_news_check(force=True)
    await interaction.followup.send(f"Đã kiểm tra xong. Số tin/video mới đăng: **{posted}**.")
    await send_admin_log(interaction, "📡 Quét tin thủ công", f"Số tin mới đăng: **{posted}**.")

@bot.tree.command(name="news-toggle", description="Bật hoặc tắt một nguồn tin trong 7 nguồn (Admin)")
@app_commands.default_permissions(administrator=True)
@app_commands.checks.has_permissions(administrator=True)
@app_commands.choices(nguon=SOURCE_CHOICES, trang_thai=[
    app_commands.Choice(name="Bật (ON)", value="on"),
    app_commands.Choice(name="Tắt (OFF)", value="off"),
])
async def news_toggle(interaction: discord.Interaction, nguon: str, trang_thai: str):
    db = load_db()
    disabled = set(db["settings"].get("disabled_sources", []))
    if trang_thai == "off":
        disabled.add(nguon)
    else:
        disabled.discard(nguon)
    db["settings"]["disabled_sources"] = list(disabled)
    save_db(db)
    label = "BẬT 🟢" if trang_thai == "on" else "TẮT 🔴"
    await interaction.response.send_message(f"Đã **{label}** nguồn `{nguon}`.", ephemeral=True)
    await send_admin_log(interaction, "📡 Bật/tắt nguồn tin", f"Nguồn `{nguon}` → **{label}**")

@bot.tree.command(name="news-channel", description="Đổi kênh tự động đăng tin tức (Admin)")
@app_commands.default_permissions(administrator=True)
@app_commands.checks.has_permissions(administrator=True)
async def news_channel(interaction: discord.Interaction, kenh: discord.TextChannel):
    db = load_db()
    db["settings"]["news_channel_id"] = kenh.id
    save_db(db)
    await interaction.response.send_message(f"Đã chuyển kênh đăng tin tự động sang {kenh.mention}.", ephemeral=True)
    await send_admin_log(interaction, "📺 Đổi kênh tin tức", f"Kênh mới: {kenh.mention}")

@bot.tree.command(name="news-ping", description="Cài role được ping khi có tin mới; bỏ trống để tắt ping (Admin)")
@app_commands.default_permissions(administrator=True)
@app_commands.checks.has_permissions(administrator=True)
async def news_ping(interaction: discord.Interaction, role: discord.Role | None = None):
    db = load_db()
    db["settings"]["ping_role_id"] = str(role.id) if role else ""
    save_db(db)
    msg = f"Đã cài tự động ping {role.mention} khi có tin mới." if role else "Đã **tắt** ping role khi đăng tin."
    await interaction.response.send_message(msg, ephemeral=True)
    await send_admin_log(interaction, "🔔 Cài Ping Role", msg)

@bot.tree.command(name="news-settings", description="Cấu hình Auto-Thread, Auto-Digest và Auto-Birthday (Admin)")
@app_commands.default_permissions(administrator=True)
@app_commands.checks.has_permissions(administrator=True)
@app_commands.choices(
    auto_thread=[app_commands.Choice(name="Bật", value="on"), app_commands.Choice(name="Tắt", value="off")],
    auto_digest=[app_commands.Choice(name="Bật (20:00 VN)", value="on"), app_commands.Choice(name="Tắt", value="off")],
    auto_birthday=[app_commands.Choice(name="Bật (08:00 VN)", value="on"), app_commands.Choice(name="Tắt", value="off")],
)
async def news_settings(
    interaction: discord.Interaction,
    auto_thread: str | None = None,
    auto_digest: str | None = None,
    auto_birthday: str | None = None,
    gio_digest: int | None = None,
):
    db = load_db()
    s = db["settings"]
    if auto_thread is not None:
        s["auto_thread"] = (auto_thread == "on")
    if auto_digest is not None:
        s["auto_digest"] = (auto_digest == "on")
    if auto_birthday is not None:
        s["auto_birthday"] = (auto_birthday == "on")
    if gio_digest is not None and 0 <= gio_digest <= 23:
        s["digest_hour"] = gio_digest
    save_db(db)

    embed = discord.Embed(title="⚙️ Cài đặt UmaGP Newsroom", color=0xD71920)
    embed.add_field(name="Kênh tin tức", value=f"<#{get_target_channel_id(db)}>" if get_target_channel_id(db) else "Chưa đặt")
    embed.add_field(name="Ping role", value=f"<@&{get_ping_role_id(db)}>" if get_ping_role_id(db) else "Tắt")
    embed.add_field(name="Audit Log", value=f"<#{get_admin_log_channel_id(db)}>" if get_admin_log_channel_id(db) else "Tắt")
    embed.add_field(name="Auto-Thread", value="🟢 Bật" if s["auto_thread"] else "🔴 Tắt")
    embed.add_field(name="Auto-Digest", value=f"🟢 Bật ({s['digest_hour']:02d}:00 VN)" if s["auto_digest"] else "🔴 Tắt")
    embed.add_field(name="Auto-Birthday", value="🟢 Bật (08:00 VN)" if s.get("auto_birthday", True) else "🔴 Tắt")
    await interaction.response.send_message(embed=embed, ephemeral=True)

@bot.tree.command(name="news-sources", description="Xem danh sách và trạng thái 7 nguồn tin")
async def news_sources(interaction: discord.Interaction):
    db = load_db()
    disabled = set(db["settings"].get("disabled_sources", []))
    lines = [
        f"{'🔴' if s['id'] in disabled else '🟢'} **{s['name']}** (`{s['id']}`) — <{s.get('display_url') or s['url']}>"
        for s in SOURCES
    ]
    await interaction.response.send_message("**📡 Nguồn tin đang theo dõi:**\n" + "\n".join(lines), ephemeral=True)

@bot.tree.command(name="news-status", description="Xem trạng thái hoạt động của UmaGP News Bot")
async def news_status(interaction: discord.Interaction):
    db = load_db()
    s = db["settings"]
    msg = (
        "**📡 UmaGP News Bot (Python + Gemini AI + Umapyoi API)**\n"
        f"• Trạng thái: Online\n"
        f"• Gemini AI: {'✅ Đang bật (' + GEMINI_MODEL + ')' if ai_client else '❌ Chưa có GEMINI_API_KEY'}\n"
        f"• Bể nhân vật Uma: **{len(ALL_GACHA_POOL)}** ({POOL_SYNC_INFO['source']})\n"
        f"• Nguồn đang bật: {len(SOURCES) - len(s.get('disabled_sources', []))}/{len(SOURCES)}\n"
        f"• Chu kỳ quét: mỗi {POLL_MINUTES} phút\n"
        f"• Auto-Thread: {'Bật' if s.get('auto_thread') else 'Tắt'} | "
        f"Auto-Digest: {'Bật (' + str(s.get('digest_hour', 20)) + ':00)' if s.get('auto_digest') else 'Tắt'} | "
        f"Auto-Birthday: {'Bật (08:00)' if s.get('auto_birthday', True) else 'Tắt'}\n"
        f"• Audit Log: {'<#' + str(get_admin_log_channel_id(db)) + '>' if get_admin_log_channel_id(db) else 'Tắt'}\n"
        f"• Tổng tin đã lưu: {len(db.get('seen', []))}\n"
        f"• Lần quét gần nhất: {last_check_time}"
    )
    await interaction.response.send_message(msg, ephemeral=True)

@bot.tree.command(name="news-help", description="Xem toàn bộ danh sách lệnh của UmaGP Bot")
async def news_help(interaction: discord.Interaction):
    is_admin = isinstance(interaction.user, discord.Member) and interaction.user.guild_permissions.administrator
    embed = discord.Embed(title="🐎 Danh sách lệnh UmaGP Bot", color=0xD71920)
    embed.add_field(
        name="📰 Tin tức",
        value="`/news-digest` • `/news-search` • `/news-sources` • `/news-status` • `/my-bookmarks`",
        inline=False,
    )
    embed.add_field(
        name="🌐 Dữ liệu Umapyoi & AI",
        value="`/ask` • `/uma-profile` • `/uma-banner` • `/uma-event` • `/uma-birthday` • `/uma-pool` • `/uma-build` • `/uma-skill` • `/uma-translate`",
        inline=False,
    )
    embed.add_field(
        name="🎮 Mini-game & Cộng đồng",
        value="`/daily` • `/uma-gacha` • `/uma-collection` • `/uma-race` • `/uma-guess` • `/uma-quiz` • `/uma-rank`",
        inline=False,
    )
    if is_admin:
        embed.add_field(
            name="🛡️ Quản trị Server (Chỉ Admin)",
            value=(
                "`/admin-clear` • `/admin-lock` • `/admin-unlock` • `/admin-slowmode` • `/admin-timeout`\n"
                "`/admin-announce` • `/admin-giveaway` • `/admin-carats` • `/admin-gift-all` • `/admin-sync-pool` • `/admin-log` • `/admin-backup`"
            ),
            inline=False,
        )
        embed.add_field(
            name="⚙️ Cài đặt Newsroom (Chỉ Admin)",
            value="`/news-test` • `/news-check` • `/news-toggle` • `/news-channel` • `/news-ping` • `/news-settings`",
            inline=False,
        )
    embed.set_footer(text="Dưới mỗi bản tin có sẵn nút ❤️ Thích, ⭐ Lưu tin, 🧠 AI Giải thích và 🔗 Mở bài gốc.")
    await interaction.response.send_message(embed=embed, ephemeral=True)

if __name__ == "__main__":
    if not DISCORD_TOKEN:
        raise SystemExit("Thiếu DISCORD_TOKEN trong file .env!")
    bot.run(DISCORD_TOKEN)