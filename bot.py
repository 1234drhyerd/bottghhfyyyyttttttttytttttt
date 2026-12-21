"""Telegram AI-бот: чат, картинки, файлы, голос, роли, напоминания, зеркала и Telegram Business."""
import asyncio
import base64
import contextlib
import csv
import datetime as dt
import hmac
import html
import io
import json
import logging
import os
import re
import signal
import time
import zipfile
import zlib

from aiohttp import web, ClientSession, ClientTimeout, ClientError, FormData
from aiogram import Bot, Dispatcher, Router, F
from aiogram.exceptions import (TelegramBadRequest, TelegramForbiddenError,
                                TelegramRetryAfter, TelegramUnauthorizedError)
from aiogram.filters import Command, CommandObject
from aiogram.fsm.context import FSMContext
from aiogram.fsm.state import State, StatesGroup
from aiogram.fsm.storage.memory import MemoryStorage
from aiogram.types import (Message, CallbackQuery, InlineKeyboardMarkup,
                           InlineKeyboardButton, BufferedInputFile, BotCommand,
                           ChatMemberUpdated, ErrorEvent, BusinessConnection)
from aiogram.utils.chat_action import ChatActionSender

logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")
log = logging.getLogger("bot")


# ───────────────────────── настройки ─────────────────────────

def env(name, default=""):
    return (os.getenv(name) or default).strip()


def env_int(name, default):
    try:
        return int(env(name, str(default)))
    except ValueError:
        log.warning("%s должен быть числом, использую %s", name, default)
        return default


BOT_TOKEN = env("BOT_TOKEN")
API_KEY = env("API_KEY")
API_BASE = env("API_BASE_URL", "https://api.cheapai.io/v1").rstrip("/")
ADMIN_PASSWORD = env("ADMIN_PASSWORD")
ADMIN_IDS = {int(x) for x in re.findall(r"\d+", env("ADMIN_IDS"))}
CHANNEL_ID = env("CHANNEL_ID", "@etehodrop")
CHANNEL_URL = env("CHANNEL_URL", "https://t.me/etehodrop")
REQUIRE_SUB = env("REQUIRE_SUB", "1") != "0"
CHAT_MODEL = env("CHAT_MODEL", "gpt-6.3-astra")
CHAT_MODELS = [x.strip() for x in env("CHAT_MODELS").split(",") if x.strip()] or [CHAT_MODEL]
IMAGE_MODEL = env("IMAGE_MODEL", "gpt-image-2.5")
TRANSCRIBE_MODEL = env("TRANSCRIBE_MODEL", "whisper-1")
DAILY_LIMIT = env_int("DAILY_LIMIT", 100)
MAX_MIRRORS = env_int("MAX_MIRRORS_PER_USER", 3)
MAX_BOT_DEPTH = env_int("MAX_BOT_DEPTH", 3)
REDIS_URL = env("REDIS_URL")
DATA_DIR = env("DATA_DIR", ".")
PORT = env_int("PORT", 8080)
MAX_FILE = 10 * 1024 * 1024

# ─── Telegram Business ───
BUSINESS_SIGNATURE_DEFAULT = "ЭТО АВТООТВЕТЧИК @freechatgptetehobot"
BUSINESS_SIGNATURE_ENABLED = env("BUSINESS_SIGNATURE_ENABLED", "1") != "0"


# ───────────────────────── хранилище ─────────────────────────

class Store:
    """Все данные одним JSON: в Redis (REDIS_URL) или в файле DATA_DIR/data.json."""
    SECTIONS = ("users", "langs", "uprompts", "gprompts", "mirrors", "roles",
                "models", "modes", "usage", "banned", "stats", "business")
    KEY = "aibot:data"

    def __init__(self):
        self.data = {s: {} for s in self.SECTIONS}
        self.reminders = []
        self.dirty = False
        self.redis = None
        self.path = os.path.join(DATA_DIR, "data.json")
        self._lock = asyncio.Lock()

    def __getitem__(self, section):
        return self.data[section]

    async def load(self):
        raw = None
        if REDIS_URL:
            from redis import asyncio as aioredis
            self.redis = aioredis.from_url(REDIS_URL, decode_responses=True)
            raw = await self.redis.get(self.KEY)
        elif os.path.exists(self.path):
            with open(self.path, encoding="utf-8") as f:
                raw = f.read()
        if raw:
            loaded = json.loads(raw)
            self.reminders = loaded.pop("reminders", [])
            self.data.update(loaded)
        else:
            self._migrate()

    def _migrate(self):
        old = {"users": "users.json", "langs": "user_langs.json", "uprompts": "user_prompts.json",
               "gprompts": "group_prompts.json", "mirrors": "mirrors.json"}
        for section, name in old.items():
            try:
                with open(name, encoding="utf-8") as f:
                    value = json.load(f)
            except (OSError, ValueError):
                continue
            if section == "users":
                value = {str(uid): [] for uid in value}
            self.data[section] = value
            self.dirty = True

    async def flush(self):
        async with self._lock:
            if not self.dirty:
                return
            self.dirty = False
            raw = json.dumps({**self.data, "reminders": self.reminders}, ensure_ascii=False)
            try:
                if self.redis:
                    await self.redis.set(self.KEY, raw)
                else:
                    os.makedirs(DATA_DIR, exist_ok=True)
                    with open(self.path + ".tmp", "w", encoding="utf-8") as f:
                        f.write(raw)
                    os.replace(self.path + ".tmp", self.path)
            except Exception:
                self.dirty = True
                log.exception("Не удалось сохранить данные")

    async def autoflush(self):
        while True:
            await asyncio.sleep(3)
            await self.flush()


store = Store()


def put(section, key, value):
    if value is None:
        store[section].pop(str(key), None)
    else:
        store[section][str(key)] = value
    store.dirty = True


# ───────────────────────── состояние в памяти ─────────────────────────

router = Router()
dp = Dispatcher(storage=MemoryStorage())
http: ClientSession = None
MAIN_ID = 0
bots, usernames, pollers = {}, {}, {}
group_bots, chains = {}, {}
histories, last_request, locks, pending = {}, {}, {}, {}
sub_cache, admin_tries, albums = {}, {}, {}
admins = set(ADMIN_IDS)
_tasks = set()


def spawn(coro):
    task = asyncio.create_task(coro)
    _tasks.add(task)

    def done(t):
        _tasks.discard(t)
        if not t.cancelled() and t.exception():
            log.error("Фоновая задача упала", exc_info=t.exception())

    task.add_done_callback(done)
    return task


class AdminStates(StatesGroup):
    waiting_password = State()
    waiting_broadcast = State()
    confirm_broadcast = State()


class UserStates(StatesGroup):
    waiting_custom_lang = State()
    waiting_prompt = State()
    waiting_image = State()
    waiting_business_prompt = State()
    waiting_business_allow = State()
    waiting_business_deny = State()


class MirrorStates(StatesGroup):
    waiting_token = State()


# ───────────────────────── тексты и клавиатуры ─────────────────────────

LANGUAGES = [
    ("🇷🇺 Русский", "ru"), ("🇬🇧 English", "en"), ("🇪🇸 Español", "es"), ("🇫🇷 Français", "fr"),
    ("🇩🇪 Deutsch", "de"), ("🇮🇹 Italiano", "it"), ("🇵🇹 Português", "pt"), ("🇨🇳 中文", "zh"),
    ("🇯🇵 日本語", "ja"), ("🇰🇷 한국어", "ko"), ("🇸🇦 العربية", "ar"), ("🇹🇷 Türkçe", "tr"),
    ("🇵🇱 Polski", "pl"), ("🇳🇱 Nederlands", "nl"), ("🇸🇪 Svenska", "sv"), ("🇺🇦 Українська", "uk"),
    ("🇮🇳 हिन्दी", "hi"), ("🇮🇩 Bahasa", "id"), ("🇬🇷 Ελληνικά", "el"), ("🇨🇿 Čeština", "cs"),
    ("🇮🇱 עברית", "he"), ("🇻🇳 Tiếng Việt", "vi"), ("🇹🇭 ไทย", "th"), ("🇮🇷 فارسی", "fa"),
]
LANG_NAMES = {code: label.split(" ", 1)[1] for label, code in LANGUAGES}

ROLES = {
    "default": ("🤖 Ассистент", ""),
    "coder": ("👨‍💻 Программист", "Ты опытный программист. Давай рабочий код и кратко объясняй решение."),
    "teacher": ("🎓 Учитель", "Объясняй просто, по шагам и с примерами. Проверяй понимание."),
    "translator": ("🌐 Переводчик", "Ты переводчик: переводи всё присланное на язык пользователя, "
                                    "а если оно уже на нём, то на английский."),
    "writer": ("✍️ Копирайтер", "Ты копирайтер: пиши живые и ясные тексты без штампов."),
    "friend": ("🫶 Собеседник", "Ты тёплый и внимательный собеседник. Отвечай по-человечески."),
    "business": ("💼 Бизнес-консультант", "Ты бизнес-консультант: давай конкретные шаги, риски и цифры."),
}

HELP = (
    "<b>Что я умею</b>\n"
    "• отвечать на вопросы и помнить диалог\n"
    "• рисовать: «нарисуй кота» или /img\n"
    "• разбирать фото, PDF, DOCX, XLSX, PPTX, ZIP и код\n"
    "• понимать голосовые и кружки\n"
    "• отдавать ответ файлом: «сделай в pdf», «пришли файлом»\n\n"
    "<b>Команды</b>\n"
    "/new — новый диалог\n"
    "/img <i>описание</i> — картинка\n"
    "/translate <i>язык текст</i> — перевод (можно ответом на сообщение)\n"
    "/summary — краткий пересказ (ответом на сообщение)\n"
    "/remind <i>10м текст</i> — напоминание (с, м, ч, д)\n"
    "/role — роль, /language — язык\n"
    "/prompt, /resetprompt — свой промт\n"
    "/export — скачать диалог, /profile — профиль\n"
    "/newbot, /mybots — зеркала\n\n"
    "<b>В группе</b>\n"
    "/ask <i>вопрос</i>, /mode — отвечать на всё или только по обращению\n\n"
    "<b>Telegram Business</b>\n"
    "/business — настройки автоответчика\n"
    "/business_prompt — промт для бизнеса\n"
    "/business_signature — вкл/выкл подпись\n"
    "/business_allow @username — разрешить\n"
    "/business_deny @username — запретить\n"
    "/business_mode — режим ответов"
)

MIRROR_HELP = (
    "🤖 <b>Создание зеркала</b>\n\n"
    "1. Открой @BotFather и отправь /newbot\n"
    "2. Введи имя бота, например <code>My Mirror</code>\n"
    "3. Введи username, он должен заканчиваться на <code>bot</code>\n"
    "4. Скопируй токен и пришли его сюда\n\n"
    "⚠️ Токен — это ключ от бота. Я удалю сообщение с ним после получения.\n\n"
    "<b>Чтобы боты общались в группе:</b> в @BotFather включи каждому "
    "<i>Bot-to-Bot Communication Mode</i>, выключи <i>Group Privacy</i> и сделай ботов админами."
)

BUSINESS_HELP = (
    "💼 <b>Telegram Business</b>\n\n"
    "1. В @BotFather открой своего бота → <b>Bot Settings → Business Mode → Turn on</b>.\n"
    "2. В Telegram: <b>Настройки → Telegram Business → Чат-боты → Добавить бота</b>.\n"
    "3. Выбери бота и разреши <b>чтение сообщений</b> и <b>ответы от твоего имени</b>.\n"
    "4. После подключения бот начнёт отвечать клиентам автоматически.\n\n"
    "Настройки: /business — меню, /business_prompt — промт, "
    "/business_signature — подпись, /business_allow и /business_deny — фильтры, "
    "/business_mode — режим."
)


def kb(*rows):
    return InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text=t, callback_data=d) for t, d in row] for row in rows])


BACK_KB = kb([("◀️ В меню", "menu:back")])
CANCEL_KB = kb([("✖️ Отмена", "menu:back")])
ANSWER_KB = kb([("🔁 Ещё раз", "regen"), ("🧹 Новый диалог", "clear")])


def main_menu_kb():
    rows = [[("💬 Новый диалог", "clear"), ("🎨 Картинка", "menu:image")],
            [("🎭 Роль", "menu:role"), ("🌍 Язык", "menu:lang")],
            [("🎯 Мой промт", "menu:prompt"), ("👤 Профиль", "menu:profile")],
            [("🆕 Создать зеркало", "menu:new_mirror"), ("📋 Мои зеркала", "menu:my_mirrors")],
            [("💼 Бизнес", "menu:business"), ("❓ Помощь", "menu:help")]]
    if len(CHAT_MODELS) > 1:
        rows[-1].append(("🧠 Модель", "menu:model"))
    return kb(*rows)


def langs_kb():
    rows = [[(label, f"lang:{code}") for label, code in LANGUAGES[i:i + 2]]
            for i in range(0, len(LANGUAGES), 2)]
    rows.append([("🌍 Другой язык / Other", "lang:custom")])
    rows.append([("◀️ В меню", "menu:back")])
    return kb(*rows)


def sub_kb():
    return InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="📢 Подписаться", url=CHANNEL_URL)],
        [InlineKeyboardButton(text="✅ Проверить подписку", callback_data="check_sub")]])


# ───────────────────────── мелкие помощники ─────────────────────────

def is_group(m):
    return m.chat.type in ("group", "supergroup")


def is_bot_sender(m):
    return bool(m.from_user and m.from_user.is_bot and not getattr(m, "sender_chat", None))


def thread_id(m):
    return m.message_thread_id if getattr(m, "is_topic_message", False) else None


def hkey(m):
    return (m.bot.id, m.chat.id, thread_id(m))


async def say(m, text, **kwargs):
    """В группе отвечаем реплаем, в личке — обычным сообщением."""
    return await (m.reply if is_group(m) else m.answer)(text, **kwargs)


async def send_file(m, data, name, **kwargs):
    send = m.reply_document if is_group(m) else m.answer_document
    return await send(BufferedInputFile(data, filename=name), **kwargs)


async def safe_delete(m):
    with contextlib.suppress(Exception):
        await m.delete()


async def edit(c, text, markup=None, parse_mode="HTML"):
    try:
        await c.message.edit_text(text, reply_markup=markup, parse_mode=parse_mode)
    except (TelegramBadRequest, AttributeError) as e:
        if "not modified" not in str(e):
            await c.message.answer(text, reply_markup=markup, parse_mode=parse_mode)


@contextlib.asynccontextmanager
async def busy(m, label="🤔 Думаю...", action="typing"):
    status = None if is_group(m) else await m.answer(label)
    try:
        async with ChatActionSender(bot=m.bot, chat_id=m.chat.id,
                                    message_thread_id=thread_id(m), action=action):
            yield
    finally:
        if status:
            await safe_delete(status)


def has_quota(uid):
    if DAILY_LIMIT <= 0 or uid in admins:
        return True
    day, count = store["usage"].get(str(uid), ["", 0])
    return day != dt.date.today().isoformat() or count < DAILY_LIMIT


def consume(uid):
    if DAILY_LIMIT > 0 and uid not in admins:
        today = dt.date.today().isoformat()
        day, count = store["usage"].get(str(uid), [today, 0])
        if day != today:
            count = 0
        if count >= DAILY_LIMIT:
            return False
        put("usage", uid, [today, count + 1])
    put("stats", "requests", store["stats"].get("requests", 0) + 1)
    return True


async def limit_reached(m, user):
    if not user.is_bot:
        await say(m, f"⏳ Дневной лимит ({DAILY_LIMIT} запросов) исчерпан. Приходи завтра!")


def get_lang(user):
    saved = store["langs"].get(str(user.id))
    return saved or (getattr(user, "language_code", None) or "ru")[:2]


def system_prompt(m, user):
    custom = (store["gprompts"].get(str(m.chat.id)) if is_group(m)
              else store["uprompts"].get(str(user.id)))
    code = get_lang(user)
    lang = LANG_NAMES.get(code, code)
    base = custom.replace("{lang}", lang) if custom else "Ты универсальный ассистент."
    role = ROLES.get(store["roles"].get(str(user.id)), ("", ""))[1]
    today = dt.date.today().isoformat()
    return "\n".join(x for x in (
        base, role, f"Отвечай на языке: {lang}, если пользователь не просит иначе.",
        f"Сегодня {today}.") if x)


def model_of(uid):
    model = store["models"].get(str(uid))
    return model if model in CHAT_MODELS else CHAT_MODELS[0]


async def is_subscribed(uid, fresh=False):
    if not REQUIRE_SUB or not CHANNEL_ID or uid in admins:
        return True
    if not fresh and sub_cache.get(uid, 0) > time.time():
        return True
    try:
        member = await bots[MAIN_ID].get_chat_member(CHANNEL_ID, uid)
    except Exception as e:
        log.warning("Проверка подписки: %s", e)
        return False
    ok = member.status in ("member", "administrator", "creator") or (
        member.status == "restricted" and getattr(member, "is_member", False))
    if ok:
        sub_cache[uid] = time.time() + 300
    return ok


SUB_TEXT = f"❗ Подпишись на канал:\n{CHANNEL_URL}\n\nПотом нажми «Проверить подписку»."


# ───────────────────────── распознавание запросов ─────────────────────────

IMAGE_RE = re.compile(
    r"^\W*(?:(?:пожалуйста|плиз|а|ну|можешь|please|can you)[,\s]+)*"
    r"(?:нарисуй(?:те)?|нарисовать|draw|paint|"
    r"(?:с?генерируй(?:те)?|создай(?:те)?|сделай(?:те)?|generate|create|make)\s+"
    r"(?:мне\s+)?(?:an?\s+)?(?:картин\w*|изображени\w*|фото\w*|арт\b|рисун\w*|"
    r"аватар\w*|логотип\w*|image|picture|photo|logo|avatar))\b", re.I)

EXT_MAP = {"python": "py", "javascript": "js", "typescript": "ts", "markdown": "md",
           "bash": "sh", "ruby": "rb", "htm": "html", "c++": "cpp", "golang": "go",
           "rust": "rs", "kotlin": "kt", "word": "docx", "excel": "xlsx", "yml": "yaml"}
_DOC = r"pdf|docx|xlsx|word|excel"
_ALL = (_DOC + r"|html|htm|txt|py|python|js|javascript|ts|typescript|json|md|markdown|css|xml|"
        r"yaml|yml|sql|sh|bash|csv|php|rb|ruby|java|cpp|go|golang|rs|rust|swift|kt|kotlin|vue|jsx|tsx")
FORMAT_RES = [re.compile(p, re.I) for p in (
    rf"\b(?:в|во|as|in)\s+\.?({_DOC})\b",
    rf"\b(?:в\s+формате|as\s+an?)\s+\.?({_ALL})\b",
    rf"\bфайл(?:ом|е)?\s+\.?({_ALL})\b",
    rf"(?:^|\s)\.?({_ALL})[\s-]+(?:файл\w*|file)\b",
    rf"\b(?:пришли|скинь|отправь|сделай|создай|дай|send|make)\s+(?:мне\s+|me\s+)?({_DOC})\b",
)]
FILE_RE = re.compile(
    r"\b(файлом|в\s+файле|в\s+виде\s+файла|прикрепи\s+файл|as\s+a\s+file|"
    r"(?:пришли|скинь|отправь)\s+(?:мне\s+)?файл)\b", re.I)


def detect_format(text):
    for rx in FORMAT_RES:
        found = rx.search(text or "")
        if found:
            ext = found.group(1).lower()
            return EXT_MAP.get(ext, ext)
    return None


def is_image_request(text):
    return bool(IMAGE_RE.search(text or ""))


def should_respond(m):
    if not is_group(m):
        return True
    me, chat = m.bot.id, m.chat.id
    text = (m.text or m.caption or "").lower()
    from_bot = is_bot_sender(m)
    if from_bot:
        if m.from_user.id == me or m.from_user.id not in bots:
            return False
        if text.startswith(("❌", "⚠️", "⏳", "🎨", "📄", "🎧")):
            return False
    mentioned = {bid for bid, name in usernames.items()
                 if re.search(rf"@{re.escape(name.lower())}\b", text)}
    reply = m.reply_to_message
    replied = reply.from_user.id if reply and reply.from_user else None
    if mentioned:
        chosen = me in mentioned
    elif replied in bots:
        chosen = replied == me
    elif store["modes"].get(str(chat)) == "mention":
        chosen = False
    else:
        candidates = sorted(group_bots.get(chat, set()) | {me})
        if from_bot:
            candidates = [b for b in candidates if b != m.from_user.id]
        seed = f"{chat}:{m.from_user.id if m.from_user else 0}:{int(m.date.timestamp())}:{text}"
        chosen = candidates[zlib.crc32(seed.encode()) % len(candidates)] == me
    chain = chains.setdefault(chat, [None, 0])
    if not from_bot:
        signature = (int(m.date.timestamp()), m.from_user.id if m.from_user else 0, text)
        if chain[0] != signature:
            chain[:] = [signature, 0]
        return chosen
    if not chosen or chain[1] >= MAX_BOT_DEPTH:
        return False
    chain[1] += 1
    return True


def strip_mention(m, text):
    name = usernames.get(m.bot.id)
    return re.sub(rf"@{re.escape(name)}\b", "", text, flags=re.I).strip() if name else text


# ───────────────────────── API нейросети ─────────────────────────

class ApiError(Exception):
    pass


async def api_request(path, *, payload=None, form=None, timeout=180, retries=2, method="POST"):
    headers = {"Authorization": f"Bearer {API_KEY}"}
    for attempt in range(retries + 1):
        try:
            async with http.request(method, f"{API_BASE}{path}", headers=headers, json=payload,
                                    data=form, timeout=ClientTimeout(total=timeout)) as r:
                status, body = r.status, await r.text()
        except asyncio.TimeoutError:
            raise ApiError("Сервер ИИ не ответил вовремя, попробуй ещё раз.")
        except ClientError as e:
            log.warning("API: %s", e)
            if attempt < retries:
                await asyncio.sleep(2 * (attempt + 1))
                continue
            raise ApiError("Нет связи с сервером ИИ.")
        if status in (429, 502, 503) and attempt < retries:
            await asyncio.sleep(3 * (attempt + 1))
            continue
        try:
            result = json.loads(body)
        except ValueError:
            raise ApiError(f"Сервер ИИ вернул ошибку HTTP {status}.")
        error = result.get("error") if isinstance(result, dict) else None
        if status >= 400 or error:
            message = error.get("message") if isinstance(error, dict) else error
            message = re.sub(r"sk-[\w*-]+", "sk-***", str(message or f"HTTP {status}"))
            raise ApiError(message[:400])
        return result


async def call_ai(model, system, messages):
    payload = {"model": model, "messages": [{"role": "system", "content": system}] + messages,
               "temperature": 0.7, "max_tokens": 4096}
    try:
        result = await api_request("/chat/completions", payload=payload)
    except ApiError as e:
        if not any(w in str(e) for w in ("temperature", "max_tokens")):
            raise
        payload.pop("temperature")
        payload.pop("max_tokens")
        result = await api_request("/chat/completions", payload=payload)
    try:
        reply = result["choices"][0]["message"]["content"]
    except (KeyError, IndexError, TypeError):
        raise ApiError("Непонятный ответ от сервера ИИ.")
    if not reply:
        raise ApiError("Модель вернула пустой ответ, переформулируй запрос.")
    return reply


async def call_image(prompt):
    result = await api_request("/images/generations", timeout=600, retries=0,
                               payload={"model": IMAGE_MODEL, "prompt": prompt, "n": 1})
    item = (result.get("data") or [result])[0]
    if item.get("b64_json"):
        return base64.b64decode(item["b64_json"])
    url = item.get("url")
    if not url:
        raise ApiError("Сервер не вернул картинку.")
    if url.startswith("data:"):
        return base64.b64decode(url.split(",", 1)[1])
    try:
        async with http.get(url, timeout=ClientTimeout(total=120)) as r:
            r.raise_for_status()
            return await r.read()
    except (ClientError, asyncio.TimeoutError):
        raise ApiError("Картинка создана, но не скачалась. Попробуй ещё раз.")


async def transcribe(data, filename, mime):
    form = FormData()
    form.add_field("file", data, filename=filename, content_type=mime)
    form.add_field("model", TRANSCRIBE_MODEL)
    result = await api_request("/audio/transcriptions", form=form, timeout=120, retries=0)
    text = (result.get("text") or "").strip()
    if not text:
        raise ApiError("Не расслышал речь.")
    return text


# ───────────────────────── файлы ─────────────────────────

FENCE_RE = re.compile(r"```([\w+#.-]*)[ \t]*\n(.*?)```", re.S)
TEXT_EXTS = (".txt", ".md", ".json", ".csv", ".log", ".py", ".js", ".ts", ".html", ".css",
             ".xml", ".yml", ".yaml", ".ini", ".cfg", ".sh", ".sql", ".jsx", ".tsx", ".vue",
             ".java", ".c", ".cpp", ".h", ".cs", ".go", ".rs", ".php", ".rb", ".kt", ".swift", ".toml")


def parse_pdf(data):
    from pypdf import PdfReader
    return "\n".join((p.extract_text() or "") for p in PdfReader(io.BytesIO(data)).pages)


def parse_docx(data):
    from docx import Document
    doc = Document(io.BytesIO(data))
    lines = [p.text for p in doc.paragraphs]
    for table in doc.tables:
        lines += [" | ".join(c.text for c in row.cells) for row in table.rows]
    return "\n".join(lines)


def parse_xlsx(data):
    from openpyxl import load_workbook
    out, size = [], 0
    for ws in load_workbook(io.BytesIO(data), read_only=True, data_only=True).worksheets:
        out.append(f"=== Лист: {ws.title} ===")
        for row in ws.iter_rows(values_only=True):
            line = " | ".join("" if c is None else str(c) for c in row)
            out.append(line)
            size += len(line)
            if size > 20000:
                return "\n".join(out)
    return "\n".join(out)


def parse_pptx(data):
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        slides = sorted((n for n in z.namelist() if re.match(r"ppt/slides/slide\d+\.xml$", n)),
                        key=lambda n: int(re.findall(r"\d+", n)[-1]))
        out = []
        for i, name in enumerate(slides[:100], 1):
            if z.getinfo(name).file_size > 2_000_000:
                continue
            texts = re.findall(r"<a:t>(.*?)</a:t>", z.read(name).decode("utf-8", "ignore"), re.S)
            out.append(f"=== Слайд {i} ===\n" + html.unescape("\n".join(texts)))
    return "\n".join(out)


def parse_zip(data):
    out = []
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        for info in [i for i in z.infolist() if not i.is_dir()][:50]:
            name = info.filename
            if info.file_size > 1_000_000:
                out.append(f"=== {name} (слишком большой) ===")
                continue
            try:
                content = z.read(info)
            except Exception:
                out.append(f"=== {name} (не читается) ===")
                continue
            if name.lower().endswith(TEXT_EXTS) or b"\x00" not in content[:1000]:
                out.append(f"=== {name} ===\n{content.decode('utf-8', 'ignore')[:5000]}")
            else:
                out.append(f"=== {name} (бинарный) ===")
    return "\n".join(out)


def extract_document(data, name, mime):
    low = name.lower()
    for ext, marker, parser in ((".pdf", "application/pdf", parse_pdf),
                                (".docx", "wordprocessingml", parse_docx),
                                (".xlsx", "spreadsheetml", parse_xlsx),
                                (".pptx", "presentationml", parse_pptx),
                                (".zip", "application/zip", parse_zip)):
        if low.endswith(ext) or marker in mime:
            return parser(data)
    if mime.startswith("text/") or low.endswith(TEXT_EXTS) or b"\x00" not in data[:2000]:
        return data.decode("utf-8", "ignore")
    return None


def clean_xml(text):
    return re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f]", "", text)


def make_pdf(text):
    from reportlab.lib.pagesizes import A4
    from reportlab.lib.utils import simpleSplit
    from reportlab.pdfbase import pdfmetrics
    from reportlab.pdfbase.ttfonts import TTFont
    from reportlab.pdfgen import canvas
    paths = (os.path.join(os.path.dirname(os.path.abspath(__file__)), "DejaVuSans.ttf"),
             "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf")
    font_path = next((p for p in paths if os.path.exists(p)), None)
    if not font_path:
        raise FileNotFoundError("DejaVuSans.ttf")
    pdfmetrics.registerFont(TTFont("DejaVu", font_path))
    buf = io.BytesIO()
    page = canvas.Canvas(buf, pagesize=A4)
    width, height = A4
    page.setFont("DejaVu", 11)
    y = height - 50
    for raw in clean_xml(text).replace("\t", "    ").split("\n"):
        for line in simpleSplit(raw, "DejaVu", 11, width - 80) or [""]:
            if y < 50:
                page.showPage()
                page.setFont("DejaVu", 11)
                y = height - 50
            page.drawString(40, y, line)
            y -= 15
    page.save()
    return buf.getvalue()


def make_docx(text):
    from docx import Document
    doc = Document()
    in_code = False
    for line in clean_xml(text).split("\n"):
        if line.startswith("```"):
            in_code = not in_code
            continue
        heading = None if in_code else re.match(r"(#{1,4})\s+(.*)", line)
        bullet = None if in_code else re.match(r"\s*[-*•]\s+(.*)", line)
        if heading:
            doc.add_heading(heading.group(2).replace("**", ""), level=len(heading.group(1)))
            continue
        paragraph = doc.add_paragraph(style="List Bullet" if bullet else None)
        if bullet:
            line = bullet.group(1)
        if in_code:
            paragraph.add_run(line).font.name = "Courier New"
            continue
        for i, part in enumerate(line.split("**")):
            paragraph.add_run(part).bold = bool(i % 2)
    buf = io.BytesIO()
    doc.save(buf)
    return buf.getvalue()


def make_xlsx(text):
    from openpyxl import Workbook
    from openpyxl.styles import Font
    text = clean_xml(text)
    blocks = FENCE_RE.findall(text)
    if blocks:
        text = max((code for _, code in blocks), key=len)
    lines = [l for l in text.strip().split("\n") if l.strip()]
    table = [l for l in lines if l.strip().startswith("|")]
    if table:
        rows = [[c.strip().replace("**", "") for c in l.strip().strip("|").split("|")]
                for l in table if not re.match(r"^[\s|:-]+$", l)]
    else:
        sep = max(";,\t", key=lambda s: lines[0].count(s)) if lines else ","
        is_csv = len(lines) > 1 and lines[0].count(sep) > 0 and lines[1].count(sep) > 0
        rows = list(csv.reader(lines, delimiter=sep)) if is_csv else [[l] for l in lines]
    wb = Workbook()
    ws = wb.active
    for r, row in enumerate(rows, 1):
        for col, value in enumerate(row, 1):
            value = value.strip()
            number = re.fullmatch(r"-?(0|[1-9]\d{0,14})([.]\d+)?", value)
            cell = ws.cell(row=r, column=col)
            cell.value = float(value) if number and "." in value else int(value) if number else value[:32000]
            if isinstance(cell.value, str):
                cell.data_type = "s"
            if r == 1 and len(rows) > 1:
                cell.font = Font(bold=True)
    for column in ws.columns:
        longest = max(len(str(c.value or "")) for c in column)
        ws.column_dimensions[column[0].column_letter].width = min(60, longest + 2)
    buf = io.BytesIO()
    wb.save(buf)
    return buf.getvalue()


def extract_code(text, ext):
    blocks = FENCE_RE.findall(text)
    if not blocks or ext in ("txt", "md"):
        return text
    same = [code for lang, code in blocks if EXT_MAP.get(lang.lower(), lang.lower()) == ext]
    return max(same or [code for _, code in blocks], key=len)


def build_file(text, ext):
    if ext == "pdf":
        try:
            return make_pdf(text), "response.pdf"
        except Exception as e:
            log.warning("PDF не создан (%s), отдаю DOCX", e)
            ext = "docx"
    if ext == "docx":
        return make_docx(text), "response.docx"
    if ext == "xlsx":
        return make_xlsx(text), "response.xlsx"
    content = extract_code(text, ext)
    if ext == "html" and not re.search(r"<(!doctype|html|body|div)", content, re.I):
        content = ("<!DOCTYPE html>\n<html><head><meta charset='utf-8'></head>"
                   f"<body><pre>{html.escape(content)}</pre></body></html>")
    return content.encode("utf-8"), f"response.{ext}"


# ───────────────────────── отправка ответа ─────────────────────────

def md_to_html(text):
    saved = []

    def stash(value):
        saved.append(value)
        return f"\x00{len(saved) - 1}\x00"

    text = text.replace("\x00", "")
    text = FENCE_RE.sub(lambda x: stash(f"<pre>{html.escape(x[2].rstrip())}</pre>"), text)
    text = re.sub(r"`([^`\n]+)`", lambda x: stash(f"<code>{html.escape(x[1])}</code>"), text)
    text = html.escape(text, quote=False)
    text = re.sub(r"(?m)^#{1,6}\s+(.+)$", r"<b>\1</b>", text)
    text = re.sub(r"\*\*([^\n]+?)\*\*", r"<b>\1</b>", text)
    return re.sub(r"\x00(\d+)\x00", lambda x: saved[int(x[1])], text)


def split_text(text, limit=3500):
    parts = []
    while len(text) > limit:
        cut = text.rfind("\n", limit // 2, limit)
        if cut == -1:
            cut = text.rfind(" ", limit // 2, limit)
        if cut == -1:
            cut = limit
        head, text = text[:cut], text[cut:].lstrip("\n")
        fences = re.findall(r"```([\w+#.-]*)", head)
        if len(fences) % 2:
            head += "\n```"
            text = f"```{fences[-1]}\n{text}"
        parts.append(head)
    parts.append(text)
    return [p for p in parts if p.strip()]


async def send_reply(m, text, ask_text="", buttons=False):
    markup = ANSWER_KB if buttons else None
    ext = detect_format(ask_text)
    if ext or FILE_RE.search(ask_text):
        ext = ext or ("py" if "```python" in text else "txt")
        data, name = await asyncio.to_thread(build_file, text, ext)
        await send_file(m, data, name, caption="📄 Готово", reply_markup=markup)
        return
    if len(text) > 14000:
        await send_file(m, text.encode(), "response.md", caption="📄 Длинный ответ", reply_markup=markup)
        return
    big = []

    def take_big(match):
        if len(match[2]) <= 3000:
            return match[0]
        lang = match[1].lower()
        ext = EXT_MAP.get(lang, lang if re.fullmatch(r"\w{1,8}", lang) else "txt")
        name = f"code_{len(big) + 1}.{ext}"
        big.append((name, match[2]))
        return f"(код в файле {name})"

    parts = split_text(FENCE_RE.sub(take_big, text))
    for i, part in enumerate(parts):
        last = markup if i == len(parts) - 1 and not big else None
        try:
            await say(m, md_to_html(part), parse_mode="HTML", reply_markup=last)
        except TelegramBadRequest:
            await say(m, part[:4096], reply_markup=last)
    for i, (name, code) in enumerate(big):
        await send_file(m, code.encode(), name, reply_markup=markup if i == len(big) - 1 else None)


def trim(history):
    history = history[-20:]
    while len(history) > 2 and sum(len(str(h["content"])) for h in history) > 40000:
        history.pop(0)
    while history and history[0]["role"] != "user":
        history.pop(0)
    return history


def without_images(content):
    if isinstance(content, str):
        return content
    return " ".join(p["text"] if p["type"] == "text" else "[изображение]" for p in content)


async def ask_ai(m, user, content, ask_text="", remember=True, redo=False):
    key = hkey(m)
    if pending.get(key, 0) >= 3:
        await say(m, "⏳ Подожди, я ещё отвечаю на прошлые сообщения.")
        return
    if not consume(user.id):
        await limit_reached(m, user)
        return
    pending[key] = pending.get(key, 0) + 1
    try:
        async with locks.setdefault(key, asyncio.Lock()):
            history = histories.get(key, []) if remember else []
            if redo:
                history = history[:-2]
            system = system_prompt(m, user)
            ext = detect_format(ask_text)
            if ext:
                system += (f"\nОтвет будет сохранён в файл .{ext}: выдай только содержимое файла, "
                           "без вступлений.")
            async with busy(m):
                reply = await call_ai(model_of(user.id), system,
                                      history + [{"role": "user", "content": content}])
            if remember:
                histories[key] = trim(history + [
                    {"role": "user", "content": without_images(content)},
                    {"role": "assistant", "content": reply}])
                last_request[key] = (content, ask_text)
            await send_reply(m, reply, ask_text, buttons=remember and not is_group(m))
    except ApiError as e:
        await say(m, f"❌ Ошибка ИИ: {e}")
    finally:
        pending[key] -= 1


async def make_image(m, user, prompt):
    if not consume(user.id):
        await limit_reached(m, user)
        return
    try:
        async with busy(m, "🎨 Рисую...", "upload_photo"):
            data = await call_image(prompt[:4000])
    except ApiError as e:
        await say(m, f"❌ Генерация: {e}")
        return
    file = BufferedInputFile(data, filename="image.png")
    if len(data) > MAX_FILE:
        await (m.reply_document if is_group(m) else m.answer_document)(file)
    else:
        await (m.reply_photo if is_group(m) else m.answer_photo)(file, caption=f"🎨 {prompt[:200]}")


async def download(m, obj, limit=MAX_FILE):
    if (obj.file_size or 0) > limit:
        await say(m, f"❌ Файл больше {limit // 1024 // 1024} МБ.")
        return None
    return (await m.bot.download(obj)).read()


def image_part(data, mime="image/jpeg"):
    return {"type": "image_url",
            "image_url": {"url": f"data:{mime};base64,{base64.b64encode(data).decode()}"}}


async def with_reply_context(m, text):
    reply = m.reply_to_message
    if not reply:
        return text
    quoted = reply.text or reply.caption
    if quoted:
        text = f"Сообщение, на которое отвечают:\n«{quoted[:3000]}»\n\n{text}"
    if reply.photo:
        data = await download(m, reply.photo[-1])
        if data:
            return [{"type": "text", "text": text}, image_part(data)]
    return text


async def process_text(m, text):
    if is_image_request(text):
        await make_image(m, m.from_user, text)
    else:
        await ask_ai(m, m.from_user, await with_reply_context(m, text), text)


# ───────────────────────── Telegram Business ─────────────────────────

def biz_get(connection_id):
    """Настройки бизнес-подключения по connection_id."""
    return store["business"].get(str(connection_id), {})


def biz_set(connection_id, **kwargs):
    data = biz_get(connection_id)
    data.update(kwargs)
    put("business", connection_id, data)


def biz_signature_enabled(connection_id):
    settings = biz_get(connection_id)
    if "signature_enabled" in settings:
        return bool(settings["signature_enabled"])
    return BUSINESS_SIGNATURE_ENABLED


def biz_signature_text(connection_id):
    settings = biz_get(connection_id)
    return settings.get("signature_text") or BUSINESS_SIGNATURE_DEFAULT


def biz_mode(connection_id):
    return biz_get(connection_id).get("mode", "all")  # all / only / none


def biz_allowed(connection_id):
    return set(biz_get(connection_id).get("allowed", []))


def biz_denied(connection_id):
    return set(biz_get(connection_id).get("denied", []))


def biz_prompt(connection_id):
    return biz_get(connection_id).get("prompt", "")


def biz_can_reply(connection_id, username):
    """Можно ли отвечать этому пользователю."""
    mode = biz_mode(connection_id)
    allowed = biz_allowed(connection_id)
    denied = biz_denied(connection_id)
    uname = (username or "").lower().lstrip("@")
    if uname in denied:
        return False
    if mode == "none":
        return False
    if mode == "only":
        return uname in allowed
    return True


def biz_owner_for_connection(connection_id):
    return biz_get(connection_id).get("owner_id")


@router.business_connection()
async def on_business_connection(conn: BusinessConnection):
    """Сохраняем подключение и его состояние."""
    log.info("Business connection %s user=%s enabled=%s", conn.id, conn.user.id, conn.is_enabled)
    biz_set(conn.id,
            owner_id=conn.user.id,
            enabled=conn.is_enabled,
            can_read=getattr(conn.rights, "can_read_messages", False) if conn.rights else False,
            can_reply=getattr(conn.rights, "can_reply", False) if conn.rights else False,
            )
    if not conn.is_enabled:
        log.info("Business connection %s отключено", conn.id)


@router.business_message(F.text)
async def on_business_message(m: Message):
    connection_id = m.business_connection_id
    if not connection_id:
        return
    settings = biz_get(connection_id)
    if not settings.get("enabled", True):
        return
    owner_id = settings.get("owner_id")
    if not owner_id:
        return
    # Сообщения от самого владельца не обрабатываем
    if m.from_user and m.from_user.id == owner_id:
        return
    username = (m.from_user.username or "") if m.from_user else ""
    if not biz_can_reply(connection_id, username):
        log.info("Business: ответ для @%s запрещён настройками", username)
        return
    # Проверяем, что бот имеет право отвечать
    if not settings.get("can_reply", True):
        log.warning("Business: нет права can_reply для %s", connection_id)
        return
    text = (m.text or "").strip()
    if not text:
        return
    prompt = biz_prompt(connection_id)
    system = prompt or "Ты вежливый и полезный ассистент. Отвечай кратко и по делу."
    # Используем историю по connection_id + chat.id
    key = (connection_id, m.chat.id)
    history = histories.get(key, [])
    try:
        reply = await call_ai(model_of(owner_id), system,
                              history[-10:] + [{"role": "user", "content": text}])
    except ApiError as e:
        log.warning("Business AI error: %s", e)
        return
    histories[key] = trim(history + [
        {"role": "user", "content": text},
        {"role": "assistant", "content": reply},
    ])
    if biz_signature_enabled(connection_id):
        reply += f"\n\n{biz_signature_text(connection_id)}"
    try:
        await m.bot.send_message(
            chat_id=m.chat.id,
            text=reply,
            business_connection_id=connection_id,
        )
    except Exception as e:
        log.warning("Business send error: %s", e)


@router.edited_business_message(F.text)
async def on_edited_business_message(m: Message):
    # Можно не отвечать на редактирования, чтобы не спамить
    log.info("Business message edited in chat %s", m.chat.id)


@router.deleted_business_messages()
async def on_deleted_business_messages(m):
    connection_id = getattr(m, "business_connection_id", None)
    if connection_id:
        histories.pop((connection_id, m.chat.id), None)


# ───────────────────────── фильтры доступа ─────────────────────────

@router.message.outer_middleware()
async def message_gate(handler, m: Message, data):
    user = m.from_user
    if not user or str(user.id) in store["banned"]:
        return
    text = m.text or ""
    state = data.get("state")
    if text.startswith("/") and state:
        await state.clear()
        data["raw_state"] = None
    if is_group(m):
        if text.startswith("/"):
            command = text.split()[0]
            if "@" not in command and m.bot.id != MAIN_ID and MAIN_ID in group_bots.get(m.chat.id, ()):
                return
            if is_bot_sender(m):
                return
        else:
            replied_to_me = (m.reply_to_message and m.reply_to_message.from_user
                             and m.reply_to_message.from_user.id == m.bot.id)
            mentions_me = f"@{usernames.get(m.bot.id, '-')}".lower() in text.lower()
            if text and not replied_to_me and not mentions_me:
                group_bots.setdefault(m.chat.id, set()).add(m.bot.id)
    else:
        if user.is_bot:
            return
        seen = store["users"].get(str(user.id))
        if seen is None or m.bot.id not in seen:
            put("users", user.id, (seen or []) + [m.bot.id])
        exempt = (text.startswith("/admin")
                  or data.get("raw_state") == AdminStates.waiting_password.state)
        if not exempt and not await is_subscribed(user.id):
            await m.answer(SUB_TEXT, reply_markup=sub_kb())
            return
    return await handler(m, data)


@router.callback_query.outer_middleware()
async def callback_gate(handler, c: CallbackQuery, data):
    if str(c.from_user.id) in store["banned"]:
        return await c.answer("🚫 Доступ закрыт", show_alert=True)
    private = c.message and c.message.chat.type == "private"
    if private and c.data != "check_sub" and not await is_subscribed(c.from_user.id):
        await c.message.answer(SUB_TEXT, reply_markup=sub_kb())
        return await c.answer()
    return await handler(c, data)


@router.my_chat_member()
async def on_membership(event: ChatMemberUpdated):
    if event.new_chat_member.status in ("left", "kicked"):
        group_bots.get(event.chat.id, set()).discard(event.bot.id)


@router.errors()
async def on_error(event: ErrorEvent):
    log.error("Ошибка обработчика", exc_info=event.exception)
    update = event.update
    with contextlib.suppress(Exception):
        if update.callback_query:
            await update.callback_query.answer("⚠️ Что-то пошло не так", show_alert=True)
        elif update.message and not is_bot_sender(update.message):
            await say(update.message, "⚠️ Что-то пошло не так, попробуй ещё раз.")


# ───────────────────────── команды ─────────────────────────

async def is_group_admin(m):
    if getattr(m, "sender_chat", None) and m.sender_chat.id == m.chat.id:
        return True
    try:
        member = await m.bot.get_chat_member(m.chat.id, m.from_user.id)
    except Exception:
        return False
    return member.status in ("administrator", "creator")


async def private_only(m):
    if is_group(m):
        await m.reply("🔒 Эта команда работает только в личке со мной.")
        return False
    return True


@router.message(Command("start", "menu"))
async def cmd_start(m: Message):
    if is_group(m):
        await m.reply("✅ Я в группе. /help — что умею, /prompt — промт, /mode — режим ответов.")
        return
    await m.answer("👋 Привет! Я универсальный AI-бот.\nПиши текст, присылай фото, файлы и "
                   "голосовые, проси картинки.\n\nВыбери действие:", reply_markup=main_menu_kb())


@router.message(Command("help"))
async def cmd_help(m: Message):
    await m.answer(HELP, parse_mode="HTML")


@router.message(Command("cancel"))
async def cmd_cancel(m: Message):
    await m.answer("Отменено.")


def clear_history(m):
    histories.pop(hkey(m), None)
    last_request.pop(hkey(m), None)


@router.message(Command("new", "clear"))
async def cmd_new(m: Message):
    if is_group(m) and not await is_group_admin(m):
        await m.reply("❌ Очистить память группы может только админ.")
        return
    clear_history(m)
    await say(m, "🧹 Начинаем с чистого листа.")


@router.message(Command("language"))
async def cmd_language(m: Message):
    await m.answer("🌍 Выбери язык / Choose your language:", reply_markup=langs_kb())


@router.message(Command("img"))
async def cmd_img(m: Message, command: CommandObject, state: FSMContext):
    if command.args:
        await make_image(m, m.from_user, command.args)
    else:
        await state.set_state(UserStates.waiting_image)
        await say(m, "🎨 Что нарисовать?", reply_markup=CANCEL_KB)


@router.message(Command("ask"))
async def cmd_ask(m: Message, command: CommandObject):
    if command.args or m.reply_to_message:
        await process_text(m, command.args or "Ответь на это сообщение.")
    else:
        await say(m, "Напиши так: /ask твой вопрос")


def quoted_text(m):
    reply = m.reply_to_message
    return (reply.text or reply.caption or "") if reply else ""


@router.message(Command("translate"))
async def cmd_translate(m: Message, command: CommandObject):
    args, source = (command.args or "").strip(), quoted_text(m)
    target = ""
    if source:
        target = args
    elif args:
        first, _, rest = args.partition(" ")
        known = {n.lower() for n in LANG_NAMES.values()} | set(LANG_NAMES)
        hints = ("англ", "рус", "немец", "франц", "испан", "китай", "япон", "укра", "турец", "итал")
        if rest and (first.lower() in known or first.lower().startswith(hints)):
            target, source = first, rest
        else:
            source = args
    if not source:
        await say(m, "Напиши /translate английский привет — или ответь командой на сообщение.")
        return
    code = get_lang(m.from_user)
    target = target or f"{LANG_NAMES.get(code, code)} (если текст уже на нём, то на английский)"
    await ask_ai(m, m.from_user, f"Переведи на {target}. Только перевод:\n\n{source}", remember=False)


@router.message(Command("summary", "sum"))
async def cmd_summary(m: Message, command: CommandObject):
    source = command.args or quoted_text(m)
    if not source:
        await say(m, "Ответь командой /summary на длинное сообщение или напиши текст после неё.")
        return
    await ask_ai(m, m.from_user, f"Кратко перескажи главное:\n\n{source}", remember=False)


@router.message(Command("remind"))
async def cmd_remind(m: Message, command: CommandObject):
    found = re.match(r"(\d{1,4})\s*([a-zа-я]+)\s+(.+)", (command.args or "").strip(), re.I | re.S)
    unit = {"с": 1, "s": 1, "м": 60, "m": 60, "ч": 3600, "h": 3600, "д": 86400, "d": 86400}
    if not found or found[2][0].lower() not in unit or int(found[1]) == 0:
        await say(m, "⏰ Примеры:\n/remind 10м выключить чайник\n/remind 2ч позвонить")
        return
    mine = sum(1 for r in store.reminders if r["user"] == m.from_user.id)
    if mine >= 10:
        await say(m, "❌ Не больше 10 активных напоминаний.")
        return
    delay = min(int(found[1]) * unit[found[2][0].lower()], 366 * 86400)
    store.reminders.append({"at": time.time() + delay, "bot": m.bot.id, "chat": m.chat.id,
                            "thread": thread_id(m), "user": m.from_user.id, "text": found[3][:1000]})
    store.dirty = True
    await say(m, f"⏰ Напомню через {found[1]} {found[2]}.")


@router.message(Command("export"))
async def cmd_export(m: Message):
    if not await private_only(m):
        return
    history = histories.get(hkey(m))
    if not history:
        await m.answer("Диалог пока пуст.")
        return
    text = "\n\n".join(f"{'Ты' if h['role'] == 'user' else 'Бот'}:\n{h['content']}" for h in history)
    await send_file(m, text.encode(), "dialog.txt", caption="💾 Твой диалог")


def profile_text(user):
    day, count = store["usage"].get(str(user.id), ["", 0])
    used = count if day == dt.date.today().isoformat() else 0
    code = get_lang(user)
    role = ROLES.get(store["roles"].get(str(user.id)), ROLES["default"])[0]
    mine = sum(1 for i in store["mirrors"].values() if i.get("created_by") == user.id)
    return (f"👤 <b>Профиль</b>\nID: <code>{user.id}</code>\n"
            f"Запросов сегодня: {used}" + (f" из {DAILY_LIMIT}" if DAILY_LIMIT else "") +
            f"\nЯзык: {html.escape(LANG_NAMES.get(code, code))}\nРоль: {role}\n"
            f"Модель: {html.escape(model_of(user.id))}\nЗеркал: {mine} из {MAX_MIRRORS}")


@router.message(Command("profile"))
async def cmd_profile(m: Message):
    await say(m, profile_text(m.from_user), parse_mode="HTML")


def role_kb(uid):
    current = store["roles"].get(str(uid), "default")
    rows = [[(("✅ " if key == current else "") + title, f"role:{key}")]
            for key, (title, _) in ROLES.items()]
    return kb(*rows, [("◀️ В меню", "menu:back")])


@router.message(Command("role"))
async def cmd_role(m: Message):
    if await private_only(m):
        await m.answer("🎭 Выбери роль:", reply_markup=role_kb(m.from_user.id))


def model_kb(uid):
    current = model_of(uid)
    rows = [[(("✅ " if name == current else "") + name, f"model:{i}")]
            for i, name in enumerate(CHAT_MODELS)]
    return kb(*rows, [("◀️ В меню", "menu:back")])


@router.message(Command("model"))
async def cmd_model(m: Message):
    if await private_only(m):
        await m.answer("🧠 Выбери модель:", reply_markup=model_kb(m.from_user.id))


@router.message(Command("mode"))
async def cmd_mode(m: Message, command: CommandObject):
    if not is_group(m):
        await m.answer("Эта команда для групп.")
        return
    if not await is_group_admin(m):
        await m.reply("❌ Только админ группы.")
        return
    value = (command.args or "").strip().lower()
    if value not in ("all", "mention"):
        await m.reply("/mode all — отвечаю на всё\n/mode mention — только на @упоминание и реплаи")
        return
    put("modes", m.chat.id, value)
    await m.reply("✅ Режим сохранён.")


@router.message(Command("prompt"))
async def cmd_prompt(m: Message, command: CommandObject):
    section, key = ("gprompts", m.chat.id) if is_group(m) else ("uprompts", m.from_user.id)
    if is_group(m) and not await is_group_admin(m):
        await m.reply("❌ Только админ группы может менять промт.")
        return
    text = (command.args or "").strip()
    if not text:
        current = store[section].get(str(key), "(не задан)")
        await say(m, f"🎯 Промт:\n{current[:3500]}\n\n/prompt <текст> — установить\n"
                     "/resetprompt — сбросить")
        return
    put(section, key, text[:4000])
    await say(m, "✅ Промт установлен.")


@router.message(Command("resetprompt"))
async def cmd_resetprompt(m: Message):
    if is_group(m) and not await is_group_admin(m):
        await m.reply("❌ Только админ группы.")
        return
    put("gprompts" if is_group(m) else "uprompts", m.chat.id if is_group(m) else m.from_user.id, None)
    await say(m, "✅ Промт сброшен.")


# ───────────────────────── Business команды ─────────────────────────

@router.message(Command("business"))
async def cmd_business(m: Message):
    if not await private_only(m):
        return
    # Находим подключения, где owner_id == m.from_user.id
    mine = [(cid, s) for cid, s in store["business"].items()
            if s.get("owner_id") == m.from_user.id]
    if not mine:
        await m.answer("💼 У тебя пока нет подключённых бизнес-аккаунтов.\n\n" + BUSINESS_HELP,
                       parse_mode="HTML")
        return
    lines = ["💼 <b>Твои бизнес-подключения</b>"]
    for cid, s in mine:
        status = "🟢" if s.get("enabled") else "🔴"
        lines.append(f"{status} <code>{cid}</code>")
        lines.append(f"   Режим: {s.get('mode', 'all')}")
        lines.append(f"   Подпись: {'вкл' if biz_signature_enabled(cid) else 'выкл'}")
        lines.append(f"   Разрешено: {', '.join(biz_allowed(cid)) or '—'}")
        lines.append(f"   Запрещено: {', '.join(biz_denied(cid)) or '—'}")
    lines.append("\n/prompt — промт, /signature — подпись, /allow, /deny, /bizmode — фильтры")
    await m.answer("\n".join(lines), parse_mode="HTML")


@router.message(Command("business_prompt"))
async def cmd_business_prompt(m: Message, command: CommandObject, state: FSMContext):
    if not await private_only(m):
        return
    mine = [cid for cid, s in store["business"].items() if s.get("owner_id") == m.from_user.id]
    if not mine:
        await m.answer("Сначала подключи бизнес-бота.")
        return
    cid = mine[0]
    if command.args:
        biz_set(cid, prompt=command.args[:4000])
        await m.answer("✅ Бизнес-промт установлен.")
    else:
        await state.set_state(UserStates.waiting_business_prompt)
        await m.answer("✏️ Пришли текст промта для автоответчика:", reply_markup=CANCEL_KB)


@router.message(UserStates.waiting_business_prompt, F.text)
async def st_business_prompt(m: Message, state: FSMContext):
    mine = [cid for cid, s in store["business"].items() if s.get("owner_id") == m.from_user.id]
    if mine:
        biz_set(mine[0], prompt=m.text.strip()[:4000])
        await m.answer("✅ Бизнес-промт установлен.")
    await state.clear()


@router.message(Command("business_signature"))
async def cmd_business_signature(m: Message, command: CommandObject):
    if not await private_only(m):
        return
    mine = [cid for cid, s in store["business"].items() if s.get("owner_id") == m.from_user.id]
    if not mine:
        await m.answer("Сначала подключи бизнес-бота.")
        return
    cid = mine[0]
    value = (command.args or "").strip().lower()
    if value in ("off", "0", "выкл", "false"):
        biz_set(cid, signature_enabled=False)
        await m.answer("✅ Подпись отключена.")
    elif value in ("on", "1", "вкл", "true"):
        biz_set(cid, signature_enabled=True)
        await m.answer("✅ Подпись включена.")
    else:
        current = "вкл" if biz_signature_enabled(cid) else "выкл"
        await m.answer(f"Подпись сейчас: {current}\n/business_signature on — включить\n"
                       "/business_signature off — выключить")


@router.message(Command("business_allow"))
async def cmd_business_allow(m: Message, command: CommandObject):
    if not await private_only(m):
        return
    mine = [cid for cid, s in store["business"].items() if s.get("owner_id") == m.from_user.id]
    if not mine:
        await m.answer("Сначала подключи бизнес-бота.")
        return
    cid = mine[0]
    uname = (command.args or "").strip().lstrip("@").lower()
    if not uname:
        await m.answer("Напиши: /business_allow @username")
        return
    allowed = biz_allowed(cid)
    allowed.add(uname)
    biz_set(cid, allowed=list(allowed))
    await m.answer(f"✅ @{uname} добавлен в разрешённые.")


@router.message(Command("business_deny"))
async def cmd_business_deny(m: Message, command: CommandObject):
    if not await private_only(m):
        return
    mine = [cid for cid, s in store["business"].items() if s.get("owner_id") == m.from_user.id]
    if not mine:
        await m.answer("Сначала подключи бизнес-бота.")
        return
    cid = mine[0]
    uname = (command.args or "").strip().lstrip("@").lower()
    if not uname:
        await m.answer("Напиши: /business_deny @username")
        return
    denied = biz_denied(cid)
    denied.add(uname)
    biz_set(cid, denied=list(denied))
    await m.answer(f"✅ @{uname} добавлен в запрещённые.")


@router.message(Command("business_mode"))
async def cmd_business_mode(m: Message, command: CommandObject):
    if not await private_only(m):
        return
    mine = [cid for cid, s in store["business"].items() if s.get("owner_id") == m.from_user.id]
    if not mine:
        await m.answer("Сначала подключи бизнес-бота.")
        return
    cid = mine[0]
    value = (command.args or "").strip().lower()
    if value in ("all", "only", "none"):
        biz_set(cid, mode=value)
        await m.answer(f"✅ Режим: {value}")
    else:
        await m.answer("Режимы:\n"
                       "/business_mode all — отвечать всем (кроме запрещённых)\n"
                       "/business_mode only — только разрешённым\n"
                       "/business_mode none — никому не отвечать")


# ───────────────────────── зеркала ─────────────────────────

TOKEN_RE = re.compile(r"\b\d{6,12}:[A-Za-z0-9_-]{30,}")


def mirrors_of(uid):
    return {bid: i for bid, i in store["mirrors"].items() if i.get("created_by") == uid}


def mirrors_view(uid):
    own = mirrors_of(uid)
    if not own:
        return "У тебя пока нет зеркал.", kb([("🆕 Создать зеркало", "menu:new_mirror")],
                                            [("◀️ В меню", "menu:back")])
    lines, rows = ["📋 <b>Твои зеркала</b>"], []
    for bid, info in own.items():
        status = "⚠️ токен отозван" if info.get("dead") else "🟢 работает"
        lines.append(f"@{info['username']} — {status}")
        rows.append([(f"🗑 Удалить @{info['username']}", f"delm:{bid}")])
    return "\n".join(lines), kb(*rows, [("◀️ В меню", "menu:back")])


@router.message(Command("newbot"))
async def cmd_newbot(m: Message, state: FSMContext):
    if not await private_only(m):
        return
    await state.set_state(MirrorStates.waiting_token)
    await m.answer(MIRROR_HELP, parse_mode="HTML", reply_markup=CANCEL_KB)


@router.message(Command("mybots", "delbot"))
async def cmd_mybots(m: Message):
    if await private_only(m):
        text, markup = mirrors_view(m.from_user.id)
        await m.answer(text, parse_mode="HTML", reply_markup=markup)


@router.callback_query(F.data == "menu:new_mirror")
async def cb_new_mirror(c: CallbackQuery, state: FSMContext):
    if c.message.chat.type != "private":
        return await c.answer("Только в личке", show_alert=True)
    await state.set_state(MirrorStates.waiting_token)
    await edit(c, MIRROR_HELP, CANCEL_KB)
    await c.answer()


@router.callback_query(F.data == "menu:my_mirrors")
async def cb_my_mirrors(c: CallbackQuery):
    text, markup = mirrors_view(c.from_user.id)
    await edit(c, text, markup)
    await c.answer()


@router.callback_query(F.data.startswith("delm:"))
async def cb_delete_mirror(c: CallbackQuery):
    bid = c.data.split(":")[1]
    info = mirrors_of(c.from_user.id).get(bid)
    if info:
        await edit(c, f"Удалить зеркало @{info['username']}?",
                   kb([("🗑 Да, удалить", f"delmy:{bid}"), ("Отмена", "menu:my_mirrors")]))
    await c.answer()


@router.callback_query(F.data.startswith("delmy:"))
async def cb_delete_confirm(c: CallbackQuery):
    bid = c.data.split(":")[1]
    if bid not in mirrors_of(c.from_user.id):
        return await c.answer("Зеркало не найдено", show_alert=True)
    put("mirrors", bid, None)
    await store.flush()
    await c.answer("Удалено")
    text, markup = mirrors_view(c.from_user.id)
    await edit(c, text, markup)
    await stop_bot(int(bid))


@router.message(MirrorStates.waiting_token)
async def st_mirror_token(m: Message, state: FSMContext):
    found = TOKEN_RE.search(m.text or "")
    if not found:
        await m.answer("❌ Не вижу токен. Он выглядит так: <code>1234567890:AAH...</code>",
                       parse_mode="HTML", reply_markup=CANCEL_KB)
        return
    token, uid = found.group(0), m.from_user.id
    bid = int(token.split(":")[0])
    await safe_delete(m)
    info = store["mirrors"].get(str(bid))
    problem = None
    if bid == MAIN_ID:
        problem = "Это токен основного бота. Создай в @BotFather нового."
    elif info and info.get("created_by") != uid:
        problem = "Этот бот уже добавлен другим пользователем."
    elif not info and len(mirrors_of(uid)) >= MAX_MIRRORS and uid not in admins:
        problem = f"Можно не больше {MAX_MIRRORS} зеркал. Удали лишнее в «Мои зеркала»."
    if problem:
        await m.answer(f"❌ {problem}", reply_markup=BACK_KB)
        await state.clear()
        return
    try:
        username = await start_mirror(token)
    except Exception as e:
        log.warning("Зеркало не запустилось: %s", type(e).__name__)
        await m.answer("❌ Telegram не принял этот токен. Проверь его и пришли ещё раз.",
                       reply_markup=CANCEL_KB)
        return
    put("mirrors", bid, {"token": token, "username": username, "created_by": uid})
    await store.flush()
    await state.clear()
    await m.answer(f"✅ Зеркало @{username} создано и запущено!\nОткрой его и нажми /start.",
                   reply_markup=BACK_KB)


# ───────────────────────── кнопки меню ─────────────────────────

@router.callback_query(F.data == "menu:back")
async def cb_back(c: CallbackQuery, state: FSMContext):
    await state.clear()
    await edit(c, "Выбери действие:", main_menu_kb())
    await c.answer()


@router.callback_query(F.data == "menu:help")
async def cb_help(c: CallbackQuery):
    await edit(c, HELP, BACK_KB)
    await c.answer()


@router.callback_query(F.data == "menu:business")
async def cb_menu_business(c: CallbackQuery):
    mine = [cid for cid, s in store["business"].items() if s.get("owner_id") == c.from_user.id]
    if not mine:
        await edit(c, BUSINESS_HELP, BACK_KB)
    else:
        await edit(c, "💼 Бизнес-настройки. Используй команды /business, /business_prompt, "
                      "/business_signature и фильтры.", BACK_KB)
    await c.answer()


@router.callback_query(F.data == "menu:lang")
async def cb_menu_lang(c: CallbackQuery):
    await edit(c, "🌍 Выбери язык:", langs_kb())
    await c.answer()


@router.callback_query(F.data.startswith("lang:"))
async def cb_lang(c: CallbackQuery, state: FSMContext):
    code = c.data.split(":", 1)[1]
    if code == "custom":
        await state.set_state(UserStates.waiting_custom_lang)
        await edit(c, "🌍 Напиши название языка:", CANCEL_KB)
    else:
        put("langs", c.from_user.id, code)
        await edit(c, f"✅ Язык: {LANG_NAMES.get(code, code)}", BACK_KB)
    await c.answer()


@router.callback_query(F.data == "menu:prompt")
async def cb_menu_prompt(c: CallbackQuery):
    current = store["uprompts"].get(str(c.from_user.id), "(не задан)")
    await edit(c, f"🎯 <b>Твой промт:</b>\n{html.escape(current[:3000])}",
               kb([("✏️ Изменить", "prompt:edit"), ("🗑 Сбросить", "prompt:reset")],
                  [("◀️ В меню", "menu:back")]))
    await c.answer()


@router.callback_query(F.data.startswith("prompt:"))
async def cb_prompt(c: CallbackQuery, state: FSMContext):
    if c.data == "prompt:edit":
        await state.set_state(UserStates.waiting_prompt)
        await edit(c, "✏️ Пришли новый промт одним сообщением:", CANCEL_KB)
    else:
        put("uprompts", c.from_user.id, None)
        await edit(c, "✅ Промт сброшен.", BACK_KB)
    await c.answer()


@router.callback_query(F.data == "menu:image")
async def cb_image(c: CallbackQuery, state: FSMContext):
    await state.set_state(UserStates.waiting_image)
    await edit(c, "🎨 Что нарисовать?", CANCEL_KB)
    await c.answer()


@router.callback_query(F.data == "menu:profile")
async def cb_profile(c: CallbackQuery):
    await edit(c, profile_text(c.from_user), BACK_KB)
    await c.answer()


@router.callback_query(F.data == "menu:role")
async def cb_menu_role(c: CallbackQuery):
    await edit(c, "🎭 Выбери роль:", role_kb(c.from_user.id))
    await c.answer()


@router.callback_query(F.data.startswith("role:"))
async def cb_role(c: CallbackQuery):
    key = c.data.split(":")[1]
    if key in ROLES:
        put("roles", c.from_user.id, key)
        await edit(c, f"✅ Роль: {ROLES[key][0]}", BACK_KB)
    await c.answer()


@router.callback_query(F.data == "menu:model")
async def cb_menu_model(c: CallbackQuery):
    await edit(c, "🧠 Выбери модель:", model_kb(c.from_user.id))
    await c.answer()


@router.callback_query(F.data.startswith("model:"))
async def cb_model(c: CallbackQuery):
    index = int(c.data.split(":")[1])
    if 0 <= index < len(CHAT_MODELS):
        put("models", c.from_user.id, CHAT_MODELS[index])
        await edit(c, f"✅ Модель: {html.escape(CHAT_MODELS[index])}", BACK_KB)
    await c.answer()


@router.callback_query(F.data == "clear")
async def cb_clear(c: CallbackQuery):
    clear_history(c.message)
    await c.answer("🧹 Память диалога очищена", show_alert=True)


@router.callback_query(F.data == "regen")
async def cb_regen(c: CallbackQuery):
    last = last_request.get(hkey(c.message))
    if not last:
        return await c.answer("Нечего повторять", show_alert=True)
    await c.answer("🔁 Генерирую заново")
    await ask_ai(c.message, c.from_user, last[0], last[1], redo=True)


@router.callback_query(F.data == "check_sub")
async def cb_check(c: CallbackQuery):
    if await is_subscribed(c.from_user.id, fresh=True):
        await c.answer("✅ Подписка подтверждена")
        await edit(c, "👋 Готово! Выбери действие:", main_menu_kb())
    else:
        await c.answer("❌ Ты ещё не подписан", show_alert=True)


# ───────────────────────── админка ─────────────────────────

ADMIN_KB = kb([("📢 Рассылка", "admin:broadcast"), ("📊 Статистика", "admin:stats")],
              [("🩺 Диагностика", "admin:diag")])


def is_admin(event):
    return event.from_user.id in admins and event.bot.id == MAIN_ID


@router.message(Command("admin"))
async def cmd_admin(m: Message, state: FSMContext):
    if is_group(m) or m.bot.id != MAIN_ID:
        return
    if m.from_user.id in admins:
        await m.answer("🛠 Админ-панель. /ban ID, /unban ID", reply_markup=ADMIN_KB)
    elif not ADMIN_PASSWORD:
        await m.answer("Админка выключена: задай ADMIN_PASSWORD.")
    else:
        await state.set_state(AdminStates.waiting_password)
        await m.answer("🔐 Введи пароль:")


@router.message(AdminStates.waiting_password)
async def st_password(m: Message, state: FSMContext):
    uid = m.from_user.id
    await state.clear()
    await safe_delete(m)
    tries = [t for t in admin_tries.get(uid, []) if t > time.time() - 3600]
    if len(tries) >= 5:
        await m.answer("⛔ Слишком много попыток. Подожди час.")
        return
    if hmac.compare_digest((m.text or "").encode(), ADMIN_PASSWORD.encode()):
        admins.add(uid)
        await m.answer("🛠 Админ-панель. /ban ID, /unban ID", reply_markup=ADMIN_KB)
    else:
        admin_tries[uid] = tries + [time.time()]
        await m.answer("❌ Неверный пароль.")


@router.message(Command("ban", "unban"))
async def cmd_ban(m: Message, command: CommandObject):
    if not is_admin(m):
        return
    target = (command.args or "").strip()
    if not target.isdigit() or int(target) in admins:
        await m.answer("Напиши: /ban 123456789")
        return
    put("banned", target, True if command.command == "ban" else None)
    await m.answer("✅ Готово.")


async def diagnostics():
    lines = ["Хранилище: " + ("Redis ✅" if store.redis else "файл ⚠️ (на Render сотрётся)")]
    lines.append(f"Ботов запущено: {len(bots)}")
    if REQUIRE_SUB and CHANNEL_ID:
        try:
            me = await bots[MAIN_ID].get_chat_member(CHANNEL_ID, MAIN_ID)
            lines.append("Бот админ канала: " + ("✅" if me.status == "administrator" else "❌"))
        except Exception as e:
            lines.append(f"Канал: ❌ {e}")
    try:
        result = await api_request("/models", method="GET", timeout=30, retries=0)
        available = {x.get("id") for x in result.get("data", [])}
        for name in [*CHAT_MODELS, IMAGE_MODEL, TRANSCRIBE_MODEL]:
            lines.append(f"Модель {name}: " + ("✅" if name in available else "❓ нет в списке"))
    except ApiError as e:
        lines.append(f"API: ❌ {e}")
    return "\n".join(lines)


@router.callback_query(F.data.startswith("admin:"))
async def cb_admin(c: CallbackQuery, state: FSMContext):
    if not is_admin(c):
        return await c.answer("Нет доступа", show_alert=True)
    await c.answer()
    action = c.data.split(":")[1]
    if action == "stats":
        await c.message.answer(
            f"👥 Пользователей: {len(store['users'])}\n🤖 Зеркал: {len(store['mirrors'])}\n"
            f"💬 Запросов всего: {store['stats'].get('requests', 0)}\n🚫 В бане: {len(store['banned'])}")
    elif action == "diag":
        await c.message.answer(await diagnostics())
    elif action == "broadcast":
        await state.set_state(AdminStates.waiting_broadcast)
        await c.message.answer("📢 Пришли сообщение для рассылки. /cancel — отмена.")


@router.message(AdminStates.waiting_broadcast)
async def st_broadcast(m: Message, state: FSMContext):
    await state.set_state(AdminStates.confirm_broadcast)
    await state.update_data(message_id=m.message_id, text=m.text or m.caption or "")
    await m.answer(f"Отправить это {len(store['users'])} пользователям?",
                   reply_markup=kb([("✅ Отправить", "bc:yes"), ("✖️ Отмена", "bc:no")]))


async def broadcast(admin_chat, message_id, text):
    ok = fail = 0
    for uid, bot_ids in list(store["users"].items()):
        target = bot_ids[0] if bot_ids and MAIN_ID not in bot_ids else MAIN_ID
        bot = bots.get(target)
        for _ in range(2):
            try:
                if target == MAIN_ID:
                    await bot.copy_message(chat_id=int(uid), from_chat_id=admin_chat,
                                           message_id=message_id)
                elif bot and text:
                    await bot.send_message(int(uid), text)
                else:
                    raise ValueError
                ok += 1
                break
            except TelegramRetryAfter as e:
                await asyncio.sleep(e.retry_after)
            except Exception:
                fail += 1
                break
        await asyncio.sleep(0.05)
    await bots[MAIN_ID].send_message(admin_chat, f"✅ Доставлено: {ok}\n❌ Ошибок: {fail}")


@router.callback_query(F.data.startswith("bc:"))
async def cb_broadcast(c: CallbackQuery, state: FSMContext):
    data = await state.get_data()
    await state.clear()
    if not is_admin(c) or "message_id" not in data:
        return await c.answer("Рассылка отменена", show_alert=True)
    if c.data == "bc:yes":
        spawn(broadcast(c.message.chat.id, data["message_id"], data["text"]))
        await edit(c, "📤 Рассылка запущена.")
    else:
        await edit(c, "Отменено.")
    await c.answer()


# ───────────────────────── ввод по кнопкам ─────────────────────────

@router.message(UserStates.waiting_custom_lang, F.text)
async def st_lang(m: Message, state: FSMContext):
    lang = m.text.strip()[:64]
    put("langs", m.from_user.id, lang)
    await state.clear()
    await say(m, f"✅ Язык: {lang}", reply_markup=BACK_KB)


@router.message(UserStates.waiting_prompt, F.text)
async def st_prompt(m: Message, state: FSMContext):
    put("uprompts", m.from_user.id, m.text.strip()[:4000])
    await state.clear()
    await m.answer("✅ Промт установлен.", reply_markup=BACK_KB)


@router.message(UserStates.waiting_image, F.text)
async def st_image(m: Message, state: FSMContext):
    await state.clear()
    await make_image(m, m.from_user, m.text)


# ───────────────────────── медиа и текст ─────────────────────────

@router.message(F.photo)
async def h_photo(m: Message):
    items = [m]
    if m.media_group_id:
        key = (m.bot.id, m.media_group_id)
        if key in albums:
            albums[key].append(m)
            return
        albums[key] = items
        await asyncio.sleep(1.5)
        albums.pop(key, None)
    lead = next((x for x in items if x.caption), items[0])
    if not should_respond(lead):
        return
    images = []
    for item in items[:5]:
        data = await download(item, item.photo[-1])
        if data:
            images.append(image_part(data))
    if images:
        caption = strip_mention(lead, lead.caption or "") or "Опиши, что на изображении."
        await ask_ai(lead, lead.from_user, [{"type": "text", "text": caption}] + images, caption)


@router.message(F.document)
async def h_document(m: Message):
    if not should_respond(m):
        return
    doc = m.document
    name, mime = doc.file_name or "файл", (doc.mime_type or "").lower()
    data = await download(m, doc)
    if data is None:
        return
    caption = strip_mention(m, m.caption or "") or "Проанализируй."
    if mime.startswith("image/"):
        await ask_ai(m, m.from_user,
                     [{"type": "text", "text": caption}, image_part(data, mime)], caption)
        return
    try:
        text = await asyncio.to_thread(extract_document, data, name, mime)
    except Exception:
        log.exception("Разбор файла")
        await say(m, "❌ Не получилось прочитать файл: он повреждён или защищён паролем.")
        return
    if text is None:
        await say(m, "📎 Этот формат не поддерживаю. Могу: картинки, PDF, DOCX, XLSX, PPTX, ZIP, "
                     "текст и код.")
    elif not text.strip():
        await say(m, "❌ В файле нет текста (возможно, это скан). Пришли страницу как фото.")
    else:
        note = "\n[файл обрезан]" if len(text) > 15000 else ""
        await ask_ai(m, m.from_user,
                     f"Файл «{name}»:\n{text[:15000]}{note}\n\nЗадание: {caption}", caption)


@router.message(F.voice | F.audio | F.video_note)
async def h_voice(m: Message):
    if not should_respond(m):
        return
    if not has_quota(m.from_user.id):
        await limit_reached(m, m.from_user)
        return
    media = m.voice or m.audio or m.video_note
    data = await download(m, media, 20 * 1024 * 1024)
    if data is None:
        return
    if m.voice:
        name, mime = "voice.ogg", "audio/ogg"
    elif m.video_note:
        name, mime = "video.mp4", "video/mp4"
    else:
        name, mime = m.audio.file_name or "audio.mp3", m.audio.mime_type or "audio/mpeg"
    try:
        async with busy(m, "🎧 Слушаю..."):
            text = await transcribe(data, name, mime)
    except ApiError as e:
        await say(m, f"❌ Аудио: {e}")
        return
    await say(m, f"🎧 Расшифровка: {text[:4000]}")
    await process_text(m, text)


@router.message(F.sticker)
async def h_sticker(m: Message):
    if should_respond(m) and not is_bot_sender(m):
        emoji = m.sticker.emoji or "🙂"
        await ask_ai(m, m.from_user, f"Пользователь отправил стикер {emoji}. Ответь коротко и живо.")


@router.message(F.text.startswith("/"))
async def h_unknown_command(m: Message):
    if not is_group(m):
        await m.answer("Не знаю такую команду. Список: /help")


@router.message(F.text)
async def h_text(m: Message):
    if not should_respond(m):
        return
    if is_bot_sender(m):
        await asyncio.sleep(2)
    await process_text(m, strip_mention(m, m.text) or "Привет!")


# ───────────────────────── запуск ботов ─────────────────────────

COMMANDS = [("start", "Меню"), ("new", "Новый диалог"), ("img", "Нарисовать"),
            ("ask", "Задать вопрос"), ("translate", "Перевести"), ("summary", "Пересказать"),
            ("remind", "Напоминание"), ("role", "Роль"), ("language", "Язык"),
            ("profile", "Профиль"), ("newbot", "Создать зеркало"),
            ("business", "Бизнес-автоответчик"), ("business_prompt", "Промт для бизнеса"),
            ("business_signature", "Подпись автоответчика"), ("help", "Помощь")]


async def poll(bot):
    allowed = dp.resolve_used_update_types()
    # Явно добавляем business-типы, чтобы они точно приходили
    for t in ("business_connection", "business_message",
              "edited_business_message", "deleted_business_messages"):
        if t not in allowed:
            allowed.append(t)
    offset, delay, ready = None, 1, False
    while True:
        try:
            if not ready:
                await bot.delete_webhook(drop_pending_updates=True)
                await bot.set_my_commands([BotCommand(command=c, description=d) for c, d in COMMANDS])
                ready = True
            updates = await bot.get_updates(offset=offset, timeout=30, allowed_updates=allowed,
                                            request_timeout=75)
            delay = 1
        except TelegramUnauthorizedError:
            log.warning("Токен бота %s отозван", bot.id)
            if str(bot.id) in store["mirrors"]:
                store["mirrors"][str(bot.id)]["dead"] = True
                store.dirty = True
            return
        except TelegramRetryAfter as e:
            await asyncio.sleep(e.retry_after)
            continue
        except Exception as e:
            log.warning("Polling %s: %s", bot.id, type(e).__name__)
            await asyncio.sleep(delay)
            delay = min(delay * 2, 30)
            continue
        for update in updates:
            offset = update.update_id + 1
            spawn(dp.feed_update(bot, update))


def run_bot(bot, username):
    bots[bot.id] = bot
    usernames[bot.id] = username
    pollers[bot.id] = spawn(poll(bot))


async def stop_bot(bot_id):
    if bot_id == MAIN_ID:
        return
    task, bot = pollers.pop(bot_id, None), bots.pop(bot_id, None)
    usernames.pop(bot_id, None)
    for present in group_bots.values():
        present.discard(bot_id)
    if task:
        task.cancel()
    if bot:
        await bot.session.close()


async def start_mirror(token):
    bot = Bot(token=token)
    try:
        me = await bot.get_me()
    except Exception:
        await bot.session.close()
        raise
    await stop_bot(me.id)
    run_bot(bot, me.username)
    log.info("Зеркало запущено: @%s", me.username)
    return me.username


async def reminder_loop():
    while True:
        await asyncio.sleep(5)
        now = time.time()
        due = [r for r in store.reminders if r["at"] <= now]
        for reminder in due:
            store.reminders.remove(reminder)
            store.dirty = True
            bot = bots.get(reminder["bot"]) or bots.get(MAIN_ID)
            try:
                await bot.send_message(reminder["chat"], f"⏰ Напоминание: {reminder['text']}",
                                       message_thread_id=reminder.get("thread"))
            except (TelegramForbiddenError, TelegramBadRequest) as e:
                log.info("Напоминание не доставлено: %s", e)
            except Exception:
                reminder["at"] = now + 60
                store.reminders.append(reminder)


async def start_web():
    async def health(_):
        return web.Response(text="OK")

    app = web.Application()
    app.router.add_get("/", health)
    app.router.add_get("/health", health)
    runner = web.AppRunner(app)
    await runner.setup()
    await web.TCPSite(runner, "0.0.0.0", PORT).start()
    log.info("Web на порту %s", PORT)
    return runner


dp.include_router(router)


async def main():
    global http, MAIN_ID
    missing = [n for n, v in (("BOT_TOKEN", BOT_TOKEN), ("API_KEY", API_KEY)) if not v]
    if missing:
        raise SystemExit("Не заданы переменные окружения: " + ", ".join(missing))

    runner = await start_web()
    await store.load()
    http = ClientSession()

    main_bot = Bot(token=BOT_TOKEN)
    me = await main_bot.get_me()
    MAIN_ID = me.id
    run_bot(main_bot, me.username)
    log.info("Основной бот: @%s", me.username)

    for bid, info in list(store["mirrors"].items()):
        if info.get("dead") or int(bid) == MAIN_ID:
            continue
        try:
            run_bot(Bot(token=info["token"]), info["username"])
        except Exception as e:
            log.warning("Зеркало @%s не запущено: %s", info.get("username"), type(e).__name__)

    spawn(store.autoflush())
    spawn(reminder_loop())

    stop = asyncio.Event()
    loop = asyncio.get_running_loop()
    for sig in (signal.SIGINT, signal.SIGTERM):
        with contextlib.suppress(NotImplementedError):
            loop.add_signal_handler(sig, stop.set)
    await stop.wait()

    for task in list(_tasks):
        task.cancel()
    await store.flush()
    for bot in bots.values():
        await bot.session.close()
    await http.close()
    await runner.cleanup()


if __name__ == "__main__":
    asyncio.run(main())