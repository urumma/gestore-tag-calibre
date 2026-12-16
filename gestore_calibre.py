#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
# Copyright (C) 2026 urumma
#
# Questo programma è software libero: puoi ridistribuirlo e/o modificarlo
# secondo i termini della GNU General Public License pubblicata dalla Free
# Software Foundation, versione 3 o (a tua scelta) successiva. È distribuito
# SENZA ALCUNA GARANZIA. Vedi il file LICENSE.
"""Gestore Libreria: libri, tag e autori di una libreria Calibre.

App desktop (Qt) per gestire tag e autori di una libreria Calibre e
aggiungere ai libri il tag con la nazionalità dell'autore (da Wikidata).

Avvio:  calibre-debug -e gestore_calibre.py  [-- --library /percorso/libreria]
"""

import difflib
import gzip
import hashlib
import json
import os
import re
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import threading
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime

from qt.core import (
    QAbstractItemView, QAction, QApplication, QCheckBox, QComboBox, QDesktopServices,
    QDialog, QDialogButtonBox, QFileDialog, QFrame, QHBoxLayout, QHeaderView, QIcon,
    QInputDialog, QLabel, QLineEdit, QListWidget, QMainWindow, QMenu, QMessageBox,
    QProcess, QProgressBar, QPushButton, QSizePolicy, QSplitter, QStyledItemDelegate, QTableWidget, QTableWidgetItem,
    QTabWidget, QThread, QTimer, QTranslator, QTreeWidget, QTreeWidgetItem, QUrl,
    QVBoxLayout, QWidget, Qt, pyqtSignal,
    QDate, QDateEdit, QDoubleSpinBox, QFormLayout, QPixmap, QPlainTextEdit, QTextBrowser,
)

APP_NAME = 'Gestore Libreria'
APP_VERSION = '2.0.0'          # la legge anche packaging/build-deb.sh
APP_URL = 'https://github.com/urumma/gestore-tag-calibre'
CONFIG_DIR = os.path.expanduser('~/.config/gestore-calibre')
DATA_DIR = os.path.expanduser('~/.local/share/gestore-calibre')
BACKUP_DIR = os.path.join(DATA_DIR, 'backup')
CONFIG_FILE = os.path.join(CONFIG_DIR, 'config.json')
WIKIDATA_CACHE = os.path.join(CONFIG_DIR, 'wikidata_cache.json')
MANUAL_FILE = os.path.join(CONFIG_DIR, 'nazioni_scelte_a_mano.json')
IGNORED_AUTHORS_FILE = os.path.join(CONFIG_DIR, 'autori_ignorati.json')
COUNTRY_LABELS_FILE = os.path.join(CONFIG_DIR, 'nomi_nazioni_wikidata.json')
UNDO_FILE = os.path.join(DATA_DIR, 'annulla.json')
LOG_FILE = os.path.join(DATA_DIR, 'registro.txt')
MAX_UNDO = 30
# Copia completa della libreria (libri + database) sul disco del PC
# Accanto al programma se la cartella è scrivibile (copia di sviluppo), altrimenti
# (app installata in /usr/share) nella cartella dei dati dell'utente.
_APP_DIR = os.path.dirname(os.path.abspath(__file__))
LIBRARY_BACKUP_DIR = os.path.join(_APP_DIR if os.access(_APP_DIR, os.W_OK) else DATA_DIR,
                                  'backup-libreria')
LIBRARY_BACKUP_DAYS = 10
# File tolti o sostituiti nella copia: spostati in una cartella «.rimossi» (ultime N volte)
LIBRARY_BACKUP_KEEP_REMOVED = 3
# Se i file dei libri mancanti o vuoti (rispetto al database) aumentano di più di
# questo numero dall'ultimo backup, il backup si ferma e chiede conferma
LIBRARY_BACKUP_MAX_NEW_MISSING = 2
# Spazio massimo della quarantena, come frazione della dimensione della libreria
LIBRARY_BACKUP_REMOVED_MAX_SHARE = 0.25
# Cartelle/file di Calibre che non servono nella copia (si ricreano da soli)
BACKUP_SKIP = {'.caltrash', 'full-text-search.db', 'full-text-search.db-wal',
               'full-text-search.db-shm', 'metadata.db-wal', 'metadata.db-shm',
               'metadata.db-journal'}
MAX_BACKUPS = 30
USER_AGENT = 'GestoreTagCalibre/1.1 (strumento personale per Calibre)'
# Funzione chiamata quando il server chiede di aspettare (impostata dall'interfaccia).
on_wait = None
# Impostato da «Interrompi» o dalla chiusura: ferma subito attese e tentativi di rete.
lookup_stop = threading.Event()


class LookupStopped(Exception):
    """La ricerca online è stata interrotta dall'utente."""


def _sleep(seconds):
    if lookup_stop.wait(max(0, seconds)):
        raise LookupStopped()


def user_agent():
    """Wikimedia chiede un contatto nello User-Agent: se l'utente ne ha messo uno
    in config.json (chiave "contatto") lo aggiungiamo, ottenendo limiti più larghi."""
    contact = load_json(CONFIG_FILE, {}).get('contatto', '').strip()
    return f'GestoreTagCalibre/1.1 ({contact})' if contact else USER_AGENT


def _wait(seconds, why):
    if on_wait:
        on_wait(f'{why}: attendo {int(seconds)} secondi…')
    _sleep(seconds)

# Nomi di nazione (in italiano) riconosciuti come "tag di nazione".
COUNTRIES = set('''
Afghanistan|Albania|Algeria|Andorra|Angola|Arabia Saudita|Argentina|Armenia|
Australia|Austria|Azerbaigian|Bahamas|Bahrein|Bangladesh|Barbados|Belgio|
Belize|Benin|Bielorussia|Bolivia|Bosnia ed Erzegovina|Botswana|Brasile|
Bulgaria|Burkina Faso|Burundi|Cambogia|Camerun|Canada|Capo Verde|Ciad|Cile|
Cina|Cipro|Colombia|Congo|Corea del Nord|Corea del Sud|Costa d'Avorio|
Costa Rica|Croazia|Cuba|Danimarca|Ecuador|Egitto|El Salvador|
Emirati Arabi Uniti|Eritrea|Estonia|Etiopia|Filippine|Finlandia|Francia|
Gabon|Galles|Georgia|Germania|Ghana|Giamaica|Giappone|Giordania|Grecia|
Guatemala|Guinea|Haiti|Honduras|India|Indonesia|Inghilterra|Iran|Iraq|
Irlanda|Irlanda del Nord|Islanda|Israele|Italia|Kazakistan|Kenya|Kosovo|
Kuwait|Laos|Lettonia|Libano|Liberia|Libia|Liechtenstein|Lituania|
Lussemburgo|Macedonia del Nord|Madagascar|Malaysia|Malesia|Mali|Malta|
Marocco|Messico|Moldavia|Monaco|Mongolia|Montenegro|Mozambico|Namibia|
Nepal|Nicaragua|Niger|Nigeria|Norvegia|Nuova Zelanda|Paesi Bassi|Pakistan|
Palestina|Panama|Paraguay|Perù|Polonia|Portogallo|Qatar|Regno Unito|
Repubblica Ceca|Repubblica Dominicana|Romania|Ruanda|Russia|San Marino|
Scozia|Senegal|Serbia|Singapore|Siria|Slovacchia|Slovenia|Somalia|Spagna|
Sri Lanka|Stati Uniti|Sudafrica|Sudan|Svezia|Svizzera|Taiwan|Tanzania|
Thailandia|Tunisia|Turchia|Ucraina|Uganda|Ungheria|Uruguay|Uzbekistan|
Venezuela|Vietnam|Yemen|Zambia|Zimbabwe
'''.replace('\n', '').split('|'))

# Nomi Wikidata (storici o lunghi) -> nome usato nei tag.
COUNTRY_ALIASES = {
    "Stati Uniti d'America": 'Stati Uniti',
    'Regno Unito di Gran Bretagna e Irlanda del Nord': 'Regno Unito',
    'Regno Unito di Gran Bretagna e Irlanda': 'Regno Unito',
    'Regno di Gran Bretagna': 'Regno Unito',
    "Regno d'Inghilterra": 'Inghilterra',
    'Regno di Scozia': 'Scozia',
    "Regno d'Italia": 'Italia',
    'Regno di Sardegna': 'Italia',
    'Unione Sovietica': 'Russia',
    'Impero russo': 'Russia',
    'Repubblica Socialista Federativa Sovietica Russa': 'Russia',
    'Germania Ovest': 'Germania',
    'Germania Est': 'Germania',
    'Repubblica di Weimar': 'Germania',
    'Germania nazista': 'Germania',
    'Impero tedesco': 'Germania',
    'Repubblica Federale di Germania': 'Germania',
    'Repubblica Democratica Tedesca': 'Germania',
    "Repubblica d'Irlanda": 'Irlanda',
    'Stato Libero d\'Irlanda': 'Irlanda',
    'Repubblica Popolare Cinese': 'Cina',
    'Repubblica di Cina': 'Taiwan',
    'Impero austro-ungarico': 'Austria',
    'Austria-Ungheria': 'Austria',
    'Cecoslovacchia': 'Repubblica Ceca',
    'Cechia': 'Repubblica Ceca',
    'Jugoslavia': 'Serbia',
    'Regno dei Paesi Bassi': 'Paesi Bassi',
    'Olanda': 'Paesi Bassi',
    'Regno di Svezia': 'Svezia',
    'Regno di Norvegia': 'Norvegia',
    'Regno di Danimarca': 'Danimarca',
    'Regno di Spagna': 'Spagna',
    'Spagna franchista': 'Spagna',
    'Seconda Repubblica spagnola': 'Spagna',
    'Impero ottomano': 'Turchia',
    'Impero giapponese': 'Giappone',
    'Unione Sudafricana': 'Sudafrica',
    'Repubblica del Sudafrica': 'Sudafrica',
    'Raj britannico': 'India',
    'Dominion della Nuova Zelanda': 'Nuova Zelanda',
    'Dominion del Canada': 'Canada',
}

# Occupazioni Wikidata legate alla scrittura (per scegliere la persona giusta).
WRITER_OCCUPATIONS = {
    'Q36180', 'Q6625963', 'Q49757', 'Q482980', 'Q1930187', 'Q4853732',
    'Q28389', 'Q18844224', 'Q214917', 'Q11774202', 'Q3579035', 'Q1607826',
    'Q15949613', 'Q12144794', 'Q18939491', 'Q333634', 'Q1622272', 'Q201788',
    'Q4964182', 'Q15980158', 'Q23116131', 'Q1371925', 'Q37226', 'Q16533',
}
WRITER_WORDS = ('scritt', 'romanz', 'giornalist', 'poet', 'saggist', 'autore',
                'autrice', 'writer', 'author', 'novelist', 'journalist', 'poet')


# ---------------------------------------------------------------- utilità

# File JSON trovati illeggibili: messi da parte una volta sola, avviso mostrato dalla finestra
_broken_json = {}            # percorso -> copia «.rovinato-…»
_broken_json_lock = threading.Lock()
broken_json_unreported = []


def load_json(path, default):
    try:
        with open(path, encoding='utf-8') as f:
            return json.load(f)
    except FileNotFoundError:
        return default
    except (OSError, ValueError):
        # file presente ma illeggibile: lo copio da parte prima che venga
        # sovrascritto, così il contenuto si può ancora recuperare
        mine = any(os.path.realpath(path).startswith(os.path.realpath(d) + os.sep)
                   for d in (CONFIG_DIR, DATA_DIR, LIBRARY_BACKUP_DIR))
        if not mine:                 # file di altri programmi (es. Calibre): non li tocco
            return default
        with _broken_json_lock:
            if path not in _broken_json and os.path.exists(path):
                keep = f"{path}.rovinato-{datetime.now():%Y%m%d-%H%M%S}"
                try:
                    shutil.copy2(path, keep)
                except OSError:
                    keep = ''
                _broken_json[path] = keep
                broken_json_unreported.append((path, keep))
        return default


def save_json(path, data):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    # file temporaneo unico: due thread che salvano insieme non si pestano i piedi
    fd, tmp = tempfile.mkstemp(dir=os.path.dirname(path),
                               prefix=os.path.basename(path) + '.', suffix='.tmp')
    try:
        with os.fdopen(fd, 'w', encoding='utf-8') as f:
            json.dump(data, f, ensure_ascii=False, indent=1)
        os.replace(tmp, path)
    except BaseException:
        if os.path.exists(tmp):
            os.remove(tmp)
        raise


def calibre_library_from_prefs():
    prefs = load_json(os.path.expanduser('~/.config/calibre/global.py.json'), {})
    return prefs.get('library_path') or ''


def calibre_gui_running():
    """True se l'interfaccia di Calibre (non questa app) è aperta."""
    me = os.getpid()
    for pid in os.listdir('/proc'):
        if not pid.isdigit() or int(pid) == me:
            continue
        try:
            with open(f'/proc/{pid}/cmdline', 'rb') as f:
                argv = f.read().split(b'\0')
        except OSError:
            continue
        args = [os.path.basename(x.decode(errors='replace')) for x in argv if x]
        if not args:
            continue
        if args[0] == 'calibre':
            return True
        # Calibre installato con apt: «/usr/bin/python3 /usr/bin/calibre»
        if args[0].startswith('python'):
            rest = [x for x in args[1:] if not x.startswith('-')]
            if rest and rest[0] == 'calibre':
                return True
    return False


# ---------------------------------------------------------------- Insync

def insync_available():
    return shutil.which('insync') is not None


def insync_state():
    """'PAUSED', 'SYNCED', 'SYNCING', … oppure None se Insync non risponde."""
    try:
        out = subprocess.run(['insync', 'status'], capture_output=True, text=True,
                             timeout=8).stdout
    except (OSError, subprocess.SubprocessError):
        return None
    m = re.search(r'Sync status:\s*(\S+)', out)
    return m.group(1).upper() if m else None


def insync_command(cmd):
    """cmd = 'pause' o 'resume'. True se il comando è andato a buon fine."""
    try:
        return subprocess.run(['insync', cmd], capture_output=True,
                              timeout=8).returncode == 0
    except (OSError, subprocess.SubprocessError):
        return False


def under_insync(path):
    """La libreria si trova dentro la cartella sincronizzata da Insync?"""
    root = os.path.realpath(os.path.expanduser('~/Insync'))
    return os.path.realpath(path or '').startswith(root + os.sep)


_SPECIAL_LETTERS = str.maketrans({'ø': 'o', 'Ø': 'o', 'æ': 'ae', 'Æ': 'ae', 'œ': 'oe',
                                  'Œ': 'oe', 'ß': 'ss', 'ð': 'd', 'Ð': 'd', 'đ': 'd',
                                  'Đ': 'd', 'ł': 'l', 'Ł': 'l', 'þ': 'th', 'Þ': 'th',
                                  'ı': 'i'})


def norm_key(name):
    s = unicodedata.normalize('NFKD', name.translate(_SPECIAL_LETTERS))
    s = ''.join(c for c in s if not unicodedata.combining(c)).lower()
    s = ''.join(c if c.isalnum() else ' ' for c in s)
    return ' '.join(sorted(s.split()))


def find_similar_groups(names, threshold=0.88):
    """names: {id: nome}. Restituisce gruppi (liste di id) di nomi simili."""
    keys = {i: norm_key(n) for i, n in names.items()}
    parent = {i: i for i in names}

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    def union(a, b):
        parent[find(a)] = find(b)

    by_key = {}
    for i, k in keys.items():
        by_key.setdefault(k, []).append(i)
    for ids in by_key.values():
        for other in ids[1:]:
            union(ids[0], other)
    items = sorted(by_key.items())
    for a in range(len(items)):
        ka, ida = items[a]
        sm = difflib.SequenceMatcher(None, ka)
        for b in range(a + 1, len(items)):
            kb, idb = items[b]
            if abs(len(ka) - len(kb)) > max(3, len(ka) // 4):
                continue
            sm.set_seq2(kb)
            if sm.real_quick_ratio() >= threshold and sm.quick_ratio() >= threshold \
                    and sm.ratio() >= threshold:
                union(ida[0], idb[0])
    groups = {}
    for i in names:
        groups.setdefault(find(i), []).append(i)
    return [sorted(g, key=lambda i: names[i].lower())
            for g in groups.values() if len(g) > 1]


# ---------------------------------------------------------------- libreria

# Campi dei libri che l'app modifica e sa annullare
BOOK_FIELDS = ('title', 'authors', 'tags', 'series', 'series_index', 'publisher', 'pubdate',
               'languages', 'comments')
# ordine di scrittura: la serie prima del suo numero
EDIT_ORDER = ('title', 'authors', 'series', 'series_index', 'tags', 'publisher', 'pubdate',
              'languages', 'comments')


def local_date(d):
    """(anno, mese, giorno) nell'ora locale: Calibre salva le date in UTC."""
    from calibre.utils.date import as_local_time
    d = as_local_time(d)
    return d.year, d.month, d.day


def make_date(y, m, d):
    """Mezzogiorno locale: resta lo stesso giorno in qualsiasi fuso orario."""
    from calibre.utils.date import local_tz
    return datetime(y, m, d, 12, 0, tzinfo=local_tz)


def date_known(d):
    """Calibre usa l'anno 101 per «data sconosciuta»."""
    return d is not None and getattr(d, 'year', 101) > 101


def field_to_json(field, value):
    if field in ('authors', 'tags', 'languages'):
        return list(value or ())
    if field == 'pubdate':
        return value.isoformat() if date_known(value) else None
    if field == 'series_index':
        return float(value or 1.0)
    return value or None


def field_from_json(field, value):
    if field in ('authors', 'tags', 'languages'):
        return tuple(value or ())
    if field == 'pubdate' and value:
        from calibre.utils.date import parse_date
        return parse_date(value)
    return value


class Library:
    def __init__(self, path):
        from calibre.library import db
        self.path = path
        self._legacy = db(path)
        self.cache = self._legacy.new_api

    def close(self):
        try:
            self._legacy.close()
        except Exception:
            pass

    def backup(self):
        os.makedirs(BACKUP_DIR, exist_ok=True)
        stamp = datetime.now().strftime('%Y%m%d-%H%M%S')
        dest = os.path.join(BACKUP_DIR, f'metadata-{stamp}.db')
        shutil.copy2(os.path.join(self.path, 'metadata.db'), dest)
        old = sorted(f for f in os.listdir(BACKUP_DIR) if f.startswith('metadata-'))
        for f in old[:-MAX_BACKUPS]:
            os.remove(os.path.join(BACKUP_DIR, f))
        return dest

    def items(self, field):
        names = self.cache.get_id_map(field)
        counts = self.cache.get_usage_count_by_id(field)
        return {i: (n, counts.get(i, 0)) for i, n in names.items()}

    def books_for(self, field, item_id):
        return self.cache.books_for_field(field, item_id)

    def book_label(self, book_id):
        title = self.cache.field_for('title', book_id)
        authors = ', '.join(self.cache.field_for('authors', book_id) or ())
        return f'{title} — {authors}'

    def author_sorts(self):
        data = self.cache.author_data()
        return {i: d.get('sort', '') for i, d in data.items()}

    def tags_of(self, book_id):
        return tuple(self.cache.field_for('tags', book_id) or ())

    def rename(self, field, mapping):
        self.cache.rename_items(field, mapping)

    def remove_tags(self, ids):
        return self.cache.remove_items('tags', ids)

    def set_author_sort(self, mapping):
        self.cache.set_sort_for_authors(mapping)

    def set_tags(self, changes):
        """changes: {id_libro: tupla di tag completa}"""
        if changes:
            self.cache.set_field('tags', changes)
        return len(changes)

    def snapshot(self):
        """Dati dei libri e ordinamenti degli autori: servono per poter annullare.
        I valori sono già in forma salvabile in JSON (vedi field_to_json)."""
        ids = self.cache.all_book_ids()
        snap = {f: {b: field_to_json(f, v) for b, v in self.cache.all_field_for(f, ids).items()}
                for f in BOOK_FIELDS}
        snap['sorts'] = {d['name']: d.get('sort', '') for d in self.cache.author_data().values()}
        return snap

    def book_details(self, book_id):
        """Dati per la scheda del libro (letti solo quando serve)."""
        c = self.cache
        get = lambda f: c.field_for(f, book_id)
        return {'title': get('title') or '', 'authors': tuple(get('authors') or ()),
                'tags': tuple(get('tags') or ()), 'series': get('series') or '',
                'series_index': get('series_index') or 1.0,
                'publisher': get('publisher') or '', 'pubdate': get('pubdate'),
                'languages': tuple(get('languages') or ()), 'comments': get('comments') or ''}

    def cover_data(self, book_id):
        try:
            return self.cache.cover(book_id)
        except Exception:
            return None

    def set_book(self, book_id, values):
        """values: {campo: valore nuovo} solo per i campi cambiati."""
        for f in EDIT_ORDER:
            if f in values:
                self.cache.set_field(f, {book_id: values[f]})

    def add_tags(self, book_to_new_tags):
        changes = {}
        for bid, new in book_to_new_tags.items():
            cur = self.tags_of(bid)
            low = {t.lower() for t in cur}
            add = [t for t in new if t.lower() not in low]
            if add:
                changes[bid] = cur + tuple(add)
        if changes:
            self.cache.set_field('tags', changes)
        return len(changes)


# ---------------------------------------------------------------- Wikidata

# Ritmo delle richieste: almeno BASE_INTERVAL secondi tra una e l'altra.
# Se un server chiede di rallentare l'intervallo raddoppia (fino a MAX_INTERVAL)
# e torna giù piano piano solo dopo molte richieste andate bene.
BASE_INTERVAL = 1.5
MAX_INTERVAL = 20.0
_pace = {'interval': BASE_INTERVAL, 'last': 0.0, 'ok': 0}


def _throttle():
    delay = _pace['last'] + _pace['interval'] - time.monotonic()
    if delay > 0:
        _sleep(delay)
    _pace['last'] = time.monotonic()


def _slow_down():
    _pace['interval'] = min(_pace['interval'] * 2, MAX_INTERVAL)
    _pace['ok'] = 0


def _went_well():
    _pace['ok'] += 1
    if _pace['ok'] >= 30 and _pace['interval'] > BASE_INTERVAL:
        _pace['interval'] = max(BASE_INTERVAL, _pace['interval'] / 1.5)
        _pace['ok'] = 0


def api_get(host, params):
    """Chiamata alle API MediaWiki (Wikidata o Wikipedia) con attese e tentativi."""
    params = dict(params, format='json', maxlag='5')
    url = f'https://{host}/w/api.php?' + urllib.parse.urlencode(params)
    req = urllib.request.Request(url, headers={'User-Agent': user_agent(),
                                               'Accept-Encoding': 'gzip'})
    attempts = 8
    for attempt in range(attempts):
        _throttle()
        try:
            with urllib.request.urlopen(req, timeout=20) as r:
                raw = r.read()
                if r.headers.get('Content-Encoding') == 'gzip':
                    raw = gzip.decompress(raw)
                data = json.loads(raw.decode('utf-8'))
            err = data.get('error')
            if err:
                code = err.get('code', '')
                if code in ('maxlag', 'ratelimited', 'cirrussearch-too-busy-error') \
                        and attempt < attempts - 1:
                    _slow_down()
                    _wait(10 * (attempt + 1), f'{host} è occupato')
                    continue
                raise RuntimeError(f"{host}: {err.get('info', code)}")
            _went_well()
            return data
        except urllib.error.HTTPError as e:
            if attempt == attempts - 1 or e.code not in (429, 500, 502, 503, 504):
                raise
            try:
                wait = int(e.headers.get('Retry-After', ''))
            except ValueError:
                wait = 0
            _slow_down()
            _wait(max(wait, 15 * (attempt + 1)), f'{host} chiede di rallentare')
        except OSError:
            if attempt == attempts - 1:
                raise
            _sleep(3 * (attempt + 1))
    raise RuntimeError(f'{host} non risponde')


def wd_get(params):
    return api_get('www.wikidata.org', params)


def claim_ids(entity, prop):
    out = []
    claims = entity.get('claims', {}).get(prop, [])
    preferred = [c for c in claims if c.get('rank') == 'preferred']
    for c in preferred or claims:
        if c.get('rank') == 'deprecated':
            continue
        v = c.get('mainsnak', {}).get('datavalue', {}).get('value')
        if isinstance(v, dict) and 'id' in v:
            out.append(v['id'])
    return out


def lang_value(d, key):
    vals = d.get(key, {})
    for lang in ('it', 'en'):
        if lang in vals:
            return vals[lang]['value']
    return ''


_country_label_cache = {}   # salvato su disco: le nazioni sono sempre le stesse


def country_labels(qids):
    missing = [q for q in qids if q not in _country_label_cache]
    for i in range(0, len(missing), 50):
        data = wd_get({'action': 'wbgetentities', 'ids': '|'.join(missing[i:i + 50]),
                       'props': 'labels', 'languages': 'it|en'})
        for q, e in data.get('entities', {}).items():
            _country_label_cache[q] = lang_value(e, 'labels') or q
    return [_country_label_cache.get(q, q) for q in qids]


def normalize_country(label):
    return COUNTRY_ALIASES.get(label, label)


def same_person_name(author, entity):
    """Il nome dell'autore corrisponde all'etichetta della persona trovata?"""
    want = set(norm_key(author).split())
    if not want:
        return False
    for lab in entity.get('labels', {}).values():
        have = set(norm_key(lab['value']).split())
        if len(want & have) >= min(2, len(want)):
            return True
    return False


def best_person(qids, author=None):
    """Tra gli elementi Wikidata dati sceglie la persona più probabile.
    Restituisce (entità, punteggio) oppure (None, -1)."""
    if not qids:
        return None, -1
    data = wd_get({'action': 'wbgetentities', 'ids': '|'.join(qids[:50]),
                   'props': 'claims|descriptions|labels', 'languages': 'it|en'})
    best, best_score = None, -1
    for rank, qid in enumerate(qids):
        e = data.get('entities', {}).get(qid)
        if not e or 'Q5' not in claim_ids(e, 'P31'):
            continue
        if author and not same_person_name(author, e):
            continue
        score = 0
        if WRITER_OCCUPATIONS & set(claim_ids(e, 'P106')):
            score += 3
        desc = lang_value(e, 'descriptions').lower()
        if any(w in desc for w in WRITER_WORDS):
            score += 2
        if claim_ids(e, 'P27'):
            score += 1
        score -= rank * 0.1
        if score > best_score:
            best, best_score = e, score
    return best, best_score


def make_info(entity, score, source):
    countries = []
    for lab in country_labels(claim_ids(entity, 'P27')):
        c = normalize_country(lab)
        if c not in countries:
            countries.append(c)
    return {'found': True, 'v': 2, 'qid': entity['id'], 'source': source,
            'label': lang_value(entity, 'labels'),
            'desc': lang_value(entity, 'descriptions'), 'countries': countries,
            'writer': score >= 3}


def wikipedia_qids(lang, query, limit=4):
    """Cerca su Wikipedia e restituisce gli elementi Wikidata delle pagine
    trovate (una sola richiesta: ricerca + collegamento a Wikidata)."""
    res = api_get(f'{lang}.wikipedia.org', {
        'action': 'query', 'generator': 'search', 'gsrsearch': query,
        'gsrlimit': str(limit), 'gsrnamespace': '0',
        'prop': 'pageprops', 'ppprop': 'wikibase_item', 'redirects': '1'})
    pages = sorted(res.get('query', {}).get('pages', {}).values(),
                   key=lambda p: p.get('index', 99))
    out = []
    for p in pages:
        q = p.get('pageprops', {}).get('wikibase_item')
        if q and q not in out:
            out.append(q)
    return out


def short_title(title):
    """Titolo del libro accorciato per la ricerca (senza sottotitolo)."""
    t = title.split(':')[0].split(' - ')[0].strip()
    return ' '.join(t.split()[:6])


def is_good(info):
    return info.get('found') and info.get('writer') and info.get('countries')


def lookup_author(name, titles=()):
    """Cerca la nazionalità dell'autore: prima Wikidata per nome, poi
    Wikipedia (italiana e inglese) per nome + titolo di un suo libro."""
    fallback = {'found': False, 'v': 2}
    tried = set()

    res = wd_get({'action': 'wbsearchentities', 'search': name, 'language': 'it',
                  'uselang': 'it', 'type': 'item', 'limit': '7'})
    ids = [r['id'] for r in res.get('search', [])]
    tried.update(ids)
    e, score = best_person(ids)
    if e is not None:
        info = make_info(e, score, 'Wikidata')
        if is_good(info):
            return info
        fallback = info

    titles = [short_title(t) for t in titles if t and t.strip()][:2]
    queries = [('it', f'{name} {t}') for t in titles[:1]]
    queries.append(('it', f'{name} scrittore'))
    queries.append(('en', f'{name} writer'))
    for lang, q in queries:
        qids = [x for x in wikipedia_qids(lang, q) if x not in tried]
        tried.update(qids)
        e, score = best_person(qids, author=name)
        if e is None:
            continue
        info = make_info(e, score, f'Wikipedia {lang}')
        if is_good(info):
            return info
        if not fallback.get('found') or (info['countries'] and not fallback.get('countries')):
            fallback = info
    return fallback


def needs_lookup(info):
    """Va (ri)cercato? I risultati vecchi senza nazione si riprovano con Wikipedia."""
    if info is None:
        return True
    return info.get('v', 1) < 2 and not is_good(info)


# ---------------------------------------------------------------- copia della libreria

def _same_path(a, b):
    return os.path.realpath(a) == os.path.realpath(b)


def inside_backup_dir(lib_path):
    """La «libreria» è in realtà una delle copie di backup?"""
    root = os.path.realpath(LIBRARY_BACKUP_DIR)
    p = os.path.realpath(lib_path)
    return p == root or p.startswith(root + os.sep)


def library_backup_dest(lib_path):
    """Cartella della copia: il nome della libreria, oppure nome + codice breve se
    quella cartella contiene già la copia di un'altra libreria con lo stesso nome."""
    name = os.path.basename(os.path.normpath(lib_path))
    dest = os.path.join(LIBRARY_BACKUP_DIR, name)
    owner = load_json(os.path.join(dest, 'ultimo-backup.json'), {}).get('libreria')
    if owner and not _same_path(owner, lib_path):
        code = hashlib.sha1(os.path.realpath(lib_path).encode()).hexdigest()[:6]
        dest = os.path.join(LIBRARY_BACKUP_DIR, f'{name}-{code}')
    return dest


def library_backup_info(lib_path):
    return load_json(os.path.join(library_backup_dest(lib_path), 'ultimo-backup.json'), {})


def library_backup_due(lib_path):
    last = library_backup_info(lib_path).get('quando')
    if not last:
        return True
    try:
        return (datetime.now() - datetime.fromisoformat(last)).days >= LIBRARY_BACKUP_DAYS
    except ValueError:
        return True


def _source_files(src):
    out = {}
    for root, dirs, files in os.walk(src):
        dirs[:] = [d for d in dirs if d not in BACKUP_SKIP]
        for f in files:
            if f in BACKUP_SKIP:
                continue
            full = os.path.join(root, f)
            out[os.path.relpath(full, src)] = full
    return out


class LibraryBackupWorker(QThread):
    """Copia la libreria in LIBRARY_BACKUP_DIR aggiornando la copia precedente:
    copia solo i file nuovi o cambiati e toglie quelli che non ci sono più.
    Se la libreria sembra danneggiata o quasi vuota non tocca la copia buona."""
    progress = pyqtSignal(int, int)
    done = pyqtSignal(bool, str)

    def __init__(self, src, force=False):
        super().__init__()
        self.src = src
        self.dest = library_backup_dest(src)
        self.force = force          # ignora i controlli «troppi libri/file in meno»
        self.too_few = False        # True se serve la conferma dell'utente
        self.question = ''          # domanda da fare all'utente in quel caso
        self._stop = False

    def stop(self):
        self._stop = True

    def run(self):
        try:
            self.done.emit(*self._run())
        except Exception as e:
            self.done.emit(False, f'Backup non riuscito: {e}')

    def _check_db(self, path):
        con = sqlite3.connect(f'file:{path}?mode=ro', uri=True)
        try:
            ok = con.execute('PRAGMA quick_check').fetchone()[0] == 'ok'
            books = con.execute('SELECT COUNT(*) FROM books').fetchone()[0]
        except sqlite3.DatabaseError:
            return False, 0
        finally:
            con.close()
        return ok, books

    def _missing_book_files(self, src_db):
        """File dei libri elencati nel database ma assenti o vuoti sul disco: è il segno
        che la sincronizzazione ha perso dei file (rinominare autori non lo cambia,
        perché il database ha già i percorsi nuovi)."""
        con = sqlite3.connect(f'file:{src_db}?mode=ro', uri=True)
        try:
            rows = con.execute('SELECT b.path, d.name, d.format FROM data d '
                               'JOIN books b ON b.id = d.book').fetchall()
        finally:
            con.close()
        bad = []
        for path, name, fmt in rows:
            f = os.path.join(self.src, path, f'{name}.{fmt.lower()}')
            try:
                if os.path.getsize(f) == 0:
                    bad.append(f)
            except OSError:
                bad.append(f)
        return bad

    def _run(self):
        if inside_backup_dir(self.src):
            return False, ('Backup non fatto: la libreria aperta è una copia di backup. '
                           'Apri la libreria vera con Strumenti ▸ Cambia libreria….')
        src_db = os.path.join(self.src, 'metadata.db')
        if not os.path.exists(src_db):
            return False, 'Backup non fatto: metadata.db non trovato nella libreria.'
        ok, books = self._check_db(src_db)
        if not ok:
            return False, ('Backup non fatto: il database della libreria sembra danneggiato. '
                           'La copia precedente è stata lasciata com\'era.')
        prev = load_json(os.path.join(self.dest, 'ultimo-backup.json'), {})
        prev_books = prev.get('libri')
        old_db = os.path.join(self.dest, 'metadata.db')
        if not prev_books and os.path.exists(old_db):
            prev_books = self._check_db(old_db)[1]   # manca il riepilogo: leggo la copia
        if not self.force and prev_books and books < prev_books * 0.8:
            self.too_few = True
            self.question = ('Hai tolto tu quei libri e vuoi aggiornare comunque la copia? '
                             f'I file tolti finiranno nella cartella «{self.removed_root()}».')
            return False, (f'Backup non fatto: la libreria ora ha {books} libri, la copia '
                           f"ne ha {prev_books}. Se non li hai tolti tu, controlla la "
                           'libreria su Drive: la copia buona è stata lasciata com\'era.')
        missing = self._missing_book_files(src_db)
        allowed = prev.get('file_libri_mancanti', 0) + LIBRARY_BACKUP_MAX_NEW_MISSING
        if not self.force and len(missing) > allowed:
            self.too_few = True
            self.question = ('Hai tolto tu quei file e vuoi aggiornare comunque la copia? '
                             'I file vecchi non vengono cancellati: finiscono nella cartella '
                             f'«{self.removed_root()}».')
            example = os.path.relpath(missing[0], self.src)
            return False, (f'Backup non fatto: {len(missing)} file di libri elencati in '
                           'Calibre mancano dalla cartella o sono vuoti (per esempio '
                           f'«{example}»). Può essere un problema della sincronizzazione '
                           'con Drive: la copia buona è stata lasciata com\'era.')
        os.makedirs(self.dest, exist_ok=True)
        files = _source_files(self.src)
        files.pop('metadata.db', None)
        old = {os.path.relpath(os.path.join(r, f), self.dest)
               for r, _, fs in os.walk(self.dest) for f in fs}
        old -= {'metadata.db', 'metadata.db.precedente', 'ultimo-backup.json'}
        # 1) piano: file nuovi, cambiati (la copia verrebbe sostituita) e tolti
        plan, changed, skipped = [], 0, 0
        for rel, full in sorted(files.items()):
            try:
                st = os.stat(full)
            except FileNotFoundError:   # sparito nel frattempo (es. autore rinominato)
                skipped += 1
                continue
            target = os.path.join(self.dest, rel)
            try:
                tst = os.stat(target)
                exists = True
                same = tst.st_size == st.st_size and int(tst.st_mtime) == int(st.st_mtime)
            except OSError:
                exists = same = False
            changed += exists and not same
            plan.append((rel, full, st.st_size, exists, same))
        gone = sorted(old - set(files))
        # 2) esecuzione: i file vecchi vanno in quarantena, non vengono cancellati
        quarantine = os.path.join(self.removed_root(), datetime.now().strftime('%Y%m%d-%H%M%S'))
        total, copied, moved, size = len(plan) + 1, 0, 0, 0
        for n, (rel, full, fsize, exists, same) in enumerate(plan, 1):
            if self._stop:
                return False, 'Backup interrotto: verrà completato la prossima volta.'
            size += fsize
            if not same:
                target = os.path.join(self.dest, rel)
                try:
                    os.makedirs(os.path.dirname(target), exist_ok=True)
                    shutil.copy2(full, target + '.tmp')
                    if exists:
                        self._to_quarantine(target, quarantine, rel)
                        moved += 1
                    os.replace(target + '.tmp', target)
                    copied += 1
                except FileNotFoundError:
                    skipped += 1
                    if os.path.exists(target + '.tmp'):
                        os.remove(target + '.tmp')
            if n % 50 == 0:
                self.progress.emit(n, total)
        for rel in gone:
            self._to_quarantine(os.path.join(self.dest, rel), quarantine, rel)
            moved += 1
        for root, dirs, fs in os.walk(self.dest, topdown=False):
            if root != self.dest and not os.listdir(root):
                os.rmdir(root)
        self._prune_quarantine(size_hint=sum(p[2] for p in plan))
        # database: copia coerente con l'API di sqlite; tengo anche la versione precedente
        db = os.path.join(self.dest, 'metadata.db')
        if os.path.exists(db):
            os.replace(db, db + '.precedente')
        s_con = sqlite3.connect(f'file:{src_db}?mode=ro', uri=True)
        d_con = sqlite3.connect(db + '.tmp')
        try:
            s_con.backup(d_con)
        finally:
            d_con.close()
            s_con.close()
        os.replace(db + '.tmp', db)
        size += os.path.getsize(db)
        self.progress.emit(total, total)
        save_json(os.path.join(self.dest, 'ultimo-backup.json'), {
            'quando': datetime.now().isoformat(timespec='seconds'), 'libreria': self.src,
            'libri': books, 'file': total, 'byte': size,
            'file_libri_mancanti': len(missing)})
        human = (f'{size / 1024 ** 3:.1f} GB' if size >= 1024 ** 3
                 else f'{size / 1024 ** 2:.0f} MB')
        msg = (f'Backup della libreria completato: {books} libri, {human} '
               f'({copied} file copiati, {len(gone)} tolti')
        if moved:
            msg += f'; versioni vecchie conservate in «{os.path.basename(self.removed_root())}»'
        if skipped:
            msg += f'; {skipped} saltati perché spostati durante la copia'
        return True, msg + ').'

    def removed_root(self):
        """Quarantena dei file tolti o sostituiti, accanto alla copia (non dentro)."""
        return self.dest + '.rimossi'

    def _to_quarantine(self, path, quarantine, rel):
        dst = os.path.join(quarantine, rel)
        try:
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            os.replace(path, dst)
        except FileNotFoundError:
            pass

    def _prune_quarantine(self, size_hint=0):
        """Tiene le ultime LIBRARY_BACKUP_KEEP_REMOVED volte, ma senza superare una
        quota della dimensione della libreria (toglie prima le più vecchie)."""
        root = self.removed_root()
        try:
            runs = sorted(d for d in os.listdir(root)
                          if os.path.isdir(os.path.join(root, d)))
        except FileNotFoundError:
            return

        def du(path):
            return sum(os.path.getsize(os.path.join(r, f))
                       for r, _, fs in os.walk(path) for f in fs)
        for d in runs[:-LIBRARY_BACKUP_KEEP_REMOVED]:
            shutil.rmtree(os.path.join(root, d), ignore_errors=True)
        runs = runs[-LIBRARY_BACKUP_KEEP_REMOVED:]
        cap = size_hint * LIBRARY_BACKUP_REMOVED_MAX_SHARE
        if size_hint:
            sizes = {d: du(os.path.join(root, d)) for d in runs}
            while len(runs) > 1 and sum(sizes[d] for d in runs) > cap:
                shutil.rmtree(os.path.join(root, runs.pop(0)), ignore_errors=True)


class LookupWorker(QThread):
    progress = pyqtSignal(int, int)
    result = pyqtSignal(int, dict)
    failed = pyqtSignal(str)
    waiting = pyqtSignal(str)

    def __init__(self, authors, cache):
        super().__init__()
        self.authors = authors   # lista di (id, nome, titoli)
        self.cache = cache
        self._stop = False

    def stop(self):
        self._stop = True
        lookup_stop.set()

    def run(self):
        global on_wait
        lookup_stop.clear()
        on_wait = self.waiting.emit
        try:
            self._run()
        finally:
            on_wait = None

    def _run(self):
        _country_label_cache.update(load_json(COUNTRY_LABELS_FILE, {}))
        try:
            self._lookup_all()
        finally:
            save_json(COUNTRY_LABELS_FILE, _country_label_cache)

    def _lookup_all(self):
        total = len(self.authors)
        for n, (aid, name, titles) in enumerate(self.authors, 1):
            if self._stop:
                break
            info = self.cache.get(name)
            if needs_lookup(info):
                try:
                    info = lookup_author(name, titles)
                except LookupStopped:
                    break           # interrotta: nessun risultato (né falso «non trovato»)
                except Exception as e:
                    self.failed.emit(f'{name}: {e}')
                    info = None
                if info is not None:
                    self.cache[name] = info
                    if n % 20 == 0:
                        save_json(WIKIDATA_CACHE, self.cache)
            if info is not None:
                self.result.emit(aid, info)
            self.progress.emit(n, total)
        save_json(WIKIDATA_CACHE, self.cache)


# ---------------------------------------------------------------- pulizia autori

# Nomi propri comuni (senza accenti, minuscoli): servono a capire se un nome
# è scritto «Cognome Nome» invece di «Nome Cognome».
GIVEN_NAMES = set('''
adele adriana adriano agnese agostino alberto alba alessandra alessandro alessia
alex alfredo alice alicia alison amanda amelie amy ana andrea andrew angela angelo
anita anna anne annie antonella antonio arianna arthur barbara beatrice benedetta
benjamin bernard bianca bill bjorn brian bruno camilla carla carlo carlos carmen
carol caroline caterina catherine cecilia charles charlotte chiara chris christian
christine christopher cinzia clara claudia claudio clive cristina daniel daniela
daniele dario david davide deborah denis diana diego dominique donato donna
dorothy douglas edoardo edward elena eleonora elisa elisabetta elizabeth ella ellen
emanuele emily emma enrico enzo eric erica erika ernest ernesto eugenio eva fabio
fabrizio federica federico felice filippo fiona flavia francesca francesco franco
frank fred gabriele gabriella george georges gerard giacomo gianluca gianni giorgia
giorgio giovanna giovanni giulia giuliano giulio giuseppe grace graham greta guido
gunnar hans harry helen henning henri henry hugh ian ilaria irene isabel isabella
jack jacques james jan jane janet jean jeff jeffery jennifer jessica jo joan joe
johan john jonathan jorge jose joseph juan julia julian julie karen karin kate
katherine kathy ken kevin lars laura lauren lea leonardo lisa lorenzo louis luca
lucia luciano lucinda lucy luigi luis maria marina mario mark marco margaret
margherita maria mariano marta martin martina mary massimo matteo mattia maurizio
mauro max michael michela michele michel monica nadia natalia neil nicola nicolas
nicole nora oliver olivia orhan oscar paola paolo patricia patrick paul paula peter
philip philippe pier pierre piero pietro rachel raffaele raymond rebecca riccardo
richard rita robert roberta roberto rosa rosella rossella ruth sabrina sally samuel
sandra sandro sara sarah sebastian serena sergio silvana silvia simon simona simone
sofia sophie stefania stefano stephen stieg susan suzanne teresa thomas tim tom
tommaso tracy umberto valentina valeria valerio vanessa veronica victor vincent
vincenzo virginia vittoria vittorio walter william yrsa
'''.split())
# Nomi propri che sono spesso anche cognomi: non bastano per dire che un nome è invertito.
AMBIGUOUS_NAMES = set('''
douglas james martin graham benjamin thomas henry george paul lewis howard scott grant
francis harris jackson morgan taylor wilson allen arthur bernard clark davis gordon
herbert lane lee marshall mitchell murray nelson owen russell simon stanley stewart
vincent walter wallace warren wayne wells
'''.split())
SKIP_AUTHORS = {'autori vari', 'aa vv', 'aavv', 'unknown', 'sconosciuto', 'anonimo',
                'various', 'vari'}
# Dopo la virgola non sono un nome proprio: «Kurt Vonnegut, Jr.» resta così
NAME_SUFFIXES = {'jr', 'sr', 'junior', 'senior', 'fils', 'pere', 'ii', 'iii', 'iv'}
TITLE_ABBR = {'jr.', 'sr.', 'st.', 'dr.', 'mr.', 'mrs.', 'ms.', 'prof.', 'sir.'}


def plain(word):
    s = unicodedata.normalize('NFKD', word)
    return ''.join(c for c in s if not unicodedata.combining(c)).lower().strip('.,')


def has_diacritics(name):
    return any(unicodedata.combining(c) for c in unicodedata.normalize('NFKD', name))


def smart_cap(word):
    def cap(p):
        if not p:
            return p
        if p.startswith('mc') and len(p) > 2:
            return 'Mc' + p[2].upper() + p[3:]
        return p[0].upper() + p[1:]
    return '-'.join("'".join(cap(x) for x in part.split("'")) for part in word.split('-'))


def clean_author_name(name, first_tokens=frozenset()):
    """Restituisce (nome corretto, [motivi], sicuro?).
    first_tokens: parole che nella libreria compaiono come primo nome di altri autori."""
    reasons, sure = [], True
    new = ' '.join(name.split())
    if new != name:
        reasons.append('spazi in più')
    if new.count(',') == 1:
        a, b = (x.strip() for x in new.split(','))
        if a and b and plain(b).rstrip('.') not in NAME_SUFFIXES:
            bw = b.split()
            if len(bw) > 1 and plain(bw[-1]).rstrip('.') in NAME_SUFFIXES:
                new = f'{" ".join(bw[:-1])} {a} {bw[-1]}'   # «Vonnegut, Kurt Jr.»
            else:
                new = f'{b} {a}'
            if len(a.split()) > 1 and len(b.split()) > 1:
                # «Stephen King, Peter Straub»: forse due autori, da controllare
                reasons.append('forse «Cognome, Nome» (o forse due autori)')
                sure = False
            else:
                reasons.append('scritto «Cognome, Nome»')
    stripped = new.strip(' ,;:._-')
    if new.endswith('.') and stripped.split() and \
            (stripped.split()[-1] + '.').lower() in TITLE_ABBR:
        stripped += '.'                                         # «Jr.» tiene il punto
    if stripped != new:
        new = stripped
        reasons.append('punteggiatura ai bordi')
    toks = []
    for t in new.split():
        if (len(t) > 2 and t.endswith('.') and t[:-1].isalpha()
                and t.lower() not in TITLE_ABBR):
            t = t[:-1]
            reasons.append(f'punto dopo «{t}»')
        toks.append(t)
    new = ' '.join(toks)
    fixed = re.sub(r'\b([A-Z])\.(?=[A-Z])', r'\1. ', new)            # M.J. -> M. J.
    words = fixed.split()
    for i, w in enumerate(words[:-1]):                                 # Otto B Kraus
        if len(w) == 1 and w.isalpha() and w.isupper():
            words[i] = w + '.'
    fixed = ' '.join(words)
    if fixed != new:
        new = fixed
        reasons.append('iniziali')
    letters = [c for c in new if c.isalpha()]
    if len(letters) > 3 and (all(c.isupper() for c in letters) or
                             all(c.islower() for c in letters)):
        new = ' '.join(smart_cap(w.lower()) for w in new.split())
        reasons.append('maiuscole/minuscole')
    words = new.split()
    if len(words) == 2:
        first, last = plain(words[0]), plain(words[1])
        if (last in GIVEN_NAMES and last not in AMBIGUOUS_NAMES
                and first not in GIVEN_NAMES and first not in first_tokens):
            new = f'{words[1]} {words[0]}'
            reasons.append('forse «Cognome Nome»')
            sure = False
    return new, reasons, sure


def name_order_score(name):
    w = name.split()
    if len(w) < 2:
        return 0
    return (plain(w[0]) in GIVEN_NAMES) - (plain(w[-1]) in GIVEN_NAMES)


def author_cleanup_proposals(authors):
    """authors: {id: (nome, libri)}. Restituisce una lista di proposte:
    dict(id, name, books, target, reasons, sure, merge_with)."""
    # Parole usate come nome proprio da almeno 2 autori nella libreria
    counts = {}
    for name, _ in authors.values():
        w = name.split()
        if len(w) >= 2:
            counts[plain(w[0])] = counts.get(plain(w[0]), 0) + 1
    first_tokens = frozenset(t for t, c in counts.items() if c >= 2)
    cleaned = {}
    for aid, (name, cnt) in authors.items():
        if norm_key(name) in SKIP_AUTHORS:
            cleaned[aid] = (name, [], True)
        else:
            cleaned[aid] = clean_author_name(name, first_tokens)
    # gruppi con lo stesso nome (ignorando accenti, maiuscole, ordine, punteggiatura)
    groups = {}
    for aid, (new, _, _) in cleaned.items():
        groups.setdefault(norm_key(new), []).append(aid)

    def best_of(ids):
        return max(ids, key=lambda i: (name_order_score(cleaned[i][0]),
                                       has_diacritics(cleaned[i][0]),
                                       authors[i][1], -len(cleaned[i][0])))

    target = {aid: cleaned[aid][0] for aid in authors}
    extra = {aid: [] for aid in authors}
    sure = {aid: cleaned[aid][2] for aid in authors}
    for ids in groups.values():
        if len(ids) > 1:
            b = best_of(ids)
            for i in ids:
                if i != b:
                    target[i] = cleaned[b][0]
                    extra[i].append('doppione')
                    sure[i] = True
            target[b] = cleaned[b][0]
    # nomi solo simili (es. una lettera diversa): proposti ma da controllare
    done = {i for ids in groups.values() if len(ids) > 1 for i in ids}
    reps = {ids[0]: target[ids[0]] for ids in groups.values()}
    for g in find_similar_groups(reps, threshold=0.9):
        if all(i in done for i in g):
            continue
        b = max(g, key=lambda i: (has_diacritics(target[i]), authors[i][1]))
        for i in g:
            if i != b and target[i] != target[b]:
                target[i] = target[b]
                extra[i].append('nome simile')
                sure[i] = False
    by_name = {n.lower(): (aid, n) for aid, (n, c) in authors.items()}
    out = []
    for aid, (name, cnt) in authors.items():
        if target[aid] == name:
            continue
        other = by_name.get(target[aid].lower())
        merge_with = other[1] if other and other[0] != aid else ''
        reasons = cleaned[aid][1] + extra[aid]
        if 'doppione' in reasons and 'forse «Cognome Nome»' in reasons:
            reasons = [x for x in reasons if x not in ('doppione', 'forse «Cognome Nome»')]
            reasons.insert(0, 'doppione con nome e cognome invertiti')
        out.append({'id': aid, 'name': name, 'books': cnt, 'target': target[aid],
                    'reasons': reasons, 'sure': sure[aid],
                    'merge_with': merge_with})
    return sorted(out, key=lambda p: (not p['sure'], p['name'].lower()))


# ---------------------------------------------------------------- traduzione tag inglesi

# Tag inglese (minuscolo) -> traduzioni possibili, in ordine di preferenza.
# Se una traduzione esiste già nella libreria viene scelta quella (i tag si uniscono).
# Stringa vuota = tag generico, proposto per l'eliminazione.
EN_TAGS = {
    'fiction': ['Narrativa', 'Romanzo'],
    'general': [''],
    'literary': ['Narrativa'],
    'literature': ['Letteratura', 'Narrativa'],
    'novel': ['Romanzo'], 'novels': ['Romanzo'],
    'short stories': ['Racconti'], 'short story': ['Racconti'],
    'short stories (single author)': ['Racconti'], 'anthologies': ['Antologie', 'Racconti'],
    'mystery': ['Giallo'], 'mystery & detective': ['Giallo', 'Poliziesco'],
    'detective': ['Poliziesco', 'Giallo'], 'detective and mystery stories': ['Giallo'],
    'crime': ['Poliziesco', 'Giallo'], 'police procedural': ['Poliziesco'],
    'true crime': ['Storie Vere', 'Cronaca Nera'], 'organized crime': ['Crimine Organizzato'],
    'thrillers': ['Thriller'], 'psychological': ['Thriller Psicologico', 'Psicologico'],
    'suspense': ['Suspence', 'Suspense'],
    'espionage': ['Spionaggio'], 'spy': ['Spionaggio'], 'spy stories': ['Spionaggio'],
    'historical': ['Storico'], 'historical fiction': ['Storico'], 'history': ['Storia'],
    'action & adventure': ['Avventura', 'Azione'], 'adventure': ['Avventura'],
    'action': ['Azione'],
    'science fiction': ['Fantascienza'], 'sci-fi': ['Fantascienza'],
    'paranormal': ['Paranormale'], 'supernatural': ['Soprannaturale', 'Paranormale'],
    'ghost stories': ['Storie di Fantasmi', 'Horror'],
    'love stories': ['Rosa'], 'romance': ['Rosa'], 'erotica': ['Narrativa Erotica'],
    'humor': ['Comico'], 'humorous': ['Comico'], 'comedy': ['Comico'],
    'classics': ['Classici'], 'classic': ['Classici'],
    'biography': ['Biografie'], 'biography & autobiography': ['Biografie'],
    'autobiography': ['Autobiografie', 'Biografie'], 'memoir': ['Memorie', 'Biografie'],
    'memoirs': ['Memorie', 'Biografie'],
    'juvenile fiction': ['Ragazzi'], 'young adult fiction': ['Ragazzi'],
    "children's stories": ['Ragazzi'], 'children': ['Ragazzi'],
    'coming of age': ['Romanzo di Formazione'], 'family life': ['Famiglia'],
    'family': ['Famiglia'], 'friendship': ['Amicizia'], 'women': ['Donne'],
    'contemporary women': ['Narrativa Femminile'], 'sagas': ['Saghe'],
    'war': ['Guerra'], 'war & military': ['Guerra'], 'military': ['Guerra'],
    'world war i': ['Prima Guerra Mondiale'], 'world war, 1914-1918': ['Prima Guerra Mondiale'],
    'world war ii': ['Seconda Guerra Mondiale'],
    'world war, 1939-1945': ['Seconda Guerra Mondiale'], 'holocaust': ['Olocausto'],
    'politics': ['Politica'], 'political': ['Politica'], 'political science': ['Scienze Politiche'],
    'social science': ['Sociologia', 'Scienze Sociali'], 'sociology': ['Sociologia'],
    'philosophy': ['Filosofia'], 'psychology': ['Psicologia'], 'religion': ['Religione'],
    'spirituality': ['Spiritualità'], 'prayer': ['Preghiera'], 'buddhism': ['Buddismo'],
    'meditation': ['Meditazione'], 'self-help': ['Crescita Personale'],
    'personal growth': ['Crescita Personale'], 'self-esteem': ['Autostima'],
    'personal finance': ['Finanza Personale'], 'business & economics': ['Economia'],
    'economics': ['Economia'], 'business': ['Economia'],
    'science': ['Scienza'], 'medical': ['Medicina'], 'medicine': ['Medicina'],
    'health & fitness': ['Salute'], 'health': ['Salute'],
    'nature': ['Natura'], 'animals': ['Animali'], 'environment': ['Ambiente'],
    'cooking': ['Cucina'], 'cookbooks': ['Cucina'], 'travel': ['Viaggi'],
    'sports & recreation': ['Sport'], 'music': ['Musica', 'Musicale'],
    'art': ['Arte'], 'poetry': ['Poesia'], 'drama': ['Teatro'],
    'essays': ['Saggio'], 'essay': ['Saggio'], 'nonfiction': ['Saggistica', 'Saggio'],
    'non-fiction': ['Saggistica', 'Saggio'], 'journalism': ['Giornalismo'],
    'current events': ['Attualità'], 'reference': ['Consultazione'],
    'language arts & disciplines': ['Linguistica'], 'literary criticism': ['Critica Letteraria'],
    'education': ['Istruzione'], 'computers': ['Informatica'],
    'mafia': ['Mafia'], 'dystopian': ['Distopia'], 'fairy tales': ['Fiabe'],
    'legends, myths, fables': ['Miti e Leggende'], 'mythology': ['Mitologia'],
    'adult': ['Adulti'], 'adults': ['Adulti'], 'culture': ['Cultura'],
}
# Parole inglesi usate normalmente anche in italiano: non vanno tradotte.
EN_LOANWORDS = {'thriller', 'fantasy', 'horror', 'noir', 'sport', 'reportage', 'pulp',
                'splatter', 'cyberpunk', 'steampunk', 'mafia', 'urania', 'suspence',
                'manga', 'fumetti', 'graphic novel', 'chick lit', 'new adult', 'young adult'}
EN_WORDS = {'the', 'of', 'and', 'stories', 'story', 'fiction', 'general', 'women', 'war',
            'life', 'world', 'history', 'love', 'books', 'book', 'novel', 'social',
            'personal', 'family', 'science', 'self', 'help', 'children', 'american',
            'british', 'english', 'literary', 'mystery', 'detective', 'crime'}


def english_tag_proposals(tags):
    """tags: {id: (nome, libri)}. Proposte di traduzione per i tag in inglese."""
    existing = {n.lower(): n for n, _ in tags.values()}
    out = []
    for tid, (name, cnt) in tags.items():
        key = ' '.join(name.lower().split())
        if key in EN_LOANWORDS:
            continue
        if key in EN_TAGS:
            choices = EN_TAGS[key]
            target = next((existing[c.lower()] for c in choices
                           if c and c.lower() in existing), choices[0])
            if target.lower() == key:
                continue
            note = ('tag generico: proposto da eliminare' if target == ''
                    else 'traduzione dal dizionario')
            out.append({'id': tid, 'name': name, 'books': cnt, 'target': target,
                        'note': note, 'sure': target != ''})
        elif re.fullmatch(r"[A-Za-z&',\- ]+", name) and \
                (set(key.replace('&', ' ').split()) & EN_WORDS):
            out.append({'id': tid, 'name': name, 'books': cnt, 'target': '',
                        'note': 'sembra inglese: scrivi tu la traduzione', 'sure': False})
    return sorted(out, key=lambda p: p['name'].lower())


class TranslateTagsDialog(QDialog):
    COL_CHECK, COL_NAME, COL_BOOKS, COL_TARGET, COL_EFFECT = range(5)

    def __init__(self, parent, tags):
        super().__init__(parent)
        self.setWindowTitle('Traduci i tag in inglese')
        self.resize(960, 520)
        self.tags = tags
        self.existing = {n.lower(): n for n, _ in tags.values()}
        self.props = english_tag_proposals(tags)
        self.generic = {r for r, p in enumerate(self.props) if p['sure'] and p['target'] == ''}
        self._filling = True
        lay = QVBoxLayout(self)
        intro = QLabel(
            'Tag in inglese trovati nella libreria, con la traduzione proposta: spunta quelli da '
            'tradurre. Se la traduzione è già un tuo tag, i due vengono uniti. Doppio clic su '
            '«Traduzione» per cambiarla. '
            'Lasciando la traduzione vuota, il tag spuntato viene eliminato dai libri.')
        intro.setObjectName('intro')
        intro.setWordWrap(True)
        lay.addWidget(intro)
        self.table = QTableWidget(len(self.props), 5)
        self.table.setHorizontalHeaderLabels(['Applica', 'Tag inglese', 'Libri', 'Traduzione',
                                              'Effetto'])
        self.table.verticalHeader().setVisible(False)
        self.table.setEditTriggers(QAbstractItemView.EditTrigger.DoubleClicked |
                                   QAbstractItemView.EditTrigger.EditKeyPressed)
        self.table.horizontalHeader().setSectionResizeMode(
            self.COL_EFFECT, QHeaderView.ResizeMode.Stretch)
        for col, wdt in ((self.COL_CHECK, 60), (self.COL_NAME, 200), (self.COL_BOOKS, 50),
                         (self.COL_TARGET, 220)):
            self.table.setColumnWidth(col, wdt)
        for r, p in enumerate(self.props):
            chk = QTableWidgetItem()
            chk.setFlags(Qt.ItemFlag.ItemIsUserCheckable | Qt.ItemFlag.ItemIsEnabled)
            chk.setCheckState(Qt.CheckState.Unchecked)   # le sceglie l'utente
            self.table.setItem(r, self.COL_CHECK, chk)
            self.table.setItem(r, self.COL_NAME, text_item(p['name'], data=p['id']))
            self.table.setItem(r, self.COL_BOOKS, num_item(p['books']))
            self.table.setItem(r, self.COL_TARGET, text_item(p['target'], editable=True))
            self.table.setItem(r, self.COL_EFFECT, text_item(''))
            self.update_effect(r)
        self.table.itemChanged.connect(self.on_changed)
        polish_tables(self)
        lay.addWidget(self.table, 1)
        self.empty = QLabel('Nessun tag in inglese trovato: la libreria è già tutta in italiano.')
        self.empty.setObjectName('status')
        self.empty.setVisible(not self.props)
        lay.addWidget(self.empty)
        bb = QDialogButtonBox()
        self.ok_btn = bb.addButton('Applica traduzioni', QDialogButtonBox.ButtonRole.AcceptRole)
        self.ok_btn.setObjectName('primary')
        self.ok_btn.setEnabled(bool(self.props))
        bb.addButton('Annulla', QDialogButtonBox.ButtonRole.RejectRole)
        bb.accepted.connect(self.accept)
        bb.rejected.connect(self.reject)
        lay.addWidget(bb)
        self._filling = False

    def accept(self):
        if not any(self.table.item(r, self.COL_CHECK).checkState() == Qt.CheckState.Checked
                   for r in range(self.table.rowCount())):
            QMessageBox.information(self, 'Traduci', 'Spunta almeno un tag da tradurre, '
                                    'oppure premi «Annulla».')
            return
        super().accept()

    def update_effect(self, r):
        name = self.table.item(r, self.COL_NAME).text()
        tgt = self.table.item(r, self.COL_TARGET).text().strip()
        other = self.existing.get(tgt.lower())
        if not tgt and r in self.generic:
            txt = 'elimina il tag dai libri (tag generico)'
        elif not tgt:
            txt = 'scrivi la traduzione (se resta vuota e spunti la riga, il tag viene eliminato)'
        elif tgt == name:
            txt = 'nessuna modifica'
        elif other and other != name:
            txt = f'unisce con il tag esistente «{other}»'
        else:
            txt = f'rinomina in «{tgt}»'
        it = self.table.item(r, self.COL_EFFECT)
        it.setText(txt)
        if r < len(self.props):
            it.setToolTip(self.props[r]['note'])

    def on_changed(self, item):
        if self._filling or item.column() != self.COL_TARGET:
            return
        self._filling = True
        self.update_effect(item.row())
        if item.text().strip():      # scrivere una traduzione spunta la riga; cancellarla no
            self.table.item(item.row(), self.COL_CHECK).setCheckState(Qt.CheckState.Checked)
        self._filling = False

    def result_plan(self):
        """(rinomine {id: nuovo nome}, id da eliminare)"""
        renames, deletes = {}, []
        for r in range(self.table.rowCount()):
            if self.table.item(r, self.COL_CHECK).checkState() != Qt.CheckState.Checked:
                continue
            tid = self.table.item(r, self.COL_NAME).data(Qt.ItemDataRole.UserRole)
            name = self.table.item(r, self.COL_NAME).text()
            tgt = self.table.item(r, self.COL_TARGET).text().strip()
            if not tgt:
                deletes.append(tid)
            elif tgt != name:
                renames[tid] = tgt
        return renames, deletes


# ---------------------------------------------------------------- interfaccia

def num_item(value):
    it = QTableWidgetItem()
    it.setData(Qt.ItemDataRole.DisplayRole, int(value))
    it.setFlags(it.flags() & ~Qt.ItemFlag.ItemIsEditable)
    return it


def text_item(text, editable=False, data=None):
    it = QTableWidgetItem(text)
    if not editable:
        it.setFlags(it.flags() & ~Qt.ItemFlag.ItemIsEditable)
    if data is not None:
        it.setData(Qt.ItemDataRole.UserRole, data)
    return it


class SimilarDialog(QDialog):
    """Mostra gruppi di nomi simili e permette di unirli."""

    def __init__(self, parent, title, groups, names):
        super().__init__(parent)
        self.setWindowTitle(title)
        self.resize(560, 520)
        self.merges = []   # lista di (ids, nome_finale)
        self.names = names
        lay = QVBoxLayout(self)
        lay.addWidget(QLabel(
            'Gruppi di nomi simili. Seleziona un gruppo e premi «Unisci gruppo».\n'
            'Le unioni vengono eseguite quando premi OK.'))
        self.tree = QTreeWidget()
        self.tree.setHeaderLabels(['Nome', 'Libri'])
        for g in groups:
            top = QTreeWidgetItem([f'{len(g)} nomi simili', ''])
            top.setData(0, Qt.ItemDataRole.UserRole, g)
            for i in g:
                n, c = names[i]
                QTreeWidgetItem(top, [n, str(c)])
            self.tree.addTopLevelItem(top)
            top.setExpanded(True)
        self.tree.header().setSectionResizeMode(0, QHeaderView.ResizeMode.Stretch)
        lay.addWidget(self.tree)
        self.planned = QLabel('Nessuna unione pianificata.')
        lay.addWidget(self.planned)
        row = QHBoxLayout()
        b = QPushButton('Unisci gruppo…')
        b.clicked.connect(self.merge_group)
        row.addWidget(b)
        row.addStretch()
        bb = QDialogButtonBox(QDialogButtonBox.StandardButton.Ok |
                              QDialogButtonBox.StandardButton.Cancel)
        bb.accepted.connect(self.accept)
        bb.rejected.connect(self.reject)
        row.addWidget(bb)
        lay.addLayout(row)

    def merge_group(self):
        it = self.tree.currentItem()
        if it is None:
            return
        if it.parent() is not None:
            it = it.parent()
        g = it.data(0, Qt.ItemDataRole.UserRole)
        if not g:
            return
        opts = sorted((self.names[i][0] for i in g),
                      key=lambda n: -max(c for nn, c in (self.names[i] for i in g) if nn == n))
        target, ok = QInputDialog.getItem(self, 'Unisci', 'Nome da tenere:', opts, 0, True)
        if ok and target.strip():
            self.merges.append((g, target.strip()))
            it.setText(0, f'→ unito in «{target.strip()}»')
            it.setData(0, Qt.ItemDataRole.UserRole, None)
            self.planned.setText(f'Unioni pianificate: {len(self.merges)}')

    def accept(self):
        it = self.tree.currentItem()
        if it is not None and it.parent() is not None:
            it = it.parent()
        pending = it is not None and it.data(0, Qt.ItemDataRole.UserRole)
        if pending and QMessageBox.question(
                self, 'Nomi simili', 'Hai selezionato un gruppo ma non l\'hai unito. '
                'Vuoi scegliere ora il nome da tenere?') == QMessageBox.StandardButton.Yes:
            self.merge_group()
        if not self.merges:
            QMessageBox.information(self, 'Nomi simili', 'Nessuna unione pianificata: '
                                    'seleziona un gruppo e premi «Unisci gruppo…».')
            return
        super().accept()


class ItemsTab(QWidget):
    """Scheda generica per tag o autori."""

    def __init__(self, win, field):
        super().__init__()
        self.win = win
        self.field = field
        self.data = {}
        self.sorts = {}
        is_auth = field == 'authors'
        lay = QVBoxLayout(self)
        top = QHBoxLayout()
        self.search = QLineEdit()
        self.search.setPlaceholderText('Cerca…')
        self.search.textChanged.connect(self.apply_filter)
        top.addWidget(self.search)
        self.unused_only = None
        if not is_auth:
            self.unused_only = QCheckBox('Solo inutilizzati')
            self.unused_only.toggled.connect(self.apply_filter)
            top.addWidget(self.unused_only)
        lay.addLayout(top)

        split = QSplitter()
        self.table = QTableWidget()
        cols = ['Autore', 'Ordinamento', 'Libri'] if is_auth else ['Tag', 'Libri']
        self.table.setColumnCount(len(cols))
        self.table.setHorizontalHeaderLabels(cols)
        self.table.setSelectionBehavior(QAbstractItemView.SelectionBehavior.SelectRows)
        self.table.setSelectionMode(QAbstractItemView.SelectionMode.ExtendedSelection)
        self.table.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
        self.table.verticalHeader().setVisible(False)
        self.table.horizontalHeader().setSectionResizeMode(0, QHeaderView.ResizeMode.Stretch)
        self.table.itemSelectionChanged.connect(self.show_books)
        self.table.doubleClicked.connect(lambda _: self.rename())
        split.addWidget(self.table)
        right = QWidget()
        rl = QVBoxLayout(right)
        rl.setContentsMargins(0, 0, 0, 0)
        self.books_label = QLabel('Libri')
        self.books_label.setObjectName('section')
        rl.addWidget(self.books_label)
        self.books = QListWidget()
        rl.addWidget(self.books)
        split.addWidget(right)
        split.setSizes([520, 420])
        lay.addWidget(split, 1)

        btns = QHBoxLayout()
        self.write_buttons = []

        def add(text, slot, write=True):
            b = QPushButton(text)
            b.clicked.connect(slot)
            btns.addWidget(b)
            if write:
                self.write_buttons.append(b)
            return b

        add('Rinomina…', self.rename)
        add('Unisci selezionati…', self.merge)
        if is_auth:
            add('Modifica ordinamento…', self.edit_sort)
        else:
            add('Elimina selezionati', self.delete).setObjectName('danger')
            add('Elimina inutilizzati', self.delete_unused).setObjectName('danger')
            add('Traduci tag inglesi…', self.translate)
        add('Trova nomi simili…', self.similar, write=False)
        btns.addStretch()
        self.count_label = QLabel()
        self.count_label.setObjectName('status')
        btns.addWidget(self.count_label)
        lay.addLayout(btns)

    # -- dati
    def reload(self):
        lib = self.win.lib
        self.data = lib.items(self.field) if lib else {}
        self.sorts = lib.author_sorts() if lib and self.field == 'authors' else {}
        t = self.table
        t.setSortingEnabled(False)
        t.setRowCount(len(self.data))
        for r, (i, (n, c)) in enumerate(sorted(self.data.items(), key=lambda x: x[1][0].lower())):
            t.setItem(r, 0, text_item(n, data=i))
            if self.field == 'authors':
                t.setItem(r, 1, text_item(self.sorts.get(i, '')))
                t.setItem(r, 2, num_item(c))
            else:
                t.setItem(r, 1, num_item(c))
        t.setSortingEnabled(True)
        self.apply_filter()
        self.show_books()

    def apply_filter(self):
        q = norm_key(self.search.text())
        unused = self.unused_only is not None and self.unused_only.isChecked()
        shown = 0
        cnt_col = self.table.columnCount() - 1
        for r in range(self.table.rowCount()):
            name = self.table.item(r, 0).text()
            hide = bool(q) and not all(w in norm_key(name) for w in q.split())
            if unused and int(self.table.item(r, cnt_col).data(Qt.ItemDataRole.DisplayRole)) > 0:
                hide = True
            self.table.setRowHidden(r, hide)
            shown += not hide
        self.count_label.setText(f'{shown} di {len(self.data)}')

    def selected_ids(self):
        # solo le righe visibili: quelle nascoste dalla ricerca non contano
        rows = sorted({i.row() for i in self.table.selectedIndexes()
                       if not self.table.isRowHidden(i.row())})
        return [self.table.item(r, 0).data(Qt.ItemDataRole.UserRole) for r in rows]

    def show_books(self):
        self.books.clear()
        ids = self.selected_ids()
        if not ids or not self.win.lib:
            self.books_label.setText('Libri (seleziona una voce)')
            return
        bids = set()
        for i in ids:
            bids |= self.win.lib.books_for(self.field, i)
        labels = sorted(self.win.lib.book_label(b) for b in bids)
        self.books.addItems(labels)
        self.books_label.setText(f'Libri: {len(labels)}')

    def affected_books(self, ids):
        bids = set()
        for i in ids:
            bids |= self.win.lib.books_for(self.field, i)
        return len(bids)

    # -- azioni
    def rename(self):
        ids = self.selected_ids()
        if len(ids) != 1:
            if len(ids) > 1:
                return self.merge()
            QMessageBox.information(self, 'Rinomina', 'Seleziona prima una voce della tabella.')
            return
        old = self.data[ids[0]][0]
        new, ok = QInputDialog.getText(self, 'Rinomina', f'Nuovo nome per «{old}»:', text=old)
        new = new.strip()
        if not ok or not new or new == old:
            return
        existing = [n for n, _ in self.data.values() if n.lower() == new.lower() and n != old]
        extra = f'\n«{existing[0]}» esiste già: le due voci verranno unite.' if existing else ''
        if self.win.confirm(f'Rinominare «{old}» in «{new}»?\n'
                            f'Libri modificati: {self.affected_books(ids)}{extra}'):
            self.win.write(lambda lib: lib.rename(self.field, {ids[0]: new}),
                           f'{self.kind()}: rinominato «{old}» in «{new}»')

    def merge(self):
        ids = self.selected_ids()
        if len(ids) < 2:
            QMessageBox.information(self, 'Unisci', 'Seleziona almeno due voci (Ctrl+clic).')
            return
        names = sorted((self.data[i][0] for i in ids), key=lambda n: -max(
            c for nn, c in (self.data[i] for i in ids) if nn == n))
        target, ok = QInputDialog.getItem(self, 'Unisci', 'Nome finale:', names, 0, True)
        target = target.strip()
        if not ok or not target:
            return
        mapping = {i: target for i in ids if self.data[i][0] != target}
        if self.win.confirm(f'Unire {len(ids)} voci in «{target}»?\n'
                            f'Libri modificati: {self.affected_books(ids)}'):
            self.win.write(lambda lib: lib.rename(self.field, mapping),
                           f'{self.kind()}: uniti {len(ids)} in «{target}»')

    def delete(self):
        ids = self.selected_ids()
        if not ids:
            QMessageBox.information(self, 'Elimina', 'Seleziona prima uno o più tag '
                                    '(Ctrl+clic per sceglierne più di uno).')
            return
        names = short_list(self.data[i][0] for i in ids)
        if self.win.confirm(f'Eliminare {len(ids)} tag ({names}) da tutti i libri?\n'
                            f'Libri modificati: {self.affected_books(ids)}'):
            self.win.write(lambda lib: lib.remove_tags(ids), f'Tag: eliminati {names}')

    def delete_unused(self):
        ids = [i for i, (n, c) in self.data.items() if c == 0]
        if not ids:
            QMessageBox.information(self, 'Elimina', 'Non ci sono tag inutilizzati.')
            return
        names = sorted(self.data[i][0] for i in ids)
        if self.win.confirm(f'Eliminare {len(ids)} tag non usati da nessun libro?\n\n'
                            f'{short_list(names)}', details='\n'.join(names)):
            self.win.write(lambda lib: lib.remove_tags(ids),
                           f'Tag: eliminati {len(ids)} tag inutilizzati')

    def edit_sort(self):
        ids = self.selected_ids()
        if len(ids) != 1:
            QMessageBox.information(self, 'Ordinamento', 'Seleziona un solo autore.')
            return
        i = ids[0]
        new, ok = QInputDialog.getText(self, 'Ordinamento autore',
                                       f'Ordinamento per «{self.data[i][0]}»:',
                                       text=self.sorts.get(i, ''))
        if ok and new.strip() and new.strip() != self.sorts.get(i):
            self.win.write(lambda lib: lib.set_author_sort({i: new.strip()}),
                           f'Autori: ordinamento di «{self.data[i][0]}» → «{new.strip()}»')

    def similar(self):
        names = {i: n for i, (n, c) in self.data.items()}
        QApplication.setOverrideCursor(Qt.CursorShape.WaitCursor)
        try:
            groups = find_similar_groups(names)
        finally:
            QApplication.restoreOverrideCursor()
        if not groups:
            QMessageBox.information(self, 'Nomi simili', 'Nessun nome simile trovato.')
            return
        d = SimilarDialog(self, 'Nomi simili', groups, self.data)
        if d.exec() != QDialog.DialogCode.Accepted or not d.merges:
            return
        if self.win.read_only():
            return
        mapping, lines = {}, []
        for g, target in d.merges:
            lines.append(f'{target} ← ' + ', '.join(self.data[i][0] for i in g
                                                     if self.data[i][0] != target))
            for i in g:
                if self.data[i][0] != target:
                    mapping[i] = target
        gruppi = 'gruppo' if len(d.merges) == 1 else 'gruppi'
        if mapping and self.win.confirm(
                f'Unire {len(d.merges)} {gruppi} di nomi simili?\n\n{short_list(lines, 5)}\n\n'
                f'Libri modificati: {self.affected_books(list(mapping))}',
                details='\n'.join(lines)):
            self.win.write(lambda lib: lib.rename(self.field, mapping),
                           f'{self.kind()}: uniti {len(d.merges)} {gruppi} di nomi simili')

    def translate(self):
        d = TranslateTagsDialog(self, self.data)
        if d.exec() != QDialog.DialogCode.Accepted:
            return
        renames, deletes = d.result_plan()
        if not renames and not deletes:
            return
        books = self.affected_books(list(renames) + deletes)
        lines = [f'{self.data[i][0]} → {t}' for i, t in renames.items()]
        gone = sorted(self.data[i][0] for i in deletes)
        lines += [f'{n} → (eliminato)' for n in gone]
        if not self.win.confirm(f'Tradurre {len(renames)} tag'
                                + (f' ed eliminarne {len(deletes)}' if deletes else '')
                                + f'?\nLibri modificati: {books}'
                                + (f'\n\nDa eliminare: {short_list(gone)}' if gone else ''),
                                details='\n'.join(lines)):
            return

        def action(lib):
            if renames:
                lib.rename('tags', renames)
            if deletes:
                lib.remove_tags(deletes)
        self.win.write(action, f'Tag: tradotti {len(renames)} tag inglesi'
                       + (f', eliminati {len(deletes)}' if deletes else ''))

    def kind(self):
        return 'Autori' if self.field == 'authors' else 'Tag'

    def set_writable(self, ok):
        for b in self.write_buttons:
            b.setEnabled(ok)


class CountryDelegate(QStyledItemDelegate):
    """Menu a tendina (con scrittura libera) per scegliere la nazione."""

    def __init__(self, parent, names_fn):
        super().__init__(parent)
        self.names_fn = names_fn

    def createEditor(self, parent, option, index):
        cb = QComboBox(parent)
        cb.setEditable(True)
        cb.setInsertPolicy(QComboBox.InsertPolicy.NoInsert)
        cb.addItems([''] + self.names_fn())
        cb.setMaxVisibleItems(20)
        cb.completer().setCaseSensitivity(Qt.CaseSensitivity.CaseInsensitive)
        return cb

    def setEditorData(self, editor, index):
        editor.setCurrentText(index.data() or '')

    def setModelData(self, editor, model, index):
        model.setData(index, editor.currentText().strip())


class NationalityTab(QWidget):
    (COL_CHECK, COL_AUTHOR, COL_BOOKS, COL_MISSING, COL_HAS, COL_SOURCE, COL_PROP,
     COL_OTHER) = range(8)
    MODES = ['Autori senza nazione nei tag',
             'Autori con alcuni libri senza nazione',
             'Autori con nazioni diverse tra i libri',
             'Tutti gli autori']
    ROW_FILTERS = ['Tutte le righe', 'Spuntate (da applicare)', 'Da controllare',
                   'Non trovate', 'Non ancora cercate']
    STATE_ROLE = Qt.ItemDataRole.UserRole + 1

    def __init__(self, win):
        super().__init__()
        self.win = win
        self.cache = load_json(WIKIDATA_CACHE, {})
        self.manual = load_json(MANUAL_FILE, {})
        # spunte dell'utente per (modalità, autore): una spunta data per «aggiungere»
        # non deve valere in «Uniforma», dove toglie le altre nazioni
        self.user_checked = set()
        self.shared_books = set()     # libri con più autori (da compute_stats)
        self.worker = None
        self.rows = {}    # author_id -> riga
        self.stats = {}   # author_id -> dati sui libri
        self._filling = False
        lay = QVBoxLayout(self)
        self.intro = QLabel()
        self.intro.setObjectName('intro')
        self.intro.setWordWrap(True)
        self.intro.linkActivated.connect(lambda _: show_help(
            self, 'Nazionalità autori: comandi',
            '• Doppio clic su «Nazione da usare» per sceglierla dal menu: le scelte fatte a '
            'mano vengono ricordate.\n'
            '• Doppio clic sulla proposta Wikidata per aprire la pagina.\n'
            '• Tasto destro su una riga per togliere o sostituire una nazione nei libri '
            'dell\'autore, o per cercarlo sul web.\n'
            '• «Cerca online gli autori visibili» cerca su Wikidata e Wikipedia solo le righe '
            'che vedi; «Interrompi» la ferma quando vuoi.'))
        lay.addWidget(self.intro)

        opts = QHBoxLayout()
        opts.addWidget(QLabel('Mostra:'))
        self.mode = QComboBox()
        self.mode.addItems(self.MODES)
        self.mode.currentIndexChanged.connect(self.reload)
        opts.addWidget(self.mode)
        opts.addWidget(QLabel('Righe:'))
        self.row_filter = QComboBox()
        self.row_filter.addItems(self.ROW_FILTERS)
        self.row_filter.currentIndexChanged.connect(self.apply_filter)
        opts.addWidget(self.row_filter)
        self.search = QLineEdit()
        self.search.setPlaceholderText('Cerca autore…')
        self.search.textChanged.connect(self.apply_filter)
        opts.addWidget(self.search, 1)
        lay.addLayout(opts)

        self.table = QTableWidget()
        self.table.setColumnCount(8)
        self.table.setHorizontalHeaderLabels(
            ['Applica', 'Autore', 'Libri', 'Senza nazione', 'Nazione già nei tag',
             'Da dove arriva la proposta', 'Nazione da usare', 'Altre nazioni'])
        self.table.verticalHeader().setVisible(False)
        self.table.setSelectionBehavior(QAbstractItemView.SelectionBehavior.SelectRows)
        self.table.setEditTriggers(QAbstractItemView.EditTrigger.DoubleClicked |
                                   QAbstractItemView.EditTrigger.EditKeyPressed |
                                   QAbstractItemView.EditTrigger.SelectedClicked)
        h = self.table.horizontalHeader()
        h.setSectionResizeMode(self.COL_SOURCE, QHeaderView.ResizeMode.Stretch)
        for col, wdt in ((self.COL_CHECK, 55), (self.COL_AUTHOR, 190), (self.COL_BOOKS, 45),
                         (self.COL_MISSING, 95), (self.COL_HAS, 150), (self.COL_PROP, 150),
                         (self.COL_OTHER, 120)):
            self.table.setColumnWidth(col, wdt)
        self.table.setItemDelegateForColumn(self.COL_PROP,
                                            CountryDelegate(self.table, self.country_names))
        self.table.cellDoubleClicked.connect(self.open_wikidata)
        self.table.itemChanged.connect(self.on_item_changed)
        self.table.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
        self.table.customContextMenuRequested.connect(self.context_menu)
        lay.addWidget(self.table, 1)

        row = QHBoxLayout()
        self.search_btn = QPushButton('Cerca online gli autori visibili')
        self.search_btn.clicked.connect(self.start_lookup)
        row.addWidget(self.search_btn)
        self.stop_btn = QPushButton('Interrompi')
        self.stop_btn.setEnabled(False)
        self.stop_btn.clicked.connect(self.stop_lookup)
        row.addWidget(self.stop_btn)
        self.progress = QProgressBar()
        row.addWidget(self.progress)
        b = QPushButton('Spunta visibili')
        b.clicked.connect(lambda: self.set_all_checked(True))
        row.addWidget(b)
        b = QPushButton('Togli spunte')
        b.clicked.connect(lambda: self.set_all_checked(False))
        row.addWidget(b)
        self.apply_btn = QPushButton()
        self.apply_btn.setObjectName('primary')
        self.apply_btn.clicked.connect(self.apply)
        row.addWidget(self.apply_btn)
        lay.addLayout(row)
        self.status = QLabel()
        self.status.setObjectName('status')
        lay.addWidget(self.status)

    # -- dati
    def country_names(self):
        return sorted(COUNTRIES | set(self.manual.values()), key=str.lower)

    def compute_stats(self):
        lib = self.win.lib
        ids = lib.cache.all_book_ids()
        all_tags = lib.cache.all_field_for('tags', ids)
        all_authors = lib.cache.all_field_for('authors', ids)
        known = self.known_countries()
        self.shared_books = {b for b in ids if len(all_authors.get(b) or ()) > 1}
        stats = {}
        for aid, (name, cnt) in lib.items('authors').items():
            if cnt == 0:
                continue
            books = lib.books_for('authors', aid)
            by_country, own_country, missing = {}, {}, 0
            for b in books:
                ctags = [t for t in (all_tags.get(b) or ()) if t in known]
                if not ctags:
                    missing += 1
                for t in ctags:
                    by_country[t] = by_country.get(t, 0) + 1
                    if b not in self.shared_books:   # solo i libri scritti da lui/lei
                        own_country[t] = own_country.get(t, 0) + 1
            stats[aid] = {'name': name, 'books': books, 'by_country': by_country,
                          'own_country': own_country, 'missing': missing}
        return stats

    def known_countries(self):
        """Le nazioni dell'elenco più quelle scelte a mano (es. «Hong Kong»)."""
        return COUNTRIES | {c for c in self.manual.values() if isinstance(c, str) and c}

    def tick_key(self, name):
        return (self.mode.currentIndex(), name)

    def mode_includes(self, st):
        m = self.mode.currentIndex()
        if m == 0:
            return not st['by_country']
        if m == 1:
            return bool(st['by_country']) and st['missing'] > 0
        if m == 2:   # le nazioni dei coautori non contano come «nazioni diverse»
            return len(st['own_country']) > 1
        return True

    def reload(self):
        self._filling = True
        self.table.setRowCount(0)
        self.rows = {}
        m = self.mode.currentIndex()
        self.intro.setText([
            'Autori i cui libri non hanno nessun tag di nazione: cerca la nazionalità su '
            'Wikidata (e su Wikipedia se serve), controlla e applica.',
            'Autori con alcuni libri già etichettati e altri no: la nazione viene proposta '
            'dai tag che hai già, senza internet. Verrà aggiunta solo ai libri senza nazione.',
            'Autori con nazioni diverse tra i loro libri. Spesso è una doppia cittadinanza '
            'voluta (es. Cile e Stati Uniti): in quel caso lascia la riga senza spunta. '
            'Per gli errori, spunta e premi «Uniforma»: le altre nazioni verranno tolte '
            'dai libri di quell\'autore. La ricerca online aiuta a scegliere.',
            'Tutti gli autori. La nazione viene aggiunta solo ai libri che non ne hanno già una.',
        ][m] + '  ' + HELP_LINK)
        self.apply_btn.setText('Uniforma la nazione nei libri' if m == 2
                               else 'Aggiungi ai libri senza nazione')
        if not self.win.lib:
            self._filling = False
            return
        self.stats = self.compute_stats()
        entries = sorted((aid for aid, st in self.stats.items() if self.mode_includes(st)),
                         key=lambda a: self.stats[a]['name'].lower())
        self.table.setRowCount(len(entries))
        for r, aid in enumerate(entries):
            st = self.stats[aid]
            chk = QTableWidgetItem()
            chk.setFlags(Qt.ItemFlag.ItemIsUserCheckable | Qt.ItemFlag.ItemIsEnabled)
            chk.setCheckState(Qt.CheckState.Unchecked)
            self.table.setItem(r, self.COL_CHECK, chk)
            self.table.setItem(r, self.COL_AUTHOR, text_item(st['name'], data=aid))
            self.table.setItem(r, self.COL_BOOKS, num_item(len(st['books'])))
            self.table.setItem(r, self.COL_MISSING, num_item(st['missing']))
            has = sorted(st['by_country'].items(), key=lambda x: -x[1])
            self.table.setItem(r, self.COL_HAS, text_item(
                ', '.join(f'{c} ({n})' for c, n in has)))
            self.table.setItem(r, self.COL_SOURCE, text_item(''))
            self.table.setItem(r, self.COL_PROP, text_item('', editable=True))
            self.table.setItem(r, self.COL_OTHER, text_item(''))
            self.rows[aid] = r
            self.fill_row(aid)
        self._filling = False
        self.apply_filter()

    def proposal(self, aid):
        """Restituisce (nazione, testo fonte, qid, altre, spunta, stato)."""
        st = self.stats[aid]
        name = st['name']
        mode = self.mode.currentIndex()
        existing = [c for c, _ in sorted(st['by_country'].items(), key=lambda x: -x[1])]
        info = self.cache.get(name)
        if name in self.manual:
            return self.manual[name], 'Scelta a mano', None, '', True, 'manual'
        if existing:
            check = len(existing) == 1 and mode != 2
            state = 'existing' if len(existing) == 1 else 'check'
            src, qid = 'Dai tag che hai già', None
            if len(existing) > 1:
                src = 'Dai tag che hai già (più nazioni: forse doppia cittadinanza)'
                online = [c for c in (info or {}).get('countries', []) if c in existing]
                if online:   # la ricerca online decide quale nazione mettere prima
                    existing = online + [c for c in existing if c not in online]
                    src = (f"Dai tag + [{info.get('source', 'Wikidata')}] "
                           f"{info.get('label', '')} – {info.get('desc', '')}")
                    qid = info.get('qid')
            return (existing[0], src, qid, ', '.join(existing[1:]), check, state)
        if info and info.get('found'):
            countries = info.get('countries', [])
            prop = countries[0] if countries else ''
            warn = '' if info.get('writer') else '  ⚠ non risulta scrittore'
            if not countries:
                warn += '  ⚠ nazionalità non indicata'
            src = (f"[{info.get('source', 'Wikidata')}] {info.get('label', '')} – "
                   f"{info.get('desc', '')}{warn}")
            good = is_good(info)
            state = 'ok' if good and len(countries) == 1 else 'check'
            return prop, src, info.get('qid'), ', '.join(countries[1:]), good, state
        if info is not None and not needs_lookup(info):
            return '', '— non trovato —', None, '', False, 'notfound'
        return '', '', None, '', False, 'todo'

    def fill_row(self, aid):
        r = self.rows.get(aid)
        if r is None:
            return
        prop, src, qid, others, _check, state = self.proposal(aid)
        check = self.tick_key(self.stats[aid]['name']) in self.user_checked
        self.table.item(r, self.COL_PROP).setText(prop)
        it = self.table.item(r, self.COL_SOURCE)
        it.setText(src)
        it.setData(Qt.ItemDataRole.UserRole, qid)
        it.setToolTip(f'https://www.wikidata.org/wiki/{qid}' if qid else '')
        self.table.item(r, self.COL_OTHER).setText(others)
        self.table.item(r, self.COL_CHECK).setCheckState(
            Qt.CheckState.Checked if check and prop else Qt.CheckState.Unchecked)
        self.table.item(r, self.COL_AUTHOR).setData(self.STATE_ROLE, state)

    def on_item_changed(self, item):
        if self._filling:
            return
        r = item.row()
        aid = self.table.item(r, self.COL_AUTHOR).data(Qt.ItemDataRole.UserRole)
        name = self.stats[aid]['name']
        if item.column() == self.COL_CHECK:
            if item.checkState() == Qt.CheckState.Checked:
                self.user_checked.add(self.tick_key(name))
            else:
                self.user_checked.discard(self.tick_key(name))
            return
        if item.column() != self.COL_PROP:
            return
        text = item.text().strip()
        if text:
            self.manual[name] = text
            self.user_checked.add(self.tick_key(name))   # la scelta a mano la spunta (solo qui)
        else:
            self.manual.pop(name, None)
            self.user_checked.discard(self.tick_key(name))
        save_json(MANUAL_FILE, self.manual)
        self._filling = True
        self.fill_row(aid)
        self._filling = False

    def apply_filter(self):
        f = self.row_filter.currentIndex()
        q = norm_key(self.search.text())
        shown = 0
        for r in range(self.table.rowCount()):
            a = self.table.item(r, self.COL_AUTHOR)
            state = a.data(self.STATE_ROLE)
            checked = self.table.item(r, self.COL_CHECK).checkState() == Qt.CheckState.Checked
            ok = (f == 0 or (f == 1 and checked) or (f == 2 and state == 'check') or
                  (f == 3 and state == 'notfound') or (f == 4 and state == 'todo'))
            if q and not all(w in norm_key(a.text()) for w in q.split()):
                ok = False
            self.table.setRowHidden(r, not ok)
            shown += ok
        counts = {}
        for r in range(self.table.rowCount()):
            s = self.table.item(r, self.COL_AUTHOR).data(self.STATE_ROLE)
            counts[s] = counts.get(s, 0) + 1
        self.status.setText(
            f'{shown} righe visibili su {self.table.rowCount()}  •  '
            f"pronte: {counts.get('ok', 0) + counts.get('existing', 0)}  •  "
            f"scelte a mano: {counts.get('manual', 0)}  •  "
            f"da controllare: {counts.get('check', 0)}  •  "
            f"non trovate: {counts.get('notfound', 0)}  •  "
            f"da cercare: {counts.get('todo', 0)}")

    # -- menu del tasto destro
    def context_menu(self, pos):
        idx = self.table.indexAt(pos)
        if not idx.isValid() or not self.win.lib:
            return
        r = idx.row()
        aid = self.table.item(r, self.COL_AUTHOR).data(Qt.ItemDataRole.UserRole)
        st = self.stats[aid]
        name = st['name']
        prop = self.table.item(r, self.COL_PROP).text().strip()
        writable = self.apply_btn.isEnabled()
        menu = QMenu(self)
        countries = sorted(st['by_country'].items(), key=lambda x: -x[1])
        for c, n in countries:
            sub = menu.addMenu(f'«{c}» ({n_libri(n)})')
            a = sub.addAction(f'Togli «{c}» dai libri di {name}')
            a.triggered.connect(lambda _=False, c=c: self.replace_country(aid, c, None))
            a.setEnabled(writable)
            for other, _ in countries:
                if other != c:
                    a = sub.addAction(f'Sostituisci con «{other}»')
                    a.triggered.connect(
                        lambda _=False, c=c, o=other: self.replace_country(aid, c, o))
                    a.setEnabled(writable)
            if prop and prop != c and prop not in st['by_country']:
                a = sub.addAction(f'Sostituisci con «{prop}»')
                a.triggered.connect(lambda _=False, c=c: self.replace_country(aid, c, prop))
                a.setEnabled(writable)
            a = sub.addAction('Sostituisci con…')
            a.triggered.connect(lambda _=False, c=c: self.replace_country_ask(aid, c))
            a.setEnabled(writable)
            if c != prop:
                sub.addSeparator()
                a = sub.addAction(f'Usa «{c}» come nazione da usare')
                a.triggered.connect(lambda _=False, c=c: self.set_prop(r, c))
        if countries:
            menu.addSeparator()
        a = menu.addAction('Scegli la nazione da usare…')
        a.triggered.connect(lambda: self.table.editItem(self.table.item(r, self.COL_PROP)))
        if name in self.manual:
            a = menu.addAction('Dimentica la scelta fatta a mano')
            a.triggered.connect(lambda: self.set_prop(r, ''))
        menu.addSeparator()
        a = menu.addAction(f'Cerca {name} sul web')
        a.setToolTip('Apre il browser con una ricerca sulla nazionalità dell\'autore')
        a.triggered.connect(lambda: self.search_web(aid))
        a = menu.addAction(f'Mostra i libri di {name}')
        a.triggered.connect(lambda: self.win.show_books_of(name))
        menu.exec(self.table.viewport().mapToGlobal(pos))

    def search_web(self, aid):
        """Apre nel browser una ricerca con nome dell'autore + titolo di un suo libro."""
        lib = self.win.lib
        name = self.stats[aid]['name']
        titles = [lib.cache.field_for('title', b) for b in sorted(self.stats[aid]['books'])]
        title = next((short_title(t) for t in titles if t and t.strip()), '')
        q = f'"{name}" scrittore nazionalità'
        if title:
            q += f' {title}'
        QDesktopServices.openUrl(QUrl('https://www.google.com/search?q='
                                      + urllib.parse.quote(q)))

    def set_prop(self, r, country):
        self.table.item(r, self.COL_PROP).setText(country)   # passa da on_item_changed

    def replace_country_ask(self, aid, country):
        names = [c for c in self.country_names() if c != country]
        new, ok = QInputDialog.getItem(self, 'Sostituisci nazione',
                                       f'Al posto di «{country}» nei libri di '
                                       f"{self.stats[aid]['name']} metti:", names, 0, True)
        new = new.strip()
        if ok and new and new != country:
            self.replace_country(aid, country, new)

    def replace_country(self, aid, country, new):
        """Toglie (new=None) o sostituisce un tag di nazione nei libri di un autore."""
        lib = self.win.lib
        name = self.stats[aid]['name']
        changes, shared = {}, 0
        for b in self.stats[aid]['books']:
            tags = lib.tags_of(b)
            if country not in tags:
                continue
            if b in self.shared_books:
                # libro con più autori: «country» può essere la nazione di un coautore
                shared += 1
                if new and new not in tags:
                    changes[b] = tags + (new,)
                continue
            out = [t for t in tags if t != country]
            if new and new not in out:
                out.append(new)
            changes[b] = tuple(out)
        if not changes:
            if shared:
                QMessageBox.information(
                    self, 'Nazionalità', f'«{country}» compare solo in libri scritti con altri '
                    f'autori: potrebbe essere la nazione di un coautore, quindi non la tolgo.')
            return
        n = n_libri(len(changes))
        if new:
            q = f'Sostituire «{country}» con «{new}» in {n} di {name}?'
            if new not in COUNTRIES:
                q += f'\n\nAttenzione: «{new}» non è nell\'elenco delle nazioni.'
            desc = f'Nazionalità: «{country}» → «{new}» in {n} di {name}'
        else:
            known = self.known_countries()
            left = sum(1 for t in changes.values() if not any(x in known for x in t))
            q = f'Togliere «{country}» da {n} di {name}?'
            if left:
                q += ('\n\n1 libro resterà senza nazione.' if left == 1
                      else f'\n\n{left} libri resteranno senza nazione.')
            desc = f'Nazionalità: tolto «{country}» da {n} di {name}'
        if shared:
            q += (f'\n\nNei libri scritti con altri autori ({shared}) «{country}» resta, '
                  'perché potrebbe essere la nazione di un coautore.')
        if self.win.confirm(q):
            self.win.write(lambda lib: lib.set_tags(changes), desc)

    def open_wikidata(self, r, c):
        if c != self.COL_SOURCE:
            return
        qid = self.table.item(r, c).data(Qt.ItemDataRole.UserRole)
        if qid:
            QDesktopServices.openUrl(QUrl(f'https://www.wikidata.org/wiki/{qid}'))

    # -- ricerca online
    def start_lookup(self):
        lib = self.win.lib
        cfg = load_json(CONFIG_FILE, {})
        if not cfg.get('contatto') and not cfg.get('contatto_chiesto'):
            self.win.ask_contact(first_time=True)
        authors = []
        for aid, r in self.rows.items():
            if self.table.isRowHidden(r):
                continue
            state = self.table.item(r, self.COL_AUTHOR).data(self.STATE_ROLE)
            name = self.stats[aid]['name']
            if state in ('manual', 'existing') or not needs_lookup(self.cache.get(name)):
                continue
            titles = [lib.cache.field_for('title', b)
                      for b in sorted(self.stats[aid]['books'])][:3]
            authors.append((aid, name, titles))
        if not authors:
            self.status.setText('Nessun autore visibile da cercare online.')
            return
        if len(authors) > 50:
            lo, hi = max(1, len(authors) * 2 // 60), max(2, len(authors) * 6 // 60)
            if not self.win.confirm(
                    f'Cercare online {len(authors)} autori su Wikidata e Wikipedia?\n\n'
                    f'Ci vorranno circa {lo}–{hi} minuti (2–6 secondi per autore). Puoi '
                    'interrompere quando vuoi: i risultati già trovati restano.'):
                return
        self.worker = LookupWorker(authors, self.cache)
        self.worker.progress.connect(self.on_progress)
        self.worker.result.connect(self.show_result)
        self.worker.failed.connect(lambda m: self.status.setText(f'Errore di rete: {m}'))
        self.worker.waiting.connect(self.status.setText)
        self.worker.finished.connect(self.on_finished)
        self.search_btn.setEnabled(False)
        self.stop_btn.setEnabled(True)
        self.status.setText(f'Ricerca in corso: {len(authors)} autori da cercare online…')
        self.worker.start()

    def show_result(self, aid, info):
        self._filling = True
        self.fill_row(aid)
        self._filling = False

    def stop_lookup(self):
        if self.worker:
            self.worker.stop()

    def on_progress(self, n, total):
        self.progress.setMaximum(total)
        self.progress.setValue(n)
        self.status.setText(f'Ricerca in corso: {n} di {total}…')

    def on_finished(self):
        if self.worker:
            self.worker.wait()
        self.search_btn.setEnabled(True)
        self.stop_btn.setEnabled(False)
        self.worker = None
        self.apply_filter()

    def set_all_checked(self, on):
        st = Qt.CheckState.Checked if on else Qt.CheckState.Unchecked
        for r in range(self.table.rowCount()):
            if self.table.isRowHidden(r):
                continue
            if self.table.item(r, self.COL_PROP).text().strip() or not on:
                self.table.item(r, self.COL_CHECK).setCheckState(st)

    # -- applicazione
    def apply(self):
        lib = self.win.lib
        uniform = self.mode.currentIndex() == 2
        known = self.known_countries()
        original, chosen = {}, {}   # libro -> tag originali / nazioni scelte
        authors, unknown, hidden, applied = 0, set(), 0, []
        for aid, r in self.rows.items():
            if self.table.item(r, self.COL_CHECK).checkState() != Qt.CheckState.Checked:
                continue
            if self.table.isRowHidden(r):
                hidden += 1          # nascosta da filtro o ricerca: non la applico
                continue
            tag = self.table.item(r, self.COL_PROP).text().strip()
            if not tag:
                continue
            authors += 1
            applied.append((self.stats[aid]['name'], tag))
            if tag not in COUNTRIES:
                unknown.add(tag)
            for b in self.stats[aid]['books']:
                orig = original.setdefault(b, lib.tags_of(b))
                if not uniform and any(t in known for t in orig):
                    continue   # il libro ha già una nazione: non lo tocco
                chosen.setdefault(b, [])
                if tag not in chosen[b]:
                    chosen[b].append(tag)
        changes = {}
        removed = shared = 0
        for b, tags in chosen.items():
            orig = original[b]
            if uniform and b in self.shared_books:
                # libro con più autori: aggiungo la nazione ma lascio quelle dei coautori
                keep = [t for t in orig if t not in tags]
                shared += any(t in known and t not in tags for t in orig)
            elif uniform:
                keep = [t for t in orig if t not in known and t not in tags]
                removed += sum(1 for t in orig if t in known and t not in tags)
            else:
                keep = [t for t in orig if t not in tags]
            new = tuple(keep + [t for t in orig if t in tags] +
                        [t for t in tags if t not in orig])
            if set(new) != set(orig):
                changes[b] = new
        if not changes:
            QMessageBox.information(self, 'Applica', 'Nessun libro da modificare: controlla '
                                    'di aver spuntato righe con una nazione.')
            return
        lines = [f'{n} → {t}' for n, t in applied]
        msg = (f'Autori: {authors} ({short_list(lines)})\n'
               f'Libri che verranno modificati: {len(changes)}')
        if uniform:
            msg += f'\nTag di nazione diversi che verranno tolti: {removed}'
            if shared:
                msg += (f'\nLibri con più autori: {shared}, lasciate anche le nazioni '
                        'dei coautori')
        if hidden:
            msg += '\n\n' + hidden_note(hidden)
        if unknown:
            msg += ('\n\nAttenzione, questi nomi non sono nell\'elenco delle nazioni: '
                    + ', '.join(sorted(unknown)))
        title = 'Uniformare la nazione?' if uniform else 'Aggiungere il tag di nazione?'
        if self.win.confirm(f'{title}\n\n{msg}', details='\n'.join(lines)):
            for name, _ in applied:      # tolgo la spunta solo alle righe applicate
                self.user_checked.discard(self.tick_key(name))
            verb = 'uniformata' if uniform else 'aggiunta'
            self.win.write(lambda lib: lib.set_tags(changes),
                           f'Nazionalità {verb} per {authors} autori')

    def set_writable(self, ok):
        self.apply_btn.setEnabled(ok)

    def shutdown(self):
        if self.worker:
            self.worker.stop()
            # una richiesta già partita può durare fino a 20 s (timeout di rete)
            self.worker.wait(25000)
        if not self.worker or self.worker.isFinished():
            save_json(WIKIDATA_CACHE, self.cache)   # altrimenti la salva il thread
        save_json(MANUAL_FILE, self.manual)


class AuthorCleanupTab(QWidget):
    COL_CHECK, COL_NAME, COL_BOOKS, COL_REASON, COL_TARGET, COL_EFFECT = range(6)
    FILTERS = ['Tutte le proposte', 'Sicure', 'Da controllare']

    def __init__(self, win):
        super().__init__()
        self.win = win
        self.ignored = set(load_json(IGNORED_AUTHORS_FILE, []))
        self.props = []
        self._filling = False
        lay = QVBoxLayout(self)
        intro = QLabel(
            'Correzioni proposte per i nomi degli autori: spunta quelle da applicare '
            '(⚠ = da controllare con attenzione).  ' + HELP_LINK)
        intro.linkActivated.connect(lambda _: show_help(
            self, 'Pulizia autori: come funziona',
            'Vengono proposti: doppioni (anche senza accenti o con nome e cognome '
            'invertiti), nomi scritti «Cognome, Nome», iniziali, punteggiatura, '
            'maiuscole.\n\n'
            '• Doppio clic sul nome corretto per modificarlo.\n'
            '• Se il nome corretto esiste già, i due autori vengono uniti.\n'
            '• «Ignora selezionati» toglie dall\'elenco i nomi giusti così come sono.'))
        intro.setWordWrap(True)
        intro.setObjectName('intro')
        lay.addWidget(intro)
        opts = QHBoxLayout()
        opts.addWidget(QLabel('Mostra:'))
        self.filter = QComboBox()
        self.filter.addItems(self.FILTERS)
        self.filter.currentIndexChanged.connect(self.apply_filter)
        opts.addWidget(self.filter)
        self.search = QLineEdit()
        self.search.setPlaceholderText('Cerca autore…')
        self.search.textChanged.connect(self.apply_filter)
        opts.addWidget(self.search, 1)
        lay.addLayout(opts)

        self.table = QTableWidget()
        self.table.setColumnCount(6)
        self.table.setHorizontalHeaderLabels(
            ['Applica', 'Nome attuale', 'Libri', 'Problema', 'Nome corretto', 'Effetto'])
        self.table.verticalHeader().setVisible(False)
        self.table.setSelectionBehavior(QAbstractItemView.SelectionBehavior.SelectRows)
        self.table.setEditTriggers(QAbstractItemView.EditTrigger.DoubleClicked |
                                   QAbstractItemView.EditTrigger.EditKeyPressed)
        h = self.table.horizontalHeader()
        h.setSectionResizeMode(self.COL_EFFECT, QHeaderView.ResizeMode.Stretch)
        for col, wdt in ((self.COL_CHECK, 60), (self.COL_NAME, 220), (self.COL_BOOKS, 50),
                         (self.COL_REASON, 300), (self.COL_TARGET, 200)):
            self.table.setColumnWidth(col, wdt)
        self.table.itemChanged.connect(self.on_item_changed)
        lay.addWidget(self.table, 1)

        row = QHBoxLayout()
        b = QPushButton('Spunta visibili')
        b.clicked.connect(lambda: self.set_all_checked(True))
        row.addWidget(b)
        b = QPushButton('Togli spunte')
        b.clicked.connect(lambda: self.set_all_checked(False))
        row.addWidget(b)
        b = QPushButton('Ignora selezionati')
        b.setToolTip('Non proporre più queste correzioni')
        b.clicked.connect(self.ignore_selected)
        row.addWidget(b)
        b = QPushButton('Ripristina ignorati')
        b.clicked.connect(self.reset_ignored)
        row.addWidget(b)
        row.addStretch()
        self.apply_btn = QPushButton('Applica correzioni')
        self.apply_btn.setObjectName('primary')
        self.apply_btn.clicked.connect(self.apply)
        row.addWidget(self.apply_btn)
        lay.addLayout(row)
        self.status = QLabel()
        self.status.setObjectName('status')
        lay.addWidget(self.status)

    def saved_state(self):
        """Spunte e nomi corretti a mano attuali, per ritrovarli dopo un ricaricamento."""
        checked, edited = set(), {}
        for r, p in enumerate(self.props):
            if r >= self.table.rowCount():
                break
            name = self.table.item(r, self.COL_NAME).text()
            if self.table.item(r, self.COL_CHECK).checkState() == Qt.CheckState.Checked:
                checked.add(name)
            tgt = self.table.item(r, self.COL_TARGET).text().strip()
            if tgt != p['target']:
                edited[name] = tgt
        return checked, edited

    def reload(self):
        checked, edited = self.saved_state()
        self._filling = True
        self.table.setRowCount(0)
        self.props = []
        if self.win.lib:
            authors = {i: v for i, v in self.win.lib.items('authors').items() if v[1] > 0}
            self.props = [p for p in author_cleanup_proposals(authors)
                          if p['name'] not in self.ignored]
        self.table.setRowCount(len(self.props))
        names = self.existing_names() if self.props else {}   # una volta sola
        for r, p in enumerate(self.props):
            chk = QTableWidgetItem()
            chk.setFlags(Qt.ItemFlag.ItemIsUserCheckable | Qt.ItemFlag.ItemIsEnabled)
            # Di base nessuna spunta: le sceglie l'utente (e restano dopo ogni modifica)
            chk.setCheckState(Qt.CheckState.Checked if p['name'] in checked
                              else Qt.CheckState.Unchecked)
            self.table.setItem(r, self.COL_CHECK, chk)
            self.table.setItem(r, self.COL_NAME, text_item(p['name'], data=p['id']))
            self.table.setItem(r, self.COL_BOOKS, num_item(p['books']))
            reasons = ', '.join(p['reasons'])
            if not p['sure']:
                reasons = '⚠ ' + reasons
            self.table.setItem(r, self.COL_REASON, text_item(reasons))
            self.table.setItem(r, self.COL_TARGET,
                               text_item(edited.get(p['name'], p['target']), editable=True))
            self.table.setItem(r, self.COL_EFFECT, text_item(''))
            self.update_effect(r, names)
        self._filling = False
        self.apply_filter()

    def existing_names(self):
        return {n.lower(): n for n, _ in self.win.lib.items('authors').values()} \
            if self.win.lib else {}

    def update_effect(self, r, names=None):
        names = names if names is not None else self.existing_names()
        cur = self.table.item(r, self.COL_NAME).text()
        tgt = self.table.item(r, self.COL_TARGET).text().strip()
        other = names.get(tgt.lower())
        if not tgt or tgt == cur:
            txt = 'nessuna modifica'
        elif other and other != cur:
            txt = f'unisce con «{other}»'
        else:
            txt = 'rinomina'
        self.table.item(r, self.COL_EFFECT).setText(txt)

    def on_item_changed(self, item):
        if self._filling or item.column() != self.COL_TARGET:
            return
        self._filling = True
        self.update_effect(item.row())
        if item.text().strip():
            self.table.item(item.row(), self.COL_CHECK).setCheckState(Qt.CheckState.Checked)
        self._filling = False

    def apply_filter(self):
        f = self.filter.currentIndex()
        q = norm_key(self.search.text())
        shown = 0
        for r, p in enumerate(self.props):
            ok = f == 0 or (f == 1 and p['sure']) or (f == 2 and not p['sure'])
            if q and not all(w in norm_key(p['name'] + ' ' + p['target']) for w in q.split()):
                ok = False
            self.table.setRowHidden(r, not ok)
            shown += ok
        sure = sum(1 for p in self.props if p['sure'])
        self.status.setText(f'{len(self.props)} proposte  •  sicure: {sure}  •  da controllare: '
                            f'{len(self.props) - sure}  •  visibili: {shown}  •  '
                            f'ignorate: {len(self.ignored)}')

    def set_all_checked(self, on):
        st = Qt.CheckState.Checked if on else Qt.CheckState.Unchecked
        for r in range(self.table.rowCount()):
            if not self.table.isRowHidden(r):
                self.table.item(r, self.COL_CHECK).setCheckState(st)

    def ignore_selected(self):
        rows = sorted({i.row() for i in self.table.selectedIndexes()
                       if not self.table.isRowHidden(i.row())})
        if not rows:
            QMessageBox.information(self, 'Ignora', 'Seleziona una o più righe.')
            return
        for r in rows:
            self.ignored.add(self.table.item(r, self.COL_NAME).text())
        save_json(IGNORED_AUTHORS_FILE, sorted(self.ignored))
        self.reload()

    def reset_ignored(self):
        if self.ignored and self.win.confirm(
                f'Tornare a proporre le {len(self.ignored)} correzioni ignorate?'):
            self.ignored = set()
            save_json(IGNORED_AUTHORS_FILE, [])
            self.reload()

    def apply(self):
        mapping, merges, hidden, lines = {}, 0, 0, []
        names = self.existing_names()
        for r in range(self.table.rowCount()):
            if self.table.item(r, self.COL_CHECK).checkState() != Qt.CheckState.Checked:
                continue
            if self.table.isRowHidden(r):
                hidden += 1          # spuntata ma nascosta da filtro o ricerca: non la applico
                continue
            aid = self.table.item(r, self.COL_NAME).data(Qt.ItemDataRole.UserRole)
            cur = self.table.item(r, self.COL_NAME).text()
            tgt = self.table.item(r, self.COL_TARGET).text().strip()
            if not tgt or tgt == cur:
                continue
            mapping[aid] = tgt
            lines.append(f'{cur} → {tgt}')
            other = names.get(tgt.lower())
            if other and other != cur:
                merges += 1
        if not mapping:
            QMessageBox.information(self, 'Applica', 'Nessuna correzione spuntata tra le righe '
                                    'visibili.' + (f' ({hidden} spuntate sono nascoste dal '
                                                   'filtro o dalla ricerca.)' if hidden else ''))
            return
        books = sum(len(self.win.lib.books_for('authors', a)) for a in mapping)
        note = '\n\n' + hidden_note(hidden) if hidden else ''
        corr = '1 correzione' if len(mapping) == 1 else f'{len(mapping)} correzioni'
        if self.win.confirm(f'Applicare {corr} ai nomi degli autori?\n\n'
                            f'{short_list(lines)}\n\n'
                            f'Rinomine: {len(mapping) - merges}\nUnioni con autori esistenti: '
                            f'{merges}\nLibri interessati: {books}{note}\n\n'
                            'Si può annullare con «↶ Annulla ultima modifica».', details='\n'.join(lines)):
            self.win.write(lambda lib: lib.rename('authors', mapping),
                           f'Pulizia autori: {len(mapping)} nomi corretti')

    def set_writable(self, ok):
        self.apply_btn.setEnabled(ok)


# ---------------------------------------------------------------- tema grafico

# Tema «rilegatoria»: dorso in tela blu notte con scritte dorate, fogli bianchi
INK = '#1f2b3a'          # inchiostro / tela del dorso
INK_SOFT = '#3a4a5e'
GILT = '#b8923a'         # oro delle scritte impresse
PAPER = '#edeff1'        # fondo, grigio carta freddo
RULE = '#d5dae0'         # filetti
RIBBON = '#9e3b3b'       # segnalibro: solo per eliminare
ACCENT = INK
ACCENT_DARK = INK
STYLE = """
* { font-family: "Noto Sans", "Ubuntu", "DejaVu Sans", sans-serif; font-size: 10pt; }
QMainWindow, QDialog { background: %(paper)s; }
QWidget#body { background: %(paper)s; }

/* intestazione: il dorso */
QFrame#header { background: %(ink)s; border: none; border-bottom: 2px solid %(gilt)s; }
QLabel#title {
    color: #f3ead6; font-family: "P052", "Palatino Linotype", "Noto Serif", serif;
    font-size: 17pt; font-weight: 600;
}
QLabel#subtitle { color: #aeb8c4; font-size: 9pt; }
QFrame#header QPushButton {
    background: transparent; color: #e8edf2;
    border: 1px solid #56667a; border-radius: 4px; padding: 6px 14px;
}
QFrame#header QPushButton:hover { border-color: %(gilt)s; color: #ffffff; }
QFrame#header QPushButton:pressed { background: #2b3a4d; }
QFrame#header QPushButton:disabled { color: #6f7d8e; border-color: #344356; }
QFrame#header QPushButton::menu-indicator { width: 0; }

/* avvisi */
QFrame#bannerBox { background: #fbf3e2; border: 1px solid #e2c27e; border-radius: 4px; }
QFrame#bannerBox QLabel#banner { background: transparent; border: none; padding: 2px; }
QLabel#banner {
    background: #fbf3e2; color: #6b4a0c; border: 1px solid #e2c27e;
    border-radius: 4px; padding: 9px 12px; font-weight: 600;
}

/* schede a linguetta, come le guide di uno schedario */
QTabWidget::pane {
    border: 1px solid %(rule)s; background: #ffffff; top: -1px;
    border-radius: 0 4px 4px 4px;
}
QTabBar { background: transparent; }
QTabBar::tab {
    background: #dfe3e8; color: #4c5a6a; padding: 8px 18px; margin-right: 3px;
    margin-top: 4px; border: 1px solid %(rule)s; border-bottom: none;
    border-top-left-radius: 5px; border-top-right-radius: 5px; font-weight: 600;
}
QTabBar::tab:hover { background: #e9ecf0; color: %(ink)s; }
QTabBar::tab:selected {
    background: #ffffff; color: %(ink)s; margin-top: 0; padding-top: 11px;
    border-top: 2px solid %(gilt)s; border-bottom: 1px solid #ffffff;
}

/* testi */
QLabel { color: #26323f; }
QLabel#intro {
    background: #f6f7f9; border: none; border-radius: 4px;
    padding: 9px 12px; color: #3c4958;
}
QLabel#status { color: #6a7685; font-size: 9pt; padding: 2px 2px; }
QLabel#section { color: #6a7685; font-size: 9pt; font-weight: 600; }

/* campi */
QLineEdit, QComboBox {
    background: #ffffff; border: 1px solid #c9d0d8; border-radius: 4px;
    padding: 6px 10px; selection-background-color: %(ink)s; min-height: 18px;
}
QLineEdit:focus, QComboBox:focus { border: 1px solid %(gilt)s; }
QComboBox::drop-down { border: none; width: 24px; }
QComboBox QAbstractItemView {
    background: white; border: 1px solid #c9d0d8; selection-background-color: #e3e8ef;
    selection-color: %(ink)s; outline: none;
}
QCheckBox { spacing: 8px; color: #26323f; }

/* pulsanti */
QPushButton {
    background: #ffffff; color: #26323f; border: 1px solid #c9d0d8; border-radius: 4px;
    padding: 7px 14px;
}
QPushButton:hover { background: #f4f6f8; border-color: #8c99a8; }
QPushButton:pressed { background: #e6eaef; }
QPushButton:focus { border-color: %(gilt)s; }
QPushButton:disabled { color: #a9b2bc; background: #f3f5f7; border-color: #e1e5ea; }
QPushButton#primary {
    background: %(ink)s; color: #ffffff; border: 1px solid %(ink)s; font-weight: 600;
    padding: 7px 18px;
}
QPushButton#primary:hover { background: %(ink_soft)s; }
QPushButton#primary:pressed { background: #16202c; }
QPushButton#primary:focus { border: 1px solid %(gilt)s; }
QPushButton#primary:disabled { background: #a7b1bd; border-color: #a7b1bd; color: #eef1f4; }
QPushButton#danger { color: %(ribbon)s; border-color: #dcbcbc; }
QPushButton#danger:hover { background: #f8eded; border-color: %(ribbon)s; }
QPushButton#danger:disabled { color: #d2b6b6; border-color: #ece2e2; }

/* tabelle ed elenchi: fogli bianchi con filetti */
QTableWidget, QListWidget, QTreeWidget {
    background: #ffffff; alternate-background-color: #f6f7f9; border: 1px solid %(rule)s;
    border-radius: 4px; gridline-color: transparent; outline: none;
    selection-background-color: #dfe6ef; selection-color: %(ink)s;
}
QTableWidget::item, QTreeWidget::item { padding: 2px 6px; border: none; }
QListWidget::item { padding: 5px 8px; border-bottom: 1px solid #eef0f3; }
QListWidget::item:selected { background: #dfe6ef; color: %(ink)s; }
QHeaderView::section {
    background: #ffffff; color: #5d6978; border: none; border-bottom: 1px solid %(ink)s;
    padding: 8px 6px; font-weight: 600; font-size: 9pt;
}
QTableCornerButton::section { background: #ffffff; border: none; }

QSplitter::handle { background: transparent; width: 10px; }

/* scheda del libro nella Biblioteca */
QFrame#bookCard { background: #ffffff; border: 1px solid %(rule)s; border-radius: 4px; }
QLabel#cover {
    background: %(paper)s; color: #8a96a4; border: 1px solid %(rule)s; font-size: 9pt;
}
QLabel#bookInfo { padding-left: 8px; }
QTextBrowser#blurb {
    border: none; border-top: 1px solid %(rule)s; background: transparent;
    font-family: "Noto Serif", "DejaVu Serif", serif; color: #33404d; padding-top: 6px;
}

QProgressBar {
    background: #dde2e8; border: none; border-radius: 2px; height: 6px; max-height: 6px;
    text-align: center; color: transparent;
}
QProgressBar::chunk { background: %(gilt)s; border-radius: 2px; }

QScrollBar:vertical { background: transparent; width: 10px; margin: 2px; }
QScrollBar::handle:vertical { background: #c3cad3; border-radius: 4px; min-height: 30px; }
QScrollBar::handle:vertical:hover { background: #8c99a8; }
QScrollBar:horizontal { background: transparent; height: 10px; margin: 2px; }
QScrollBar::handle:horizontal { background: #c3cad3; border-radius: 4px; min-width: 30px; }
QScrollBar::add-line, QScrollBar::sub-line { width: 0; height: 0; }
QScrollBar::add-page, QScrollBar::sub-page { background: transparent; }

QMenu { background: #ffffff; border: 1px solid #c9d0d8; padding: 4px; }
QMenu::item { padding: 6px 22px 6px 14px; color: #26323f; }
QMenu::item:selected { background: #e3e8ef; color: %(ink)s; }
QMenu::separator { height: 1px; background: #e1e5ea; margin: 4px 8px; }

QStatusBar { background: #ffffff; color: #3c4958; border-top: 1px solid %(rule)s; }
QToolTip { background: %(ink)s; color: #f3ead6; border: 1px solid %(gilt)s; padding: 6px 8px; }
QMessageBox QLabel { min-width: 320px; }
""" % {'ink': INK, 'ink_soft': INK_SOFT, 'gilt': GILT, 'paper': PAPER, 'rule': RULE,
       'ribbon': RIBBON}


def polish_tables(root):
    """Righe alternate, niente griglia, altezza righe comoda."""
    for t in root.findChildren(QTableWidget):
        t.setAlternatingRowColors(True)
        t.setShowGrid(False)
        t.verticalHeader().setDefaultSectionSize(32)
        t.horizontalHeader().setHighlightSections(False)
        t.horizontalHeader().setDefaultAlignment(Qt.AlignmentFlag.AlignLeft |
                                                 Qt.AlignmentFlag.AlignVCenter)
        t.setWordWrap(False)
    for w in root.findChildren(QListWidget):
        w.setAlternatingRowColors(False)


def apply_palette(app):
    """Colore dei link («Come funziona…») e della selezione, coerenti col tema."""
    from qt.core import QColor, QPalette
    pal = app.palette()
    pal.setColor(QPalette.ColorRole.Link, QColor('#8a6a22'))
    pal.setColor(QPalette.ColorRole.LinkVisited, QColor('#8a6a22'))
    pal.setColor(QPalette.ColorRole.Highlight, QColor(INK))
    app.setPalette(pal)


def hidden_note(n):
    if n == 1:
        return '1 riga spuntata ma nascosta dal filtro o dalla ricerca non viene applicata.'
    return f'{n} righe spuntate ma nascoste dal filtro o dalla ricerca non vengono applicate.'


class ItalianButtons(QTranslator):
    """Traduce i pulsanti standard di Qt (OK, Cancel, Yes, No…): la versione di
    Qt inclusa in Calibre non porta le traduzioni italiane."""
    WORDS = {'OK': 'OK', '&OK': '&OK', 'Cancel': 'Annulla', '&Cancel': '&Annulla',
             'Yes': 'Sì', '&Yes': '&Sì', 'No': 'No', '&No': '&No',
             'Close': 'Chiudi', '&Close': '&Chiudi', 'Apply': 'Applica',
             'Show Details...': 'Mostra dettagli…', 'Hide Details...': 'Nascondi dettagli…',
             'Open': 'Apri', '&Open': '&Apri', 'Choose': 'Scegli', '&Choose': '&Scegli',
             'Save': 'Salva', '&Save': '&Salva'}

    def translate(self, context, text, disambiguation=None, n=-1):
        return self.WORDS.get(text, '')

    def isEmpty(self):
        return False


HELP_LINK = '<a href="#aiuto">Come funziona…</a>'


def show_help(parent, title, text):
    QMessageBox.information(parent, title, text)


def check_library_db(path):
    """Controlla in sola lettura che metadata.db sia un database di Calibre."""
    con = sqlite3.connect(f"file:{os.path.join(path, 'metadata.db')}?mode=ro", uri=True)
    try:
        con.execute('SELECT count(*) FROM books').fetchone()
    except sqlite3.DatabaseError as e:
        raise RuntimeError(f'metadata.db non è un database di Calibre leggibile ({e})')
    finally:
        con.close()


def load_undo_file():
    """{percorso reale della libreria: modifiche annullabili}. Legge anche il
    formato vecchio, con una sola libreria."""
    saved = load_json(UNDO_FILE, {})
    if 'librerie' in saved:
        return saved['librerie']
    if saved.get('library'):
        return {os.path.realpath(saved['library']): saved.get('records', [])}
    return {}


NO_LIBRARY_TEXT = 'Nessuna libreria aperta: usa Strumenti ▸ Cambia libreria…'


def short_list(names, limit=10):
    """«a, b, c… e altri N»: i primi nomi di un elenco, per i messaggi di conferma."""
    names = list(names)
    text = ', '.join(names[:limit])
    if len(names) > limit:
        text += f'… e altri {len(names) - limit}'
    return text


def n_libri(n):
    return f'{n} libro' if n == 1 else f'{n} libri'


class SortItem(QTableWidgetItem):
    """Cella che si ordina con una chiave propria (serie e numero, data di aggiunta…)."""
    def __init__(self, text, key):
        super().__init__(text)
        self.key = key
        self.setFlags(self.flags() & ~Qt.ItemFlag.ItemIsEditable)

    def __lt__(self, other):
        return self.key < getattr(other, 'key', other.text())


def series_label(series, index):
    if not series:
        return ''
    n = f'{index:g}' if index is not None else ''
    return f'{series} {n}'.strip()


LANG_NAMES = {'ita': 'Italiano', 'eng': 'Inglese', 'spa': 'Spagnolo', 'fra': 'Francese',
              'deu': 'Tedesco', 'por': 'Portoghese', 'rus': 'Russo', 'jpn': 'Giapponese',
              'lat': 'Latino', 'nld': 'Olandese'}


def comments_to_text(html):
    """La trama di Calibre (HTML) come testo semplice, con i paragrafi."""
    if not html:
        return ''
    from qt.core import QTextDocument
    doc = QTextDocument()
    doc.setHtml(html)
    # tra i paragrafi una riga vuota; gli a capo dentro un paragrafo restano singoli
    text = doc.toPlainText().strip()
    return re.sub(r'\n+', '\n\n', text).replace('\u2028', '\n')


def text_to_comments(text):
    from html import escape
    paras = [p.strip() for p in re.split(r'\n\s*\n', text.strip()) if p.strip()]
    return ''.join('<p>' + escape(p).replace('\n', '<br>') + '</p>' for p in paras) or None


_ROMAN = re.compile(r'^(?=[MDCLXVI]+$)M{0,3}(CM|CD|D?C{0,3})(XC|XL|L?X{0,3})(IX|IV|V?I{0,3})$', re.I)


_NOT_ROMAN = {'DI', 'MI', 'CI', 'VI', 'LI', 'DC', 'MIX', 'DIV', 'MID', 'LID', 'DIM', 'VIC', 'MIC',
              'CIVIL', 'VIVI', 'MILD', 'DID', 'MILL', 'MIMI', 'CIV'}


def _is_roman(w):
    """Numero romano solo se già scritto in maiuscolo e non è una parola comune (DI, CI…)."""
    return len(w) > 1 and w.isupper() and w not in _NOT_ROMAN and bool(_ROMAN.match(w))


def title_case(text):
    """Iniziali Maiuscole: anche dopo apostrofo e trattino (L'Ultima, Jean-Paul);
    i numeri romani restano tutti maiuscoli (Parte II)."""
    def word(m):
        w = m.group(0)
        if _is_roman(w):
            return w
        return w[:1].upper() + w[1:].lower()
    return re.sub(r"[^\W\d_]+", word, text)


def sentence_case(text):
    """Solo la prima lettera maiuscola (e i numeri romani)."""
    low = re.sub(r"[^\W\d_]+", lambda m: m.group(0) if _is_roman(m.group(0))
                 else m.group(0).lower(), text)
    return re.sub(r"[^\W\d_]", lambda m: m.group(0).upper(), low, count=1)


CASE_CHANGES = (('TUTTO MAIUSCOLO', str.upper), ('Iniziali Maiuscole', title_case),
                ('Solo la prima maiuscola', sentence_case), ('tutto minuscolo', str.lower))


def add_case_menu(edit):
    """Tasto destro su un campo di testo: voci per cambiare maiuscole e minuscole."""
    def show(pos):
        menu = edit.createStandardContextMenu()
        first = menu.actions()[0] if menu.actions() else None
        for label, fn in CASE_CHANGES:
            act = QAction(label, menu)
            act.setEnabled(bool(edit.text().strip()) and not edit.isReadOnly())
            act.triggered.connect(lambda _=False, f=fn: edit.setText(f(edit.text())))
            menu.insertAction(first, act)
        menu.insertSeparator(first)
        menu.exec(edit.mapToGlobal(pos))
    edit.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
    edit.customContextMenuRequested.connect(show)


class EditBookDialog(QDialog):
    """Modifica dei dati di un libro. Alla fine self.changes ha solo i campi cambiati."""

    def __init__(self, parent, lib, book_id):
        super().__init__(parent)
        self.setWindowTitle('Modifica libro')
        self.resize(640, 600)
        self.changes = {}
        self.orig = d = lib.book_details(book_id)
        self.orig_text = comments_to_text(d['comments'])
        lay = QVBoxLayout(self)
        form = QFormLayout()
        form.setLabelAlignment(Qt.AlignmentFlag.AlignRight)
        self.title = QLineEdit(d['title'])
        form.addRow('Titolo:', self.title)
        self.authors = QLineEdit(' & '.join(d['authors']))
        self.authors.setToolTip('Più autori separati da «&», per esempio: '
                                'Carlo Fruttero & Franco Lucentini')
        form.addRow('Autori:', self.authors)
        srow = QHBoxLayout()
        self.series = QComboBox()
        self.series.setEditable(True)
        self.series.setInsertPolicy(QComboBox.InsertPolicy.NoInsert)
        self.series.addItems([''] + sorted((n for n, _ in lib.items('series').values()),
                                           key=str.lower))
        self.series.setCurrentText(d['series'])
        self.series.completer().setFilterMode(Qt.MatchFlag.MatchContains)
        srow.addWidget(self.series, 1)
        srow.addWidget(QLabel('numero'))
        self.index = QDoubleSpinBox()
        self.index.setDecimals(2)
        self.index.setRange(0, 9999)
        self.index.setValue(float(d['series_index'] or 1))
        srow.addWidget(self.index)
        form.addRow('Serie:', srow)
        self.tags = QLineEdit(', '.join(d['tags']))
        self.tags.setToolTip('Tag separati da virgole')
        form.addRow('Tag:', self.tags)
        self.publisher = QComboBox()
        self.publisher.setEditable(True)
        self.publisher.setInsertPolicy(QComboBox.InsertPolicy.NoInsert)
        self.publisher.addItems([''] + sorted((n for n, _ in lib.items('publisher').values()),
                                              key=str.lower))
        self.publisher.setCurrentText(d['publisher'])
        self.publisher.completer().setFilterMode(Qt.MatchFlag.MatchContains)
        form.addRow('Editore:', self.publisher)
        drow = QHBoxLayout()
        self.date = QDateEdit()
        self.date.setDisplayFormat('dd/MM/yyyy')
        self.date.setCalendarPopup(True)
        self.date.setMinimumDate(QDate(102, 1, 1))
        self.no_date = QCheckBox('sconosciuta')
        if date_known(d['pubdate']):
            self.date.setDate(QDate(*local_date(d['pubdate'])))
        else:
            self.date.setDate(QDate.currentDate())
            self.no_date.setChecked(True)
        self.date.setEnabled(not self.no_date.isChecked())
        self.no_date.toggled.connect(lambda on: self.date.setEnabled(not on))
        drow.addWidget(self.date)
        drow.addWidget(self.no_date)
        drow.addStretch()
        form.addRow('Pubblicazione:', drow)
        self.lang = QComboBox()
        codes = list(LANG_NAMES) + [c for c in d['languages'] if c not in LANG_NAMES]
        self.lang.addItem('(nessuna)', '')
        for c in codes:
            self.lang.addItem(LANG_NAMES.get(c, c), c)
        if d['languages']:
            self.lang.setCurrentIndex(self.lang.findData(d['languages'][0]))
        form.addRow('Lingua:', self.lang)
        lay.addLayout(form)
        lay.addWidget(QLabel('Trama:'))
        self.blurb = QPlainTextEdit(self.orig_text)
        self.blurb.setToolTip('Una riga vuota separa i paragrafi. Se la modifichi, grassetti '
                              'e corsivi della trama originale si perdono.')
        lay.addWidget(self.blurb, 1)
        for e in (self.title, self.authors, self.series.lineEdit(), self.publisher.lineEdit()):
            add_case_menu(e)
            e.setToolTip((e.toolTip() + '\n' if e.toolTip() else '') +
                         'Tasto destro per maiuscole e minuscole')
        self.initial = self.widget_state()
        bb = QDialogButtonBox()
        ok = bb.addButton('Salva', QDialogButtonBox.ButtonRole.AcceptRole)
        ok.setObjectName('primary')
        bb.addButton('Annulla', QDialogButtonBox.ButtonRole.RejectRole)
        bb.accepted.connect(self.accept)
        bb.rejected.connect(self.reject)
        lay.addWidget(bb)

    def widget_state(self):
        """Cosa mostra la finestra ora: si salva solo ciò che è cambiato rispetto
        all'apertura, così arrotondamenti e spazi dei dati originali non contano."""
        q = self.date.date()
        return {'title': self.title.text(), 'authors': self.authors.text(),
                'series': self.series.currentText(), 'series_index': self.index.value(),
                'tags': self.tags.text(), 'publisher': self.publisher.currentText(),
                'pubdate': None if self.no_date.isChecked() else (q.year(), q.month(), q.day()),
                'languages': self.lang.currentData(), 'comments': self.blurb.toPlainText()}

    def accept(self):
        now, ch = self.widget_state(), {}
        changed = {f for f in now if now[f] != self.initial[f]}
        clean = lambda x: ' '.join(x.split())
        title = clean(now['title'])
        authors = tuple(a for a in (clean(x) for x in now['authors'].split('&')) if a)
        if not title or not authors:
            QMessageBox.warning(self, 'Modifica libro', 'Servono il titolo e almeno un autore.')
            return
        if 'title' in changed and title != self.orig['title']:
            ch['title'] = title
        if 'authors' in changed and authors != self.orig['authors']:
            ch['authors'] = authors
        series = clean(now['series'])
        if 'series' in changed and series != self.orig['series']:
            ch['series'] = series or None
        if series and 'series_index' in changed:
            ch['series_index'] = float(now['series_index'])
        if 'tags' in changed:
            seen, tags = set(), []
            for t in (clean(x) for x in now['tags'].split(',')):
                if t and t.lower() not in seen:
                    seen.add(t.lower())
                    tags.append(t)
            if set(tags) != set(self.orig['tags']):
                ch['tags'] = tuple(tags)
        if 'publisher' in changed:
            pub = clean(now['publisher'])
            if pub != self.orig['publisher']:
                ch['publisher'] = pub or None
        if 'pubdate' in changed:
            ch['pubdate'] = make_date(*now['pubdate']) if now['pubdate'] else None
        if 'languages' in changed:
            code = now['languages']
            ch['languages'] = (code,) if code else ()
        if 'comments' in changed and now['comments'].strip() != self.orig_text:
            ch['comments'] = text_to_comments(now['comments'])
        self.changes = ch
        super().accept()


class BooksTab(QWidget):
    """Biblioteca: elenco dei libri con copertina e scheda, modifica dei dati, tag."""
    COL_TITLE, COL_AUTHORS, COL_SERIES = range(3)
    SHOW = ['Tutti i libri', 'Libri senza tag', 'Libri senza tag di nazione',
            'Libri con un solo tag']

    def __init__(self, win):
        super().__init__()
        self.win = win
        self.books = {}   # id -> (titolo, autori, tag)
        self.series = {}
        self.card_book = None
        self._cover_bytes = None
        lay = QVBoxLayout(self)
        opts = QHBoxLayout()
        self.search = QLineEdit()
        self.search.setPlaceholderText('Cerca per titolo, autore, serie o tag…')
        self.search.textChanged.connect(self.apply_filter)
        opts.addWidget(self.search, 2)
        opts.addWidget(QLabel('Mostra:'))
        self.show_combo = QComboBox()
        self.show_combo.addItems(self.SHOW)
        self.show_combo.currentIndexChanged.connect(self.apply_filter)
        opts.addWidget(self.show_combo)
        opts.addWidget(QLabel('Con il tag:'))
        self.tag_combo = QComboBox()
        self.tag_combo.setMinimumWidth(180)
        self.tag_combo.setMaxVisibleItems(25)
        # si può scrivere per cercare il tag (basta una parte del nome)
        self.tag_combo.setEditable(True)
        self.tag_combo.setInsertPolicy(QComboBox.InsertPolicy.NoInsert)
        self.tag_combo.completer().setFilterMode(Qt.MatchFlag.MatchContains)
        self.tag_combo.completer().setCompletionMode(
            self.tag_combo.completer().CompletionMode.PopupCompletion)
        self.tag_combo.lineEdit().setPlaceholderText('(qualsiasi)')
        self.tag_combo.currentIndexChanged.connect(self.apply_filter)
        self.tag_combo.lineEdit().editingFinished.connect(self.tag_typed)
        opts.addWidget(self.tag_combo)
        lay.addLayout(opts)

        split = QSplitter()
        self.table = QTableWidget()
        self.table.setColumnCount(3)
        self.table.setHorizontalHeaderLabels(['Titolo', 'Autori', 'Serie'])
        self.table.verticalHeader().setVisible(False)
        self.table.setSelectionBehavior(QAbstractItemView.SelectionBehavior.SelectRows)
        self.table.setSelectionMode(QAbstractItemView.SelectionMode.ExtendedSelection)
        self.table.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
        h = self.table.horizontalHeader()
        h.setSectionResizeMode(self.COL_SERIES, QHeaderView.ResizeMode.Stretch)
        self.table.setColumnWidth(self.COL_TITLE, 340)
        self.table.setColumnWidth(self.COL_AUTHORS, 200)
        self.table.itemSelectionChanged.connect(self.show_selection)
        self.table.itemDoubleClicked.connect(lambda _: self.edit_book())
        split.addWidget(self.table)
        right = QWidget()
        rl = QVBoxLayout(right)
        rl.setContentsMargins(0, 0, 0, 0)
        # scheda del libro selezionato: copertina e dati
        self.card = QFrame()
        self.card.setObjectName('bookCard')
        cl = QVBoxLayout(self.card)
        cl.setContentsMargins(12, 12, 12, 12)
        top = QHBoxLayout()
        self.cover = QLabel()
        self.cover.setObjectName('cover')
        self.cover.setFixedSize(140, 210)
        self.cover.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.cover.setToolTip('Doppio clic per vederla grande')
        self.cover.mouseDoubleClickEvent = lambda e: self.show_cover()
        top.addWidget(self.cover, 0, Qt.AlignmentFlag.AlignTop)
        self.info = QLabel()
        self.info.setObjectName('bookInfo')
        self.info.setWordWrap(True)
        self.info.setAlignment(Qt.AlignmentFlag.AlignTop)
        self.info.setTextFormat(Qt.TextFormat.RichText)
        top.addWidget(self.info, 1)
        cl.addLayout(top)
        self.blurb = QTextBrowser()
        self.blurb.setObjectName('blurb')
        self.blurb.setOpenExternalLinks(True)
        cl.addWidget(self.blurb, 1)
        rl.addWidget(self.card, 3)
        self.sel_label = QLabel('Tag dei libri selezionati')
        self.sel_label.setObjectName('section')
        rl.addWidget(self.sel_label)
        self.sel_tags = QListWidget()
        rl.addWidget(self.sel_tags, 1)
        # l'elenco qui sotto serve solo con più libri: con uno, i tag sono nella scheda
        self.sel_label.setVisible(False)
        self.sel_tags.setVisible(False)
        split.addWidget(right)
        split.setSizes([800, 420])
        lay.addWidget(split, 1)

        row = QHBoxLayout()
        b = QPushButton('Seleziona tutti i visibili')
        b.clicked.connect(self.select_visible)
        row.addWidget(b)
        self.edit_btn = QPushButton('Modifica libro…')
        self.edit_btn.setToolTip('Titolo, autori, serie, tag, editore, data, lingua e trama '
                                 '(anche con doppio clic sul libro)')
        self.edit_btn.clicked.connect(self.edit_book)
        row.addWidget(self.edit_btn)
        row.addStretch()
        self.count_label = QLabel()
        self.count_label.setObjectName('status')
        row.addWidget(self.count_label)
        self.remove_btn = QPushButton('Togli tag…')
        self.remove_btn.setObjectName('danger')
        self.remove_btn.clicked.connect(self.remove_tag)
        row.addWidget(self.remove_btn)
        self.add_btn = QPushButton('Aggiungi tag…')
        self.add_btn.setObjectName('primary')
        self.add_btn.clicked.connect(self.add_tag)
        row.addWidget(self.add_btn)
        lay.addLayout(row)

    # -- dati
    def reload(self):
        selected = set(self.selected_ids())
        lib = self.win.lib
        self.books = {}
        self.series = {}     # id -> (serie, numero)
        added = {}
        if lib:
            ids = lib.cache.all_book_ids()
            titles = lib.cache.all_field_for('title', ids)
            authors = lib.cache.all_field_for('authors', ids)
            tags = lib.cache.all_field_for('tags', ids)
            series = lib.cache.all_field_for('series', ids)
            sidx = lib.cache.all_field_for('series_index', ids)
            added = lib.cache.all_field_for('timestamp', ids)
            self.books = {b: (titles.get(b) or '', tuple(authors.get(b) or ()),
                              tuple(tags.get(b) or ())) for b in ids}
            self.series = {b: (series.get(b) or '', sidx.get(b)) for b in ids}
        cur = self.tag_combo.currentText()
        self.tag_combo.blockSignals(True)
        self.tag_combo.clear()
        self.tag_combo.addItem('(qualsiasi)')
        self.tag_combo.addItems(sorted({t for _, _, tg in self.books.values() for t in tg},
                                       key=str.lower))
        i = self.tag_combo.findText(cur)
        self.tag_combo.setCurrentIndex(max(i, 0))
        self.tag_combo.blockSignals(False)
        t = self.table
        first = not t.rowCount()
        t.setSortingEnabled(False)
        t.setRowCount(len(self.books))
        # di base gli ultimi aggiunti in alto; clic sull'intestazione per altri ordini
        order = sorted(self.books, key=lambda b: (added.get(b) is not None, added.get(b), b),
                       reverse=True)
        for r, b in enumerate(order):
            title, auth, tg = self.books[b]
            t.setItem(r, self.COL_TITLE, SortItem(title, title.lower()))
            t.item(r, self.COL_TITLE).setData(Qt.ItemDataRole.UserRole, b)
            t.setItem(r, self.COL_AUTHORS, text_item(', '.join(auth)))
            ser, idx = self.series[b]
            t.setItem(r, self.COL_SERIES, SortItem(series_label(ser, idx),
                                                   (not ser, ser.lower(), idx or 0)))
        if first:
            t.horizontalHeader().setSortIndicator(-1, Qt.SortOrder.AscendingOrder)
        t.setSortingEnabled(True)
        self.apply_filter()
        if selected:
            t.blockSignals(True)
            sm = t.selectionModel()
            for r in range(t.rowCount()):
                if t.item(r, self.COL_TITLE).data(Qt.ItemDataRole.UserRole) in selected:
                    sm.select(t.model().index(r, 0),
                              sm.SelectionFlag.Select | sm.SelectionFlag.Rows)
            t.blockSignals(False)
        self.show_selection()

    def chosen_tag(self):
        """Il tag del filtro, solo se è uno dei tag esistenti."""
        text = self.tag_combo.currentText().strip()
        i = self.tag_combo.findText(text, Qt.MatchFlag.MatchFixedString)
        return self.tag_combo.itemText(i) if i > 0 else None

    def tag_typed(self):
        text = self.tag_combo.currentText().strip()
        i = self.tag_combo.findText(text, Qt.MatchFlag.MatchFixedString) if text else 0
        if i < 0:      # testo che non è un tag: torno a «(qualsiasi)»
            self.tag_combo.setCurrentIndex(0)
        elif i != self.tag_combo.currentIndex():
            self.tag_combo.setCurrentIndex(i)
        else:
            self.tag_combo.setEditText(self.tag_combo.itemText(i))
        self.apply_filter()

    def apply_filter(self):
        q = norm_key(self.search.text())
        mode = self.show_combo.currentIndex()
        tag = self.chosen_tag()
        known = self.win.nat_tab.known_countries() if hasattr(self.win, 'nat_tab') else COUNTRIES
        shown = 0
        for r in range(self.table.rowCount()):
            b = self.table.item(r, self.COL_TITLE).data(Qt.ItemDataRole.UserRole)
            title, auth, tg = self.books[b]
            ok = True
            if q:
                hay = norm_key(' '.join((title, ' '.join(auth), self.series[b][0], ' '.join(tg))))
                ok = all(w in hay for w in q.split())
            if ok and mode == 1:
                ok = not tg
            elif ok and mode == 2:
                ok = not any(x in known for x in tg)
            elif ok and mode == 3:
                ok = len(tg) == 1
            if ok and tag:
                ok = tag in tg
            self.table.setRowHidden(r, not ok)
            shown += ok
        self.count_label.setText(f'{n_libri(shown)} {"visibile" if shown == 1 else "visibili"} '
                                 f'su {len(self.books)}'
                                 f'  •  selezionati: {len(self.selected_ids())}')

    def selected_ids(self):
        rows = sorted({i.row() for i in self.table.selectedIndexes()
                       if not self.table.isRowHidden(i.row())})
        return [self.table.item(r, self.COL_TITLE).data(Qt.ItemDataRole.UserRole)
                for r in rows]

    def select_visible(self):
        self.table.clearSelection()
        sm = self.table.selectionModel()
        self.table.blockSignals(True)
        for r in range(self.table.rowCount()):
            if not self.table.isRowHidden(r):
                sm.select(self.table.model().index(r, 0),
                          sm.SelectionFlag.Select | sm.SelectionFlag.Rows)
        self.table.blockSignals(False)
        self.show_selection()

    def tag_counts(self, ids):
        counts = {}
        for b in ids:
            for t in self.books[b][2]:
                counts[t] = counts.get(t, 0) + 1
        return counts

    def show_selection(self):
        ids = self.selected_ids()
        self.show_card(ids[0] if len(ids) == 1 else None, len(ids))
        self.sel_tags.clear()
        counts = self.tag_counts(ids)
        for t, c in sorted(counts.items(), key=lambda x: (-x[1], x[0].lower())):
            self.sel_tags.addItem(f'{t}   ·   {c} di {len(ids)}')
        self.sel_label.setText(f'Tag dei {len(ids)} libri selezionati')
        self.card.setVisible(len(ids) <= 1)     # con più libri l'elenco dei tag prende il posto
        self.sel_label.setVisible(len(ids) > 1)
        self.sel_tags.setVisible(len(ids) > 1)
        self.count_label.setText(self.count_label.text().split('  •  ')[0]
                                 + f'  •  selezionati: {len(ids)}')

    # -- scheda del libro
    def show_card(self, book_id, n_selected=0):
        from html import escape
        lib = self.win.lib
        self.card_book = book_id
        self._cover_bytes = None
        self.cover.setVisible(book_id is not None and lib is not None)
        if book_id is None or not lib:
            self.cover.clear()
            self.cover.setText('')
            self.info.setText('<p style="color:#6a7685">' + (
                f'{n_selected} libri selezionati: i loro tag sono qui sotto.' if n_selected > 1
                else 'Seleziona un libro per vedere copertina, dati e trama.<br><br>'
                     'Doppio clic su un libro per modificarne i dati.') + '</p>')
            self.blurb.clear()
            self.blurb.setVisible(False)
            return
        d = lib.book_details(book_id)
        data = lib.cover_data(book_id)
        pix = QPixmap()
        if data and pix.loadFromData(data):
            self._cover_bytes = data
            self.cover.setPixmap(pix.scaled(self.cover.size(),
                                            Qt.AspectRatioMode.KeepAspectRatio,
                                            Qt.TransformationMode.SmoothTransformation))
        else:
            self.cover.clear()
            self.cover.setText('Nessuna\ncopertina')
        rows = [f'<p style="font-size:12pt; font-weight:600; margin:0 0 4px 0">'
                f'{escape(d["title"])}</p>',
                f'<p style="margin:0 0 8px 0">{escape(", ".join(d["authors"]))}</p>']
        facts = []
        if d['series']:
            facts.append(('Serie', series_label(d['series'], d['series_index'])))
        if d['publisher']:
            facts.append(('Editore', d['publisher']))
        if date_known(d['pubdate']):
            facts.append(('Anno', str(local_date(d['pubdate'])[0])))
        if d['languages']:
            facts.append(('Lingua', ', '.join(LANG_NAMES.get(x, x) for x in d['languages'])))
        rows += [f'<p style="margin:0; color:#5d6978">{k}: <span style="color:#26323f">'
                 f'{escape(v)}</span></p>' for k, v in facts]
        tags = sorted(d['tags'], key=str.lower)
        rows.append('<p style="margin:8px 0 0 0; line-height:150%">' + (
            ' '.join(f'<span style="background:#e7ebef; color:#26323f">&nbsp;{escape(t)}&nbsp;</span>'
                     for t in tags) if tags else
            '<span style="color:#8a96a4">Nessun tag</span>') + '</p>')
        self.info.setText(''.join(rows))
        self.blurb.setHtml(d['comments'] or '<p style="color:#6a7685">Nessuna trama.</p>')
        self.blurb.setVisible(True)

    def show_cover(self):
        if not self._cover_bytes:
            return
        pix = QPixmap()
        pix.loadFromData(self._cover_bytes)
        d = QDialog(self)
        d.setWindowTitle(self.books.get(self.card_book, ('Copertina',))[0])
        lay = QVBoxLayout(d)
        lbl = QLabel()
        avail = self.screen().availableGeometry() if self.screen() else None
        h = min(pix.height(), (avail.height() - 120) if avail else 640)
        lbl.setPixmap(pix.scaledToHeight(h, Qt.TransformationMode.SmoothTransformation))
        lay.addWidget(lbl)
        d.exec()

    def edit_book(self):
        ids = self.selected_ids()
        if len(ids) != 1:
            QMessageBox.information(self, 'Modifica libro', 'Seleziona un solo libro '
                                    '(per i tag di più libri usa «Aggiungi tag» e «Togli tag»).')
            return
        if self.win.read_only():
            return
        b = ids[0]
        d = EditBookDialog(self, self.win.lib, b)
        if d.exec() != QDialog.DialogCode.Accepted or not d.changes:
            return
        title = d.changes.get('title', self.books[b][0])
        self.win.write(lambda lib: lib.set_book(b, d.changes), f'Libro: modificato «{title}»')

    # -- azioni
    def add_tag(self):
        ids = self.selected_ids()
        if not ids:
            QMessageBox.information(self, 'Aggiungi tag', 'Seleziona prima uno o più libri.')
            return
        all_tags = sorted({t for _, _, tg in self.books.values() for t in tg}, key=str.lower)
        tag, ok = QInputDialog.getItem(self, 'Aggiungi tag',
                                       f'Tag da aggiungere a {n_libri(len(ids))}\n'
                                       '(scegli dall\'elenco o scrivine uno nuovo):',
                                       [''] + all_tags, 0, True)
        tag = tag.strip()
        if not ok or not tag:
            return
        existing = {t.lower(): t for t in all_tags}
        tag = existing.get(tag.lower(), tag)
        changes = {b: self.books[b][2] + (tag,) for b in ids if tag not in self.books[b][2]}
        if not changes:
            QMessageBox.information(self, 'Aggiungi tag', f'Tutti i libri hanno già «{tag}».')
            return
        new = '' if tag.lower() in existing else '\n(è un tag nuovo)'
        if self.win.confirm(f'Aggiungere «{tag}» a {n_libri(len(changes))}?{new}'):
            self.win.write(lambda lib: lib.set_tags(changes),
                           f'Libri: aggiunto «{tag}» a {n_libri(len(changes))}')

    def remove_tag(self):
        ids = self.selected_ids()
        if not ids:
            QMessageBox.information(self, 'Togli tag', 'Seleziona prima uno o più libri.')
            return
        counts = self.tag_counts(ids)
        if not counts:
            QMessageBox.information(self, 'Togli tag', 'I libri selezionati non hanno tag.')
            return
        opts = [f'{t}  ({n_libri(c)})' for t, c in
                sorted(counts.items(), key=lambda x: (-x[1], x[0].lower()))]
        choice, ok = QInputDialog.getItem(self, 'Togli tag',
                                          ('Tag da togliere dal libro selezionato:' if len(ids) == 1 else
                                           f'Tag da togliere dai {len(ids)} libri selezionati:'),
                                          opts, 0, False)
        if not ok:
            return
        tag = choice.rsplit('  (', 1)[0]
        changes = {b: tuple(t for t in self.books[b][2] if t != tag)
                   for b in ids if tag in self.books[b][2]}
        if self.win.confirm(f'Togliere «{tag}» da {n_libri(len(changes))}?'):
            self.win.write(lambda lib: lib.set_tags(changes),
                           f'Libri: tolto «{tag}» da {n_libri(len(changes))}')

    def set_writable(self, ok):
        self.add_btn.setEnabled(ok)
        self.remove_btn.setEnabled(ok)
        self.edit_btn.setEnabled(ok)


class MainWindow(QMainWindow):
    def __init__(self, library_path):
        super().__init__()
        self.lib = None
        self.setWindowTitle(APP_NAME)
        # dimensione iniziale adatta allo schermo (anche portatili 1366×768)
        scr = QApplication.primaryScreen()
        avail = scr.availableGeometry() if scr else None
        if avail:
            self.resize(min(1280, avail.width() - 20), min(800, avail.height() - 40))
        else:
            self.resize(1200, 700)
        central = QWidget()
        central.setObjectName('body')
        outer = QVBoxLayout(central)
        outer.setContentsMargins(0, 0, 0, 0)
        outer.setSpacing(0)

        header = QFrame()
        header.setObjectName('header')
        top = QHBoxLayout(header)
        top.setContentsMargins(20, 14, 20, 14)
        top.setSpacing(10)
        logo = QLabel()
        icon_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'icona.svg')
        logo.setPixmap(QIcon(icon_path).pixmap(44, 44))
        top.addWidget(logo)
        titles = QVBoxLayout()
        titles.setSpacing(0)
        t = QLabel('Gestore Libreria')
        t.setObjectName('title')
        titles.addWidget(t)
        self.lib_label = QLabel()
        self.lib_label.setObjectName('subtitle')
        # il percorso lungo della libreria non deve allargare la finestra
        self.lib_label.setMinimumWidth(80)
        self.lib_label.setSizePolicy(QSizePolicy.Policy.Ignored,
                                     QSizePolicy.Policy.Preferred)
        titles.addWidget(self.lib_label)
        top.addLayout(titles, 1)
        self.undo_btn = QPushButton('↶ Annulla ultima modifica')
        self.undo_btn.clicked.connect(self.undo)
        top.addWidget(self.undo_btn)
        b = QPushButton('⟳  Ricarica')
        b.clicked.connect(self.reload)
        top.addWidget(b)
        tools = QMenu(self)
        tools.setToolTipsVisible(True)
        a = tools.addAction('Cambia libreria…')
        a.triggered.connect(self.choose_library)
        a = tools.addAction('Registro delle modifiche…')
        a.triggered.connect(self.show_log)
        a = tools.addAction('Contatto per Wikidata…')
        a.setToolTip('Indirizzo email mandato a Wikidata e Wikipedia con le ricerche: '
                     'con un contatto le ricerche non vengono rallentate')
        a.triggered.connect(lambda: self.ask_contact())
        tools.addSeparator()
        self.backup_btn = tools.addAction('Backup libreria adesso…')
        self.backup_btn.triggered.connect(self.backup_library_now)
        tools.addSeparator()
        a = tools.addAction('Informazioni…')
        a.triggered.connect(self.show_about)
        b = QPushButton('Strumenti ▾')
        b.setMenu(tools)
        top.addWidget(b)
        self.backup_worker = None
        self.insync_btn = QPushButton()
        self.insync_btn.clicked.connect(self.toggle_insync)
        self.insync_btn.setVisible(insync_available())
        top.addWidget(self.insync_btn)
        self.insync_paused_by_me = False
        outer.addWidget(header)
        body = QWidget()
        body.setObjectName('body')
        lay = QVBoxLayout(body)
        lay.setContentsMargins(18, 12, 18, 10)
        lay.setSpacing(10)
        outer.addWidget(body, 1)
        self.undo_stack = []
        self.banner_box = QFrame()
        self.banner_box.setObjectName('bannerBox')
        bl = QHBoxLayout(self.banner_box)
        bl.setContentsMargins(12, 6, 8, 6)
        self.banner = QLabel()
        self.banner.setObjectName('banner')
        self.banner.setWordWrap(True)
        bl.addWidget(self.banner, 1)
        b = QPushButton('Chiudi Calibre')
        b.setObjectName('primary')
        b.clicked.connect(self.close_calibre)
        bl.addWidget(b)
        lay.addWidget(self.banner_box)
        self.banner_box.hide()
        # Avviso: la libreria aperta non è quella che usa Calibre
        self.other_box = QFrame()
        self.other_box.setObjectName('bannerBox')
        ol = QHBoxLayout(self.other_box)
        ol.setContentsMargins(12, 6, 8, 6)
        self.other_label = QLabel()
        self.other_label.setObjectName('banner')
        self.other_label.setWordWrap(True)
        ol.addWidget(self.other_label, 1)
        b = QPushButton('Usa la libreria di Calibre')
        b.setObjectName('primary')
        b.clicked.connect(self.use_calibre_library)
        ol.addWidget(b)
        lay.addWidget(self.other_box)
        self.other_box.hide()
        self.tabs = QTabWidget()
        self.tabs.setDocumentMode(False)   # il riquadro bianco unisce scheda e pagina
        self.tags_tab = ItemsTab(self, 'tags')
        self.authors_tab = ItemsTab(self, 'authors')
        self.nat_tab = NationalityTab(self)
        self.clean_tab = AuthorCleanupTab(self)
        self.books_tab = BooksTab(self)
        self.tabs.addTab(self.books_tab, 'Biblioteca')
        self.tabs.addTab(self.tags_tab, 'Tag')
        self.tabs.addTab(self.authors_tab, 'Autori')
        self.tabs.addTab(self.clean_tab, 'Pulizia autori')
        self.tabs.addTab(self.nat_tab, 'Nazionalità autori')
        lay.addWidget(self.tabs)
        self.setCentralWidget(central)
        polish_tables(self)
        self._gui_open = None
        self.timer = QTimer(self)
        self.timer.timeout.connect(self.check_calibre)
        self.timer.start(3000)
        self.insync_timer = QTimer(self)
        self.insync_timer.timeout.connect(self.poll_insync)
        self.insync_timer.start(15000)
        self.open_library(library_path)

    def use_calibre_library(self):
        cfg = load_json(CONFIG_FILE, {})
        cfg.pop('library', None)          # da ora segue sempre la libreria di Calibre
        save_json(CONFIG_FILE, cfg)
        self.open_library(calibre_library_from_prefs())

    def open_library(self, path, remember=False):
        """Apre la libreria. Il percorso viene ricordato solo se scelto con
        «Cambia libreria…» (remember=True)."""
        if not path or not os.path.exists(os.path.join(path, 'metadata.db')):
            if self.lib:
                if path:
                    QMessageBox.warning(self, 'Libreria', f'In «{path}» non c\'è una libreria '
                                        'Calibre (manca metadata.db).')
                return              # resta aperta quella di prima
            self.lib_label.setText(NO_LIBRARY_TEXT)
            self.reload()
            return
        # Calibre non regge due librerie aperte insieme: chiudo la vecchia prima
        previous = self.lib.path if self.lib else None
        if self.lib:
            self.lib.close()
            self.lib = None
        QApplication.setOverrideCursor(Qt.CursorShape.WaitCursor)
        try:
            check_library_db(path)          # un file rovinato farebbe chiudere Calibre di colpo
            self.lib = Library(path)
        except Exception as e:
            back = None
            if previous:
                try:
                    back = Library(previous)       # riapro quella di prima
                except Exception:
                    back = None
            self.lib = back
            QApplication.restoreOverrideCursor()
            QMessageBox.critical(self, 'Errore', f'Impossibile aprire la libreria:\n{path}\n\n{e}'
                                 + ('\n\nResta aperta quella di prima.' if back else ''))
            if not back:
                self.lib_label.setText('Libreria non aperta (errore): usa '
                                       'Strumenti ▸ Cambia libreria…')
                self.lib_label.setToolTip(path)
                self.undo_stack = []
            self.reload()
            return
        QApplication.restoreOverrideCursor()
        if remember:
            cfg = load_json(CONFIG_FILE, {})
            cfg['library'] = path
            save_json(CONFIG_FILE, cfg)
        cal = calibre_library_from_prefs()
        differs = bool(cal) and os.path.realpath(cal) != os.path.realpath(path)
        self.other_label.setText(
            f'⚠  Stai lavorando su una libreria diversa da quella aperta in Calibre:\n{path}')
        self.other_box.setVisible(differs)
        self.undo_stack = load_undo_file().get(os.path.realpath(path), [])
        self.lib_label.setText(f'Libreria: {path}')
        self.lib_label.setToolTip(path)
        self.reload()

    def choose_library(self):
        path = QFileDialog.getExistingDirectory(self, 'Cartella della libreria Calibre')
        if path:
            same = os.path.realpath(path) == os.path.realpath(calibre_library_from_prefs() or '')
            if same:
                cfg = load_json(CONFIG_FILE, {})
                cfg.pop('library', None)
                save_json(CONFIG_FILE, cfg)
            self.open_library(path, remember=not same)

    def reload(self):
        self.tags_tab.reload()
        self.authors_tab.reload()
        self.books_tab.reload()
        self.clean_tab.reload()
        self.nat_tab.reload()
        self._gui_open = None
        self.check_calibre()

    def calibre_blocks(self):
        """Calibre aperto sulla stessa libreria che stiamo modificando?"""
        if not self.lib or not calibre_gui_running():
            return False
        cal = calibre_library_from_prefs()
        return not cal or os.path.realpath(cal) == os.path.realpath(self.lib.path)

    def check_calibre(self):
        running = self.calibre_blocks()
        if running == self._gui_open:
            return
        was_open = self._gui_open is True
        self._gui_open = running
        if running:
            self.banner.setText('⚠  Calibre è aperto sulla stessa libreria: modifiche bloccate '
                                '(sola consultazione). Chiudi Calibre per poter modificare.')
            self.banner_box.show()
        else:
            self.banner_box.hide()
            if was_open and self.lib:
                # Calibre è stato chiuso: rileggo la libreria, potrebbe essere cambiata
                QTimer.singleShot(0, lambda: self.open_library(self.lib.path))
        ok = not running and self.lib is not None
        for t in (self.tags_tab, self.authors_tab, self.books_tab, self.clean_tab,
                  self.nat_tab):
            t.set_writable(ok)
        self.update_undo_button()

    # -- Insync
    def poll_insync(self):
        """Controllo periodico di Insync senza bloccare la finestra (QProcess)."""
        if not insync_available() or getattr(self, '_insync_proc', None):
            return
        proc = QProcess(self)
        self._insync_proc = proc

        def done(*_):
            out = bytes(proc.readAllStandardOutput()).decode('utf-8', 'replace')
            m = re.search(r'Sync status:\s*(\S+)', out)
            self._insync_proc = None
            proc.deleteLater()
            self.update_insync_button(m.group(1).upper() if m else None, query=False)

        def timeout():
            if self._insync_proc is proc:       # non risponde: lo lascio perdere
                proc.kill()
        proc.finished.connect(done)
        proc.errorOccurred.connect(lambda err: done() if err ==
                                   QProcess.ProcessError.FailedToStart else None)
        QTimer.singleShot(8000, timeout)
        proc.start('insync', ['status'])

    def update_insync_button(self, state=None, query=True):
        if not insync_available():
            return
        if state is None and query:
            state = insync_state()
        self._insync_state = state
        if state == 'PAUSED':
            self.insync_btn.setText('▶ Riprendi Insync')
            self.insync_btn.setToolTip('Sincronizzazione in pausa: le modifiche al database '
                                       'non vengono caricate su Google Drive finché non la '
                                       'riprendi (si riprende da sola alla chiusura dell\'app, '
                                       'se l\'ha fermata l\'app).')
        elif state:
            self.insync_btn.setText('⏸ Pausa Insync')
            self.insync_btn.setToolTip(f'Insync sta sincronizzando (stato: {state}). '
                                       'Conviene metterlo in pausa mentre modifichi.')
        else:
            self.insync_btn.setText('Insync ?')
            self.insync_btn.setToolTip('Insync non risponde: forse non è avviato.')
        self.insync_btn.setEnabled(state is not None)

    def _remember_insync_pause(self, mine):
        """Segna su disco se la pausa è dell'app: così viene ripresa anche se l'app
        si è chiusa male (crash, PC spento) e Insync è rimasto in pausa."""
        self.insync_paused_by_me = mine
        cfg = load_json(CONFIG_FILE, {})
        if mine:
            cfg['insync_in_pausa_da_app'] = True
        else:
            cfg.pop('insync_in_pausa_da_app', None)
        save_json(CONFIG_FILE, cfg)

    def toggle_insync(self):
        if getattr(self, '_insync_state', None) == 'PAUSED':
            insync_command('resume')
            self._remember_insync_pause(False)
        elif insync_command('pause'):
            self._remember_insync_pause(True)
        self.update_insync_button()

    def pause_insync_at_startup(self):
        """Mette in pausa Insync se la libreria è nella cartella sincronizzata."""
        if not insync_available() or not self.lib or not under_insync(self.lib.path):
            self.update_insync_button()
            return
        if not load_json(CONFIG_FILE, {}).get('pausa_insync_automatica', True):
            self.update_insync_button()
            return
        state = insync_state()
        if state is None and getattr(self, '_insync_retries', 0) < 3:
            # Insync forse si sta ancora avviando (app aperta subito dopo il login)
            self._insync_retries = getattr(self, '_insync_retries', 0) + 1
            QTimer.singleShot(10000, self.pause_insync_at_startup)
        if state and state != 'PAUSED' and insync_command('pause'):
            self._remember_insync_pause(True)
            self.log('Insync messo in pausa all\'apertura')
            state = 'PAUSED'
        elif state == 'PAUSED' and load_json(CONFIG_FILE, {}).get('insync_in_pausa_da_app'):
            # pausa rimasta da una chiusura anomala dell'app: è ancora nostra
            self.insync_paused_by_me = True
            self.log('Insync era ancora in pausa dall\'ultima volta: verrà ripreso alla chiusura')
            self.statusBar().showMessage(
                'Insync era rimasto in pausa dall\'ultima volta (l\'app non si era chiusa '
                'bene): verrà ripreso alla chiusura.', 15000)
        self.update_insync_button(state)

    def insync_guard(self):
        """Prima di scrivere: se Insync non è in pausa sulla libreria sincronizzata,
        propone di metterlo in pausa. False = non scrivere."""
        if (getattr(self, '_insync_ok_session', False) or not insync_available()
                or not self.lib or not under_insync(self.lib.path)
                or not load_json(CONFIG_FILE, {}).get('pausa_insync_automatica', True)):
            return True
        state = insync_state()
        self.update_insync_button(state, query=False)
        if state == 'PAUSED':
            return True
        why = ('Insync non risponde (forse si sta ancora avviando)' if state is None
               else 'Insync sta sincronizzando la cartella della libreria')
        box = QMessageBox(QMessageBox.Icon.Warning, 'Insync attivo',
                          f'{why}: se scarica una versione di metadata.db mentre l\'app scrive, '
                          'le modifiche possono andare perse o creare un conflitto.\n\n'
                          'Conviene metterlo in pausa (verrà ripreso alla chiusura dell\'app).',
                          parent=self)
        pause = box.addButton('Metti in pausa e continua', QMessageBox.ButtonRole.AcceptRole)
        go = box.addButton('Continua senza pausa', QMessageBox.ButtonRole.DestructiveRole)
        box.addButton('Non fare niente', QMessageBox.ButtonRole.RejectRole)
        box.setDefaultButton(pause)
        box.exec()
        if box.clickedButton() is pause:
            if insync_command('pause') and insync_state() == 'PAUSED':
                self._remember_insync_pause(True)
                self.log('Insync messo in pausa prima di una modifica')
                self.update_insync_button('PAUSED', query=False)
                return True
            QMessageBox.warning(self, 'Insync', 'Non sono riuscito a mettere in pausa Insync: '
                                'modifica non fatta. Riprova tra poco.')
            self.update_insync_button()
            return False
        if box.clickedButton() is go:
            self._insync_ok_session = True      # non lo richiedo fino alla chiusura
            return True
        return False

    def resume_insync_if_mine(self):
        if not self.insync_paused_by_me:
            return
        if insync_state() == 'PAUSED':
            if not insync_command('resume'):
                return            # resta segnato: ci riprova alla prossima apertura
            self.log('Insync ripreso alla chiusura')
        self._remember_insync_pause(False)

    # -- contatto per Wikidata/Wikipedia
    def ask_contact(self, first_time=False):
        """Chiede (facoltativo) un indirizzo email da mettere nello User-Agent."""
        cfg = load_json(CONFIG_FILE, {})
        current = cfg.get('contatto', '')
        intro = ('Prima di cercare la nazionalità degli autori:\n\n' if first_time else '')
        text = (intro +
                'Wikidata e Wikipedia chiedono ai programmi di indicare un contatto. '
                'Senza, le ricerche vengono rallentate molto (anche minuti di attesa).\n\n'
                'Il contatto viene mandato solo a Wikidata e Wikipedia insieme alle '
                'ricerche, non è pubblico e resta salvato solo su questo computer.\n\n'
                'Per trovare l\'autore giusto vengono inviati a Wikidata e Wikipedia il suo '
                'nome e il titolo di un suo libro.\n\n'
                'Indirizzo email (facoltativo, lascia vuoto per non indicarlo):')
        while True:
            value, ok = QInputDialog.getText(self, 'Contatto per Wikidata', text,
                                             QLineEdit.EchoMode.Normal, current)
            if not ok:
                if first_time:      # non chiedere più: si cambia da Strumenti
                    cfg['contatto_chiesto'] = True
                    save_json(CONFIG_FILE, cfg)
                return
            value = value.strip()
            if not value or re.fullmatch(r'[^@\s]+@[^@\s]+\.[^@\s]+', value) or \
                    re.fullmatch(r'https?://\S+', value):
                break
            QMessageBox.warning(self, 'Contatto per Wikidata',
                                'Non sembra un indirizzo email valido. Riprova '
                                'o lascia il campo vuoto.')
            current = value
        cfg = load_json(CONFIG_FILE, {})
        cfg['contatto_chiesto'] = True
        if value:
            cfg['contatto'] = value
        else:
            cfg.pop('contatto', None)
        save_json(CONFIG_FILE, cfg)
        self.statusBar().showMessage(
            'Contatto per Wikidata salvato.' if value
            else 'Nessun contatto: le ricerche online potranno essere più lente.', 8000)

    # -- copia della libreria sul PC
    def update_backup_button(self):
        info = library_backup_info(self.lib.path) if self.lib else {}
        if info.get('quando'):
            when = datetime.fromisoformat(info['quando'])
            self.backup_btn.setToolTip(
                f"Ultimo backup della libreria: {when:%d/%m/%Y %H:%M}\n"
                f"Cartella: {library_backup_dest(self.lib.path)}\n"
                f"Si rifà da solo ogni {LIBRARY_BACKUP_DAYS} giorni, aggiornando la copia.")
        else:
            self.backup_btn.setToolTip('Nessun backup della libreria ancora fatto.')

    def start_library_backup(self, force=False):
        if not self.lib or self.backup_worker:
            return
        self.backup_worker = LibraryBackupWorker(self.lib.path, force)
        self.backup_worker.progress.connect(
            lambda n, t: self.statusBar().showMessage(f'Backup della libreria: {n} di {t} file…'))
        self.backup_worker.done.connect(self.library_backup_done)
        self.backup_btn.setEnabled(False)
        self.backup_btn.setText('Backup in corso…')
        self.statusBar().showMessage('Backup della libreria in corso…')
        self.backup_worker.start()

    def library_backup_done(self, ok, msg):
        self.backup_worker.wait()
        too_few = self.backup_worker.too_few
        question = self.backup_worker.question
        self.backup_worker = None
        self.backup_btn.setEnabled(True)
        self.backup_btn.setText('Backup libreria adesso…')
        self.update_backup_button()
        self.log(msg)
        self.statusBar().showMessage(msg, 15000)
        if too_few:
            if self.confirm(msg + '\n\n' + question):
                self.start_library_backup(force=True)
        elif not ok and not msg.startswith('Backup interrotto'):
            QMessageBox.warning(self, 'Backup della libreria', msg)

    def backup_library_now(self):
        if not self.lib:
            return
        info = library_backup_info(self.lib.path)
        last = (f"\nUltimo backup: {datetime.fromisoformat(info['quando']):%d/%m/%Y %H:%M}"
                if info.get('quando') else '')
        if self.confirm('Fare adesso la copia completa della libreria (libri e database) '
                        f'nella cartella\n{library_backup_dest(self.lib.path)}?\n\n'
                        'Vengono copiati solo i file nuovi o cambiati.' + last):
            self.start_library_backup()

    def report_broken_json(self):
        """Avvisa (dalla finestra, mai dai thread) dei file di impostazioni illeggibili."""
        if not broken_json_unreported:
            return
        items = []
        while broken_json_unreported:
            path, keep = broken_json_unreported.pop(0)
            items.append(f'• {os.path.basename(path)}' +
                         (f'\n   copia conservata: {keep}' if keep else ''))
            self.log(f'File illeggibile, ripartito da vuoto: {path} (copia: {keep or "non riuscita"})')
        QMessageBox.warning(
            self, 'File di impostazioni illeggibili',
            'Questi file dell\'app non si potevano leggere (forse modificati a mano con '
            'un errore) e sono ripartiti da vuoti:\n\n' + '\n'.join(items) +
            '\n\nIl contenuto originale è nella copia indicata: si può recuperare '
            'correggendola e rinominandola con il nome originale ad app chiusa.')

    def check_at_startup(self):
        self.report_broken_json()
        self.pause_insync_at_startup()
        self.update_backup_button()
        if self.lib and library_backup_due(self.lib.path):
            QTimer.singleShot(3000, self.start_library_backup)
        if not self.calibre_blocks():
            return
        box = QMessageBox(self)
        box.setIcon(QMessageBox.Icon.Warning)
        box.setWindowTitle('Calibre è aperto')
        box.setText('<b>Calibre è aperto sulla stessa libreria.</b>')
        box.setInformativeText(
            'Per modificare tag e autori Calibre va chiuso: se i due programmi lavorano '
            'insieme sullo stesso database, le modifiche potrebbero perdersi o rovinarlo.\n\n'
            'Vuoi chiudere Calibre adesso?')
        close_btn = box.addButton('Chiudi Calibre', QMessageBox.ButtonRole.AcceptRole)
        close_btn.setObjectName('primary')
        box.addButton('Continua in sola consultazione', QMessageBox.ButtonRole.RejectRole)
        quit_btn = box.addButton('Esci', QMessageBox.ButtonRole.DestructiveRole)
        box.setDefaultButton(close_btn)
        box.exec()
        if box.clickedButton() is close_btn:
            self.close_calibre()
        elif box.clickedButton() is quit_btn:
            QTimer.singleShot(0, self.close)

    def close_calibre(self):
        """Chiede a Calibre di chiudersi (come dal suo menu) e aspetta che finisca."""
        exe = shutil.which('calibre') or '/opt/calibre/calibre'
        try:
            subprocess.Popen([exe, '--shutdown-running-calibre'],
                             stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        except OSError as e:
            QMessageBox.warning(self, 'Calibre', f'Non riesco a chiudere Calibre: {e}\n'
                                'Chiudilo tu dal suo menu.')
            return
        QApplication.setOverrideCursor(Qt.CursorShape.WaitCursor)
        self.statusBar().showMessage('Chiusura di Calibre in corso…')
        deadline = time.time() + 25
        try:
            while time.time() < deadline and calibre_gui_running():
                QApplication.processEvents()
                time.sleep(0.2)
        finally:
            QApplication.restoreOverrideCursor()
        if calibre_gui_running():
            QMessageBox.warning(
                self, 'Calibre ancora aperto',
                'Calibre non si è chiuso (forse ha lavori in corso o una finestra aperta).\n'
                'Chiudilo tu: l\'app se ne accorge da sola entro pochi secondi.')
            self.statusBar().clearMessage()
            return
        self.statusBar().showMessage('Calibre chiuso: ora puoi modificare la libreria.', 8000)
        self.check_calibre()

    def update_undo_button(self):
        ok = bool(self.undo_stack) and self.lib is not None and not self._gui_open
        self.undo_btn.setEnabled(ok)
        self.undo_btn.setToolTip(f"Annulla: {self.undo_stack[-1]['desc']}"
                                 if self.undo_stack else 'Nessuna modifica da annullare')

    def read_only(self):
        if self.calibre_blocks():
            QMessageBox.warning(self, 'Calibre aperto',
                                'Chiudi Calibre prima di modificare la libreria.')
            self.check_calibre()
            return True
        return self.lib is None

    def confirm(self, text, details=None):
        """Chiede conferma; con details l'elenco completo va in «Mostra dettagli…»,
        che ha la barra di scorrimento (i testi lunghi non escono dallo schermo)."""
        box = QMessageBox(QMessageBox.Icon.Question, 'Conferma', text,
                          QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No, self)
        box.button(QMessageBox.StandardButton.Yes).setText('Sì, procedi')
        box.button(QMessageBox.StandardButton.No).setText('No')
        box.setDefaultButton(QMessageBox.StandardButton.No)    # Invio non conferma per sbaglio
        if details:
            box.setDetailedText(details)
        return box.exec() == QMessageBox.StandardButton.Yes

    # -- scrittura, annullamento e registro

    def log(self, text):
        os.makedirs(DATA_DIR, exist_ok=True)
        with open(LOG_FILE, 'a', encoding='utf-8') as f:
            f.write(f"{datetime.now():%Y-%m-%d %H:%M}  {text}\n")

    def save_undo(self):
        if not self.lib:
            return
        allu = load_undo_file()
        allu[os.path.realpath(self.lib.path)] = self.undo_stack[-MAX_UNDO:]
        save_json(UNDO_FILE, {'librerie': allu})

    def write(self, action, desc='Modifica'):
        if self.read_only() or not self.insync_guard():
            return
        try:
            dest = self.lib.backup()
        except Exception as e:
            QMessageBox.critical(self, 'Backup non riuscito',
                                 f'Modifica annullata: impossibile fare il backup.\n{e}')
            return
        QApplication.setOverrideCursor(Qt.CursorShape.WaitCursor)
        error = None
        try:
            before = self.lib.snapshot()
        except Exception as e:
            QApplication.restoreOverrideCursor()
            QMessageBox.critical(self, 'Errore', f'Modifica non fatta:\n{e}')
            return
        try:
            action(self.lib)
        except Exception as e:
            error = e                  # forse una parte è già stata scritta: la registro
        try:
            after = self.lib.snapshot()
        except Exception:
            after = before
        QApplication.restoreOverrideCursor()
        books = {}
        for field in BOOK_FIELDS:
            for bid, old in before.get(field, {}).items():
                if bid in after.get(field, {}) and after[field][bid] != old:
                    books.setdefault(str(bid), {})[field] = [old, after[field][bid]]
        sorts = {n: [old, after['sorts'][n]] for n, old in before['sorts'].items()
                 if n in after['sorts'] and after['sorts'][n] != old}
        # ordinamenti dei nomi spariti (rinominati o uniti): servono ad Annulla
        lost_sorts = {n: old for n, old in before['sorts'].items() if n not in after['sorts']}
        if error:
            desc += ' (non completata)'
        if books or sorts:
            self.undo_stack.append({'desc': desc, 'time': f'{datetime.now():%d/%m %H:%M}',
                                    'books': books, 'sorts': sorts, 'lost_sorts': lost_sorts})
            self.undo_stack = self.undo_stack[-MAX_UNDO:]
            self.save_undo()
            self.log(f'{desc}  ({n_libri(len(books))})')
        if error:
            done = (f'\n\nUna parte era già stata salvata ({n_libri(len(books))}): si può '
                    'annullare con «↶ Annulla ultima modifica».' if books or sorts else '')
            QMessageBox.critical(self, 'Errore', f'Modifica non riuscita:\n{error}{done}\n\n'
                                 f'Backup del database: {dest}')
        elif books:
            mod = 'modificato' if len(books) == 1 else 'modificati'
            self.statusBar().showMessage(f'Salvato: {desc} — {n_libri(len(books))} {mod}', 8000)
        elif sorts:
            self.statusBar().showMessage(f'Salvato: {desc} — ordinamento aggiornato', 8000)
        else:
            self.statusBar().showMessage(f'{desc}: niente da cambiare', 8000)
        self.reload()

    def undo(self):
        if not self.undo_stack or self.read_only() or not self.insync_guard():
            return
        rec = self.undo_stack[-1]
        n = len(rec['books'])
        if not self.confirm(f"Annullare l'ultima modifica?\n\n«{rec['desc']}»  ({rec['time']})\n"
                            f'Libri che tornano come prima: {n}'):
            return
        try:
            self.lib.backup()
        except Exception as e:
            QMessageBox.critical(self, 'Backup non riuscito', f'Annullamento fermato.\n{e}')
            return
        QApplication.setOverrideCursor(Qt.CursorShape.WaitCursor)
        skipped = 0
        try:
            cache = self.lib.cache
            existing = set(cache.all_book_ids())
            gone = set()
            for field in EDIT_ORDER:
                changes = {}
                for sbid, fields in rec['books'].items():
                    bid = int(sbid)
                    if field not in fields:
                        continue
                    old, new = fields[field]
                    if bid not in existing:
                        gone.add(bid)
                        continue
                    cur = field_to_json(field, cache.field_for(field, bid))
                    if cur == new:
                        changes[bid] = field_from_json(field, old)
                    elif cur != old:
                        skipped += 1   # cambiato da altri dopo la modifica: non tocco
                if changes:
                    cache.set_field(field, changes)
            skipped += len(gone)
            fix = {}
            for name, (old, new) in rec.get('sorts', {}).items():
                aid = cache.get_item_id('authors', name)
                if aid is not None and cache.author_data((aid,)).get(aid, {}).get('sort') == new:
                    fix[aid] = old
            for name, old in rec.get('lost_sorts', {}).items():
                aid = cache.get_item_id('authors', name)     # il nome è tornato con Annulla
                if aid is not None and cache.author_data((aid,)).get(aid, {}).get('sort') != old:
                    fix[aid] = old
            if fix:
                cache.set_sort_for_authors(fix)
        except Exception as e:
            QApplication.restoreOverrideCursor()
            QMessageBox.critical(self, 'Errore', f'Annullamento non riuscito:\n{e}')
            self.reload()
            return
        QApplication.restoreOverrideCursor()
        self.undo_stack.pop()
        self.save_undo()
        self.log(f"ANNULLATO: {rec['desc']}")
        msg = f"Annullato: {rec['desc']}"
        if skipped:
            msg += f' ({skipped} libri lasciati così perché modificati nel frattempo)'
            QMessageBox.information(self, 'Annulla', msg)
        self.statusBar().showMessage(msg, 8000)
        self.reload()

    def show_about(self):
        from html import escape
        try:
            from calibre.constants import __version__ as calibre_version
        except ImportError:
            calibre_version = '?'
        where = os.path.dirname(os.path.abspath(__file__))
        how = ('installata dal pacchetto' if where.startswith('/usr/')
               else 'avviata dalla cartella del progetto')
        lib = self.lib.path if self.lib else 'nessuna'
        home = os.path.expanduser('~')
        rows = [(k, v.replace(home, '~', 1) if v.startswith(home) else v) for k, v in (
            ('Libreria aperta', lib), ('Impostazioni', CONFIG_DIR),
            ('Backup e registro', DATA_DIR), ('Copia della libreria', LIBRARY_BACKUP_DIR))]
        table = ''.join(f'<tr><td style="padding-right:10px"><b>{escape(k)}</b></td>'
                        f'<td>{escape(v)}</td></tr>' for k, v in rows)
        d = QDialog(self)
        d.setWindowTitle('Informazioni')
        lay = QVBoxLayout(d)
        top = QHBoxLayout()
        icon = QLabel()
        icon.setPixmap(self.windowIcon().pixmap(64, 64))
        icon.setAlignment(Qt.AlignmentFlag.AlignTop)
        top.addWidget(icon)
        text = QLabel(
            f'<h3>Gestore Libreria</h3>'
            f'<p><b>Versione {APP_VERSION}</b> ({escape(how)})<br>'
            f'Calibre {escape(calibre_version)}</p>'
            '<p>Gestisce i libri di una libreria Calibre: copertine, dati, tag, autori e '
            'nazionalità.</p>'
            f'<p>Software libero, licenza GNU GPL v3 o successiva.<br>'
            f'<a href="{APP_URL}">Pagina del progetto</a> · '
            f'<a href="{APP_URL}/releases">Nuove versioni</a></p>'
            f'<table>{table}</table>')
        text.setTextFormat(Qt.TextFormat.RichText)
        text.setOpenExternalLinks(True)
        text.setTextInteractionFlags(Qt.TextInteractionFlag.TextBrowserInteraction)
        text.setMinimumWidth(480)
        top.addWidget(text, 1)
        lay.addLayout(top)
        bb = QDialogButtonBox()
        bb.addButton('Chiudi', QDialogButtonBox.ButtonRole.RejectRole)
        bb.rejected.connect(d.reject)
        lay.addWidget(bb)
        d.exec()

    def show_log(self):
        d = QDialog(self)
        d.setWindowTitle('Registro delle modifiche')
        d.resize(700, 480)
        lay = QVBoxLayout(d)
        lst = QListWidget()
        try:
            with open(LOG_FILE, encoding='utf-8') as f:
                lines = f.read().splitlines()
        except OSError:
            lines = []
        lst.addItems(list(reversed(lines[-500:])) or ['Nessuna modifica registrata.'])
        lay.addWidget(lst)
        lay.addWidget(QLabel(f'Modifiche che si possono ancora annullare: {len(self.undo_stack)}'
                             f'  •  Backup del database in: {BACKUP_DIR}'))
        bb = QDialogButtonBox(QDialogButtonBox.StandardButton.Close)
        bb.rejected.connect(d.reject)
        lay.addWidget(bb)
        d.exec()

    def show_books_of(self, author):
        self.books_tab.show_combo.setCurrentIndex(0)
        self.books_tab.tag_combo.setCurrentIndex(0)
        self.books_tab.search.setText(author)
        self.tabs.setCurrentWidget(self.books_tab)

    def closeEvent(self, ev):
        if self.backup_worker:
            self.backup_worker.stop()
            self.backup_worker.wait(15000)
        self.resume_insync_if_mine()
        self.nat_tab.shutdown()
        if self.lib:
            self.lib.close()
        super().closeEvent(ev)


def main(argv):
    path = None
    if '--library' in argv[:-1]:
        path = argv[argv.index('--library') + 1]
    path = path or load_json(CONFIG_FILE, {}).get('library') or calibre_library_from_prefs()
    # Il primo argomento dà il nome WM_CLASS alla finestra: così la barra
    # delle applicazioni la associa al lanciatore gestore-calibre.desktop.
    app = QApplication.instance() or QApplication(['gestore-calibre'])
    app.setApplicationName(APP_NAME)
    app.setApplicationVersion(APP_VERSION)
    app.setDesktopFileName('gestore-calibre')
    app.setStyle('Fusion')
    app._it_buttons = ItalianButtons(app)
    app.installTranslator(app._it_buttons)
    app.setStyleSheet(STYLE)
    apply_palette(app)
    icon_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'icona.svg')
    if os.path.exists(icon_path):
        app.setWindowIcon(QIcon(icon_path))
    w = MainWindow(path)
    w.show()
    QTimer.singleShot(400, w.check_at_startup)
    return app.exec()


if __name__ == '__main__':
    sys.exit(main(sys.argv))
