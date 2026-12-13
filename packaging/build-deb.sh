#!/bin/sh
# Crea il pacchetto di installazione .deb (Linux Mint, Ubuntu, Debian).
# Uso: packaging/build-deb.sh            -> dist/gestore-calibre_<versione>_all.deb
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
SRC=$(dirname "$HERE")
# la versione è scritta una volta sola, nel programma (APP_VERSION)
VERSION=$(sed -n "s/^APP_VERSION = '\([0-9.]*\)'.*/\1/p" "$SRC/gestore_calibre.py")
[ -n "$VERSION" ] || { echo "APP_VERSION non trovata" >&2; exit 1; }
OUT="$SRC/dist"
BUILD=$(mktemp -d)
trap 'rm -rf "$BUILD"' EXIT
ROOT="$BUILD/gestore-calibre"

install -Dm644 "$SRC/gestore_calibre.py" "$ROOT/usr/share/gestore-calibre/gestore_calibre.py"
install -Dm644 "$SRC/icona.svg"          "$ROOT/usr/share/gestore-calibre/icona.svg"
install -Dm644 "$SRC/README.md"          "$ROOT/usr/share/doc/gestore-calibre/README.md"
install -Dm644 "$SRC/LICENSE"            "$ROOT/usr/share/doc/gestore-calibre/LICENSE"
install -Dm755 "$HERE/gestore-calibre"   "$ROOT/usr/bin/gestore-calibre"
install -Dm644 "$HERE/gestore-calibre.desktop" \
    "$ROOT/usr/share/applications/gestore-calibre.desktop"
install -Dm644 "$SRC/icona.svg" "$ROOT/usr/share/icons/hicolor/scalable/apps/gestore-calibre.svg"
for s in 16 24 32 48 64 128 256; do
    install -Dm644 "$HERE/icons/gestore-calibre-$s.png" \
        "$ROOT/usr/share/icons/hicolor/${s}x${s}/apps/gestore-calibre.png"
done

SIZE=$(du -sk "$ROOT/usr" | cut -f1)
mkdir -p "$ROOT/DEBIAN"
cat > "$ROOT/DEBIAN/control" <<CTRL
Package: gestore-calibre
Version: $VERSION
Section: utils
Priority: optional
Architecture: all
Installed-Size: $SIZE
Maintainer: urumma <201290016+urumma@users.noreply.github.com>
Description: Gestore di tag e autori per le librerie di Calibre
 App desktop per rinominare, unire e pulire tag e autori di una libreria
 Calibre, aggiungere la nazionalità degli autori come tag, con annulla,
 backup del database e copia periodica della libreria.
 Richiede Calibre (https://calibre-ebook.com), che fornisce Python e Qt.
 Licenza: GPL-3.0-or-later.
CTRL
cat > "$ROOT/DEBIAN/postinst" <<'POST'
#!/bin/sh
set -e
if [ "$1" = configure ]; then
    command -v gtk-update-icon-cache >/dev/null 2>&1 && \
        gtk-update-icon-cache -q -t -f /usr/share/icons/hicolor || true
    command -v update-desktop-database >/dev/null 2>&1 && \
        update-desktop-database -q /usr/share/applications || true
fi
POST
cp "$ROOT/DEBIAN/postinst" "$ROOT/DEBIAN/postrm"
sed -i 's/if \[ "$1" = configure \]; then/if [ "$1" = remove ] || [ "$1" = purge ]; then/' "$ROOT/DEBIAN/postrm"
chmod 755 "$ROOT/DEBIAN/postinst" "$ROOT/DEBIAN/postrm"

mkdir -p "$OUT"
fakeroot dpkg-deb --build -Zxz "$ROOT" "$OUT/gestore-calibre_${VERSION}_all.deb" >/dev/null
echo "$OUT/gestore-calibre_${VERSION}_all.deb"
