#!/usr/bin/env sh
# SPDX-License-Identifier: Apache-2.0
# Build omega-aegis from pure seeded Omega (OM-2) on macOS Apple Silicon (a64macos) or Linux AArch64 (a64linux).
set -eu

ROOT="$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)"
mkdir -p "$ROOT/build" "$ROOT/bin"

UNITS="
$ROOT/om/00_common.om
$ROOT/om/10_m127_field.om
$ROOT/om/20_dm127_mac.om
$ROOT/om/30_helix1024.om
$ROOT/om/40_shamir.om
$ROOT/om/50_aegis_vault.om
$ROOT/om/60_cli.om
"

OS="$(uname -s)"
TARGET="${1:-auto}"
if [ "$TARGET" = "auto" ]; then
    if [ "$OS" = "Darwin" ]; then
        TARGET="a64macos"
    else
        TARGET="a64linux"
    fi
fi

SRC_COMBINED="$ROOT/build/omega_aegis_${TARGET}.om"
: > "$SRC_COMBINED"
if [ "$TARGET" = "a64macos" ]; then
    printf 'target a64macos\n' >> "$SRC_COMBINED"
fi
for u in $UNITS; do
    cat "$u" >> "$SRC_COMBINED"
done

if [ "$TARGET" = "a64macos" ]; then
    OMC="${OMC:-$HOME/.local/bin/omc}"
    OUT="$ROOT/bin/omega-aegis-macos"
else
    OMC="${OMC:-$HOME/canon/omega-mv/seed/out/omc}"
    OUT="$ROOT/bin/omega-aegis-linux"
fi

if [ ! -x "$OMC" ]; then
    echo "ERROR: omc compiler not found or not executable: $OMC" >&2
    exit 1
fi

TMP_OUT="${OUT}.tmp"
"$OMC" < "$SRC_COMBINED" > "$TMP_OUT"
chmod +x "$TMP_OUT"
if [ "$TARGET" = "a64macos" ]; then
    codesign -s - -f "$TMP_OUT" >/dev/null 2>&1
fi
mv -f "$TMP_OUT" "$OUT"

BYTES="$(wc -c < "$OUT" | tr -d ' ')"
echo "BUILT target=$TARGET bin=$OUT bytes=$BYTES omc=$OMC"
