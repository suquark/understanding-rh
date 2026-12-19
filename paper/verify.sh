#!/bin/sh
# Check the printed paper and its links to the formal proofs.
set -eu
cd "$(dirname "$0")"
export PYTHONHASHSEED=0 PYTHONUTF8=1
unset PYTHONOPTIMIZE
case "${1:-}" in
    ""|--exact) ;;
    *) echo "Usage: sh paper/verify.sh [--exact]" >&2; exit 2 ;;
esac
test "$#" -le 1
sh source/verify.sh
"${PYTHON:-python3}" -B correspondence.py
if [ "${1:-}" = --exact ]; then
    cmp source/build/paper.pdf ordinary-rh.pdf
    cmp source/build/SECTIONS.md source/SECTIONS.md
    echo "The PDF and the section report are byte-identical to the distributed files."
fi
