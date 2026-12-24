#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
case "${1:-all}" in
    main|all) mode="${1:-all}" ;;
    *) echo "Usage: sh verify.sh [main|all]" >&2; exit 2 ;;
esac

python3 -B tools/catalogue.py --main
python3 -B tools/audit.py --sources
python3 -B tools/library_sources.py
python3 -Bu tools/build.py --jobs "${JOBS:-2}"
mkdir -p .build/audit
sh tools/lean.sh --run tools/Replay.lean inventory/imports.txt RampSingleBand.from_binary_tables tools/used.txt tools/excluded.txt inventory/extra.txt
sh tools/lean.sh --run tools/Declarations.lean inventory/imports.txt .build/audit/full
sh tools/lean.sh --run tools/Declarations.lean inventory/integer.txt .build/audit/integer
python3 -B tools/audit.py
sh tools/lean.sh --run tools/SourceCommands.lean inventory/imports.txt .build/audit/commands.tsv
python3 -B tools/check_sources.py

if [ "$mode" = all ]; then
    python3 -Bu tools/verify_aux.py all
fi
