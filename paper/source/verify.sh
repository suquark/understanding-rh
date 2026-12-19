#!/bin/sh
# Build and test the manuscript in isolation. No Lean installation is needed.
set -eu
cd "$(dirname "$0")"
export PYTHONHASHSEED=0 PYTHONUTF8=1
unset PYTHONOPTIMIZE
py=${PYTHON:-python3}
"$py" -B -c 'import sys, pypdf
if not __debug__: sys.exit("Run Python with assertions enabled")
print("Python", sys.version.split()[0], "pypdf", pypdf.__version__)'
sh run.sh
"$py" -B audit.py
count=0
for f in check_*.py; do
    echo "--- $f"
    "$py" -B "$f"
    count=$((count + 1))
done
test "$count" = 20
"$py" -B measure.py >build/SECTIONS.md
echo "Completed $count scripts and checked the page allocation."
