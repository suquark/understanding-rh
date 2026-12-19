#!/bin/sh
# Review the integer-comparison proof, optionally with all construction checks.
set -eu
cd "$(dirname "$0")"
case "${1:-}" in
    ""|--theorem) ;;
    *) echo 'Usage: sh verify.sh [--theorem]' >&2; exit 2 ;;
esac
test "$#" -le 1
export PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1
unset PYTHONOPTIMIZE
mkdir -p .build
python3 tools/entrypoints.py
if [ "${1:-}" = --theorem ]; then
    python3 tools/build.py --jobs "${JOBS:-3}" RH.Theorem
else
    # The roots are module names read from the checked construction registry.
    python3 tools/build.py --jobs "${JOBS:-3}" $(cat .build/roots)
fi
export STAGE="$PWD/.build/main/lib"
run () {
    name=$1
    shift
    if ! sh tools/lean.sh "$@" >".build/$name.log" 2>&1; then
        cat ".build/$name.log"
        exit 1
    fi
    tail -n 8 ".build/$name.log"
}
run target tools/Verification/Target.lean
run replay-integer --run tools/Replay.lean .build/integer.modules integer
if [ "${1:-}" = --theorem ]; then
    echo 'Verified the theorem.'
    exit 0
fi
run manuscript tools/Verification/Manuscript.lean
run prime-coefficient tools/Verification/PrimeCoefficient.lean
run examples tools/Verification/Examples.lean
run columns tools/Verification/Columns.lean
python3 tools/column_tests.py >.build/column-tests.log
run bit-fee tools/Verification/BitFee.lean
python3 tools/crossing_example.py .build/examples.log >.build/crossing-example.log
head -n 1 .build/crossing-example.log
run runtime tools/Verification/Runtime.lean
run live --run tools/Declarations.lean .build/union.modules .build/live
python3 tools/index.py
run replay-union --run tools/Replay.lean .build/union.modules union .build/extra.names
echo 'Verified the theorem, the supplementary declarations and the construction inventory.'
