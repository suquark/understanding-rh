#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
if [ -z "${LEAN_SYSROOT:-}" ]; then LEAN_SYSROOT=$(lean --print-prefix); fi
export LEAN_SYSROOT
export PATH="$LEAN_SYSROOT/bin:$PATH"
mathlib="${RH_MATHLIB:-$PWD/.lake/packages/mathlib}"
test -f "$mathlib/.lake/build/lib/lean/Mathlib/NumberTheory/LSeries/RiemannZeta.olean" || {
    echo "Set RH_MATHLIB to a compiled mathlib checkout for the pinned Lean toolchain" >&2
    exit 2
}
export LEAN_PATH="${STAGE:-$PWD/.build/main/lib}:$mathlib/.lake/build/lib/lean"
for package in Cli LeanSearchClient Qq aesop batteries importGraph plausible proofwidgets; do
    for base in "$mathlib"/.lake/packages "$PWD"/.lake/packages; do
        path="$base/$package/.lake/build/lib/lean"
        [ -d "$path" ] || continue
        LEAN_PATH="$LEAN_PATH:$path"
        break
    done
done
export LEAN_NUM_THREADS=1
case "$(uname -s)" in
    Darwin) exec python3 -B tools/lean_guard.py "$@" ;;
    *) exec lean -j1 --memory=8192 -DautoImplicit=false "$@" ;;
esac
