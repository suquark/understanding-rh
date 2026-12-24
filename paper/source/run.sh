#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p build
# Figure bookmarks use page numbers from the previous pass. Never mix editions.
if test -f build/paper.aux; then
  mv build/paper.aux build/previous.aux
fi
if test -f build/paper.toc; then
  mv build/paper.toc build/previous.toc
fi
export SOURCE_DATE_EPOCH=1797379200
for pass in 1 2 3; do
  pdflatex -no-shell-escape -recorder -halt-on-error -file-line-error -interaction=nonstopmode \
    -output-directory=build paper.tex >build/run.log || { tail -24 build/run.log; exit 1; }
done
if grep -E 'Overfull|LaTeX Warning|pdfTeX warning|Package .* Warning|Missing character:' build/run.log; then
  echo "See build/run.log" >&2
  exit 1
fi
grep 'Output written' build/run.log
