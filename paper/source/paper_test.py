"""Shared inputs for checks that compare the manuscript, its PDF and recalculations."""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

import os
from pathlib import Path
import re

here = Path(__file__).resolve().parent
source = Path(os.environ.get("PAPER_SOURCE", here)).resolve()
stem = os.environ.get("PAPER_MAIN", "paper")
build = Path(os.environ.get("PAPER_BUILD", source / "build")).resolve()
pdf = build / (stem + ".pdf")
auxpath = build / (stem + ".aux")
pieces = {}

def expand(name):
    key = name.removesuffix(".tex")
    assert key not in pieces, ("Repeated input or cycle", key)
    text = (source / (key + ".tex")).read_text(encoding="utf8")
    # Preserve escaped percent signs. Discard inactive TeX after a comment.
    text = re.sub(r"(?<!\\)%[^\n]*", "", text)
    pieces[key] = text
    return re.sub(r"\\input\{([^{}]+)\}", lambda m: expand(m[1]), text)

tex = expand(stem)
preamble, body = tex.split(r"\begin{document}")
body, after = body.split(r"\end{document}")
assert not after.strip(), "Inactive content after the end of the document"
figures = re.findall(r"\\(?:art|label)\{(fig:[^}]+)\}", body)
core_figures = """prime-slide chords crossing binaryband gap-chords exponentrange merge
clip packets countcheck aperture topdigit angular fork tilts windows fastpath orders clock
profile carrygrid facet finite-test""".split()

def labelled_pages():
    aux = auxpath.read_text(encoding="utf8")
    entries = re.findall(r"\\newlabel\{([^}]+)\}\{\{([^}]*)\}\{(\d+)\}", aux)
    pages = {key: int(page) for key, number, page in entries}
    assert len(pages) == len(entries), "Repeated labels in the typeset document"
    figentries = [(key, number) for key, number, page in entries if key.startswith("fig:")]
    assert set("fig:" + x for x in core_figures) <= set(figures)
    assert figentries == [(key, str(i)) for i, key in enumerate(figures, 1)], (figentries, figures)
    return pages
