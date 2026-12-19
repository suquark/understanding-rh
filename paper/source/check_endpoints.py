"""Read the assembled source and the actual PDF. Check interfaces in proof order."""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from fractions import Fraction as F
from subprocess import check_output
import re
from pypdf import PdfReader
from paper_test import body, figures, labelled_pages, pdf, pieces

pages = labelled_pages()
declared = re.findall(r"\\label\{([^}]+)\}",body) + figures
# The two regular figure environments have ordinary labels as well.
assert set(declared) <= pages.keys(), set(declared) - pages.keys()
refs = lambda t: set(re.findall(r"\\(?!href)[A-Za-z]*ref\{([^}]+)\}",t)) - {"#1"}
assert refs(body) <= pages.keys(), refs(body) - pages.keys()
assert body.count(r"\appendix") == 1
assert body.index(r"\label{sec:recovery}") < body.index(r"\appendix") < body.index(r"\label{sec:scope}")

def ordered(keys):
    entries = keys.split()
    positions = [body.index(r"\label{"+key+"}") for key in entries]
    assert positions == sorted(positions), entries
    folios = [pages[key] for key in entries]
    assert folios == sorted(folios), list(zip(entries,folios))

ordered("""sec:series-start th:rh sec:opening th:moving sec:rows sec:finite-crossing
sec:rows-reflection sec:mirror-prefix sec:motion sec:height sec:depth th:prefix cor:prefix
sec:sectors sec:k8-digit sec:assembly sec:finite-tags sec:k9-input sec:finite-activation
sec:sensors sec:extraction th:upper sec:finite-test eq:test-fail sec:mixture th:weighted
sec:moments cor:translated sec:poles th:radius sec:recovery sec:scope""")
for key, required in [
    ("k8rows", "eq:recoveredpressure eq:pressureupper cor:prefix"),
    ("search", "th:prefix cor:prefix th:upper eq:lowpressure eq:highpressure "
               "eq:k8-digitresult eq:integer eq:excess th:moving"),
    ("mixture", "th:moving lem:affine"),
    ("moments", "th:weighted eq:integer"),
    ("radius", "th:moving cor:translated eq:wave th:rh eq:radius-series")]:
    lacking = set(required.split()) - refs(pieces[key])
    assert not lacking, (key, lacking)
# The numerical illustration can cite RH. It must not provide a lemma to the proof.
later = set(re.findall(r"\\label\{([^}]+)\}",pieces["recovery"]))
proof_end = r"\begin{proof}[Proof of Theorem~\ref{th:rh}]"
assert body.count(proof_end) == 1
assert body.index(r"\label{th:radius}") < body.index(proof_end) < body.index(r"\label{sec:recovery}")
for proof in re.findall(r"\\begin\{proof\}(.*?)\\end\{proof\}", body.split(proof_end)[0], re.S):
    assert not refs(proof) & later

# In the comparison it suffices to use c>=8 and delta<1/33.
delta = F(1,33)
assert F(11*8,12)-4 == F(10,3) > F(3,2)+2*delta
assert F(11*8,12)-4-F(1,128)-2-7*delta > 0
search = "".join(pieces["search"].split())
for fragment in (r"E=L_T(x)+11nc/12-1-n/128",r"n(11c/12-4-1/128)-2-7\delta",
                 r"\widehatY_U(x)+4\delta\lea(x)",r"\widehatY+5r/2<\widehatY+3r"):
    assert fragment in search, fragment

printed = check_output(["pdftotext","-layout",str(pdf),"-"], text=True).strip().split(chr(12))
assert len(printed) == len(PdfReader(pdf).pages)
assert all(1 <= p <= len(printed) for p in pages.values())
assert all(p.strip() and "??" not in p for p in printed)
for i,p in enumerate(printed,1):
    if len(p.strip()) <= 320:
        # A lone bibliography entry may occupy the last page.
        assert i == len(printed) and "References" in p and re.search(r"\[\d+\]",p), i
assert "Proof of Theorem" in " ".join(printed[pages["th:radius"]-1:pages["sec:recovery"]])
print(f"Proof order, pressure margins, {len(pages)} labels and {len(printed)} pages checked.")
