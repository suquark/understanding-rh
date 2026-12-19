"""Verify link colours, ink outside diagrams and all rendered PDF link annotations."""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from math import ceil, floor
import re
from subprocess import PIPE, Popen, check_output
from pypdf import PdfReader
from paper_test import body, figures, labelled_pages, pdf, preamble

definitions = re.findall(r"\\definecolor\{(\w+)\}\{HTML\}\{(\w+)\}", preamble)
colours = dict(definitions)
assert len(colours) == len(definitions)
assert colours == dict(links="104F9E", accent="00635F"), colours
assert "colorlinks=true" in preamble and "hidelinks" not in preamble
for kind in ("link", "cite", "url", "file"):
    choices = re.findall(r"\b" + kind + r"color\s*=\s*(\w+)", preamble)
    if kind == "file" and not choices:
        continue
    assert choices == ["links"], (kind, choices)
red0, green0, blue0 = bytes.fromhex(colours["links"])
ratio = (green0-red0)/(blue0-red0)
panels = r"(?:\\pic\{|\\begin\{tikzpicture\}).*?(?:\\stoppic|\\end\{tikzpicture\})"
contents = re.findall(panels, body, re.S)
embedded_midpoints = len(contents) == len(figures)+1
assert len(contents) == len(figures) or embedded_midpoints, (len(contents), len(figures))
if embedded_midpoints:
    assert sum(r"\coordinate (A) at (1.7,0)" in t for t in contents) == 1
rest = re.sub(panels, "", body, flags=re.S)
assert not re.search(r"\\(?:te|orng|nav|textcolor|colorbox|colorlet|definecolor)\b",rest)
assert not re.search(r"\\color\{(?!graytext|black|ink)",rest)
assert not re.search(r"\\hypersetup\{[^}]*color", body)
print(f"Checked inks outside {len(contents)} diagrams in the loaded TeX files.")

def check_link(rgb, w, h, rect, pg):
    # At 72 dpi a PDF point is one pixel. Poppler starts at the upper left.
    x0, y0, x1, y1 = map(float, rect)
    a, b = max(0, floor(x0)), min(w, ceil(x1))
    c, d = max(0, h-ceil(y1)), min(h, h-floor(y0))
    assert a < b and c < d, (pg, rect)
    # Channel-difference ratios survive blending with a neutral background.
    for y in range(c, d):
        for i in range(3*(w*y+a), 3*(w*y+b), 3):
            red, green, blue = rgb[i:i+3]
            if blue-red > 20 and abs(green-red-ratio*(blue-red)) < .055*(blue-red)+1:
                return a, b, c, d
    raise AssertionError(("link has no visible blue text", pg, rect))

pages = labelled_pages()
figpages = {pages[key] for key in figures}
if embedded_midpoints:
    if "pic:midpoints" in pages:
        figpages.add(pages["pic:midpoints"])
    else:
        # An older draft has an unnumbered, unlabelled in-line diagram.
        text = check_output(["pdftotext", "-layout", str(pdf), "-"], text=True)
        hits = [i for i,t in enumerate(text.split(chr(12)),1)
                if "The inner diagonals translate the outer sides" in " ".join(t.split())]
        assert len(hits) == 1, "Label the in-line drawing pic:midpoints"
        figpages.add(hits[0])
doc = PdfReader(pdf)
count = 0
with Popen(["pdftoppm","-r","72",str(pdf)], stdout=PIPE) as process:
    stream = process.stdout
    for pg, page in enumerate(doc.pages, 1):
        assert stream.readline().strip() == b"P6", pg
        w, h = map(int, stream.readline().split())
        assert stream.readline().strip() == b"255"
        rgb = bytearray(stream.read(3*w*h))
        assert len(rgb) == 3*w*h
        boxes = []
        annotations = page.get("/Annots")
        for entry in annotations.get_object() if annotations else []:
            item = entry.get_object()
            if item.get("/Subtype") == "/Link":
                boxes.append(check_link(rgb, w, h, item["/Rect"], pg))
                count += 1
        if pg not in figpages:
            # Allow two pixels for glyphs extending outside their advance width.
            for a, b, c, d in boxes:
                a, b = max(0, a-2), min(w, b+2)
                for y in range(max(0, c-2), min(h, d+2)):
                    rgb[3*(w*y+a):3*(w*y+b)] = bytes(3*(b-a))
            assert rgb[::3] == rgb[1::3] == rgb[2::3], ("unexpected colour", pg)
    assert not stream.read(1) and process.wait() == 0
assert count >= len(figures)
print("Visible blue text in all %d link regions on the %d rendered pages." % (count, len(doc.pages)))
