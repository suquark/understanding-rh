"""Verify link colours, ink outside diagrams and all rendered PDF link annotations."""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from math import ceil, floor
import re
from subprocess import PIPE, Popen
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
numbered = [t for t in contents if t.startswith(r"\pic{")]
inline = [t for t in contents if t.startswith(r"\begin{tikzpicture}")]
assert len(numbered) == len(figures), (len(numbered), len(figures))
assert not inline, "Every drawing should be in a numbered panel"
panels_by_label = dict(zip(figures,numbered))
assert r"\draw[pathstep] (28,28)--(42,14)" in panels_by_label["fig:power-grids"]
assert r"\ifnum\j=3 \filldraw[fill=accent" in panels_by_label["fig:power-widths"]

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
assert "pic:midpoints" not in pages


def check_grid_ink(rgb,w,h):
    # Recover the origins from the horizontal run of the first arrow.
    ink = bytes(int(g-r>=35 and g>=b) for r,g,b in zip(rgb[::3],rgb[1::3],rgb[2::3]))
    unit = 72/72.27
    for row in range(h):
        for run in re.finditer(b"\x01{21,26}",ink[w*row:w*(row+1)]):
            cx = run.start()
            def near(x,y,kind,radius=2):
                a,b = round(cx+unit*x),round(row-unit*y)
                for j in range(max(0,b-radius),min(h,b+radius+1)):
                    for i in range(max(0,a-radius),min(w,a+radius+1)):
                        k = j*w+i
                        if kind=="accent" and ink[k]: return True
                        if kind=="dark" and max(rgb[3*k:3*k+3])<110: return True
                        if kind=="light" and 192<=min(rgb[3*k:3*k+3])<=max(rgb[3*k:3*k+3])<=224: return True
                return False
            if not all(near(x,y,"accent") for x,y in
                       [(13,0),(40,0),(54,13),(295,7),(309,21),(323,21)]): continue
            if not all(near(x+u,y+v,"accent",1) for x,y in ((54,27),(330,14))
                       for u,v in ((3,0),(-3,0),(0,3),(0,-3))): continue
            if not all(near(27*a,27*b,"dark") and near(288+14*(a+b),14*(a-b),"dark")
                       for a in range(-2,3) for b in range(-2,3) if (a,b)!=(2,1)): continue
            if all(near(288+14*r,14*s,"light") for r,s in ((-4,4),(4,-4),(1,2),(-2,1))):
                return
    raise AssertionError("Missing grid point, visible path or marked pair")


def check_width_ink(rgb,w,h):
    # Find the five accent dots of y_3. Check the centres of all 288
    # printed circles against their column counts, including empty cells.
    unit=72/72.27
    dx,dy=65*unit/6,56*unit/4
    ink=bytes(int(g-r>=35 and g>=b) for r,g,b in zip(rgb[::3],rgb[1::3],rgb[2::3]))
    columns=[10,6,4,3,3,2,2]+[1]*6+[0]*11
    def tone(x,y):
        return tuple(rgb[3*(w*round(y)+round(x))+k] for k in range(3))
    for y in range(130,h-40):
        for run in re.finditer(b"\x01{3,6}",ink[w*y:w*(y+1)]):
            x=(run.start()+run.end()-1)/2
            if x+23*dx>=w-2:continue
            if not all(ink[w*y+round(x+i*dx)] for i in range(5)):continue
            def filled(x,y):
                # A solid dot has a dark core. On a hollow dot the
                # outline can touch one or two pixels of this small box.
                return sum(max(tone(x+u,y+v))<125 for u in (-1,0,1) for v in (-1,0,1)) >= 5
            for b in (y,y+1,y+.5,y+1.5,y-1):
                if all(filled(x+i*dx,b+(2-j)*dy)==(j<n)
                        for i,n in enumerate(columns) for j in range(12)):
                    return
    raise AssertionError("Missing or misplaced printed midpoint or highlight")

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
        if pg == pages["fig:power-grids"]:
            check_grid_ink(rgb,w,h)
        if pg == pages["fig:power-widths"]:
            check_width_ink(rgb,w,h)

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
