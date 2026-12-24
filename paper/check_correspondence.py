"""Check the v2 source index against the saved Lean traces and the printed labels.

Run after sh paper/source/verify.sh to include the new page and label checks.
The meanings of the statements and the scope classifications require human review.
"""
import csv
import hashlib
import json
import re
from collections import Counter
from pathlib import Path

if not __debug__:
    raise SystemExit("Use Python with assertions enabled.")

paper = Path(__file__).resolve().parent
root = paper.parent
checks = root / "checks"
inventory = root / "inventory"


def table(file):
    with file.open(encoding="utf8", newline="") as handle:
        return list(csv.DictReader(handle, delimiter="\t"))


def index(file, key):
    rows = table(file)
    result = {r[key]: r for r in rows}
    assert len(result) == len(rows), file
    return result


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def closure(name, entries):
    data = index(checks / (name + "-dependencies.tsv"), "declaration")
    assert {k for k, r in data.items() if not r["one_caller"]} == entries
    # Each saved parent must lead to one of the designated conclusions.
    done = set(entries)
    for decl in data:
        trail = set()
        current = decl
        while current not in done:
            assert current not in trail, (name, decl, current)
            trail.add(current)
            current = data[current]["one_caller"]
        done.update(trail)
    return data


rh = "RampSingleBand.from_binary_tables"
witnesses = {"Disk.Binary.ordinary_prime_bins", "Disk.Binary.shifted_prime_bins"}
arithmetic = closure("integer", {"RampSingleBand.checked"})
proof = closure("rh", {rh})
joint = closure("joint", witnesses | {rh})
assert arithmetic.keys() < proof.keys() < joint.keys()
assert not witnesses & proof.keys()
assert not set((root / "tools/excluded.txt").read_text().split()) & joint.keys()
assert set((root / "tools/used.txt").read_text().split()) <= joint.keys()
assert all(not n.startswith(("Permuted.", "LineCriterion.", "TicketInput.", "Disk.Recovery."))
           for n in joint)
for suffix in ("digit_cut", "bit_of_total", "carry_update", "append_bit", "actual_word",
               "read_all", "step", "digit_bound", "from_bits"):
    assert "UniformDigits.Whole." + suffix in arithmetic, suffix
for suffix in ("actual_bit", "write_update", "complete", "complete_paper", "radix"):
    assert "UniformDigits.Whole." + suffix not in joint, suffix
print("Integer criterion, RH, RH with witnesses", len(arithmetic), len(proof), len(joint))

manifest = json.loads((inventory / "sources.json").read_text())
receipts = index(checks / "build.tsv", "module")
assert receipts.keys() == manifest.keys()
for mod, record in manifest.items():
    assert record["file"] == mod.replace(".", "/") + ".lean"
    assert digest(root / record["file"]) == record["sha256"] == receipts[mod]["source_sha256"], mod
aux = index(inventory / "auxiliary.tsv", "path")
for path, record in aux.items():
    assert digest(root / path) == record["sha256"], path
print("Matched source digests for", len(manifest), "main and", len(aux), "additional files")

anchors = index(paper / "anchors.tsv", "label")
supp = {}
for r in table(paper / "supplementary-links.tsv"):
    key = (r["label"], r["declaration"])
    assert key not in supp and r["label"] in anchors and r["source"] in aux, key
    line = (root / r["source"]).read_text().splitlines()[int(r["line"]) - 1]
    assert r["declaration"].split(".")[-1] in line, (key, line)
    supp[key] = r

# A matching line in a different chapter cannot substitute for this entry.
links = {}
for path in (paper / "map").glob("*.md"):
    for line in path.read_text().splitlines():
        if not line.startswith("| ["):
            continue
        match = re.match(r"^\| \[([^]]+)\]\(\.\./source/([^#]+)#L(\d+)\)", line)
        assert match and match.groups() not in links, line
        links[match.groups()] = line

assert len(links) == len(anchors)
scopes = Counter()
result_numbers = set()
examples = set()
equations = set()
for label, row in anchors.items():
    source = paper / "source" / row["source"]
    assert label in source.read_text().splitlines()[int(row["line"]) - 1], label
    link = links[row["printed"], row["source"], row["line"]]
    assert f"[p. {row['page']}](../ordinary-rh.pdf#page={row['page']})" in link, label
    names = set(row["declarations"].split()) - {"-"}
    for name in names:
        if name in joint:
            r = joint[name]
            path, number = manifest[r["module"]]["file"], r["start"]
        else:
            r = supp[label, name]
            path, number = r["source"], r["line"]
        assert number and re.search(re.escape("../../" + path + "#L" + number) + r"(?=[)-])", link), (label, name)
    title = row["printed"]
    if re.fullmatch(r"(?:Lemma|Theorem|Proposition|Corollary) \d+", title):
        result_numbers.add(int(title.split()[-1]))
        assert names, title
        if names & proof.keys():
            scopes[row["class"]] += 1
        elif names & joint.keys():
            assert witnesses <= names and label == "cor:prime-bins"
            scopes["witness"] += 1
        else:
            scopes["supplement"] += 1
            assert all((label, n) in supp for n in names)
    elif re.fullmatch(r"Example \d+", title):
        examples.add(int(title.split()[-1]))
    elif re.fullmatch(r"\(\d+\)", title):
        equations.add(int(title[1:-1]))

assert scopes == Counter(same=3, equiv=31, special=21, witness=1, supplement=5), scopes
assert result_numbers.isdisjoint(examples) and result_numbers | examples == set(range(1, 102))
assert equations == set(range(1, 188))
print("Index", len(anchors), "entries and", len(supp), "supplementary links")
print("Numbered results", len(result_numbers), dict(sorted(scopes.items())))
print("Numbered examples and equations", len(examples), len(equations))

marks = paper / "source/build/landmarks.tsv"
if marks.is_file():
    labels = index(marks, "label")
    for name, row in anchors.items():
        assert all(row[k] == labels[name][k] for k in ("source", "line", "page")), name
    figures = (paper / "FIGURES.md").read_text()
    for name, row in labels.items():
        if row["destination"].startswith(("theorem.", "equation.")):
            assert name in anchors and row["number"] in anchors[name]["printed"], name
        if name.startswith("fig:"):
            assert f"[{row['number']}](source/{row['source']}#L{row['line']}) | [p. {row['page']}](ordinary-rh.pdf#page={row['page']})" in figures, name
    print("Compared with the rebuilt paper", len(labels), "labels")
else:
    print("To compare page numbers, first run sh paper/source/verify.sh.")
