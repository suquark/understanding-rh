"""Check the source boundaries of the ordinary RH proof and its auxiliary suites."""
from __future__ import annotations

import argparse
import csv
import hashlib
import io
import json
from pathlib import Path

from build import EXTERNAL, PATTERN, name, repo, source

ROOTS = ("RH.RampMainSingle", "RH.RampWitness")
INTEGER = "RH.RampInteger"
AUX = ("Supplement", "Examples", "Tests")
SUITES = ("examples", "sector", "counting", "copy", "tests")


def check(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def classification(mod):
    """The suite can include both ordinary modules and terminal test scripts."""
    if mod.startswith("RH."):
        return "main", "proof"
    if mod.startswith("Tests.Support."):
        return "support", "helper"
    if mod.startswith("Tests."):
        groups = {
            "Tests.CopyAudit": "copy",
            "Tests.MatrixAudit": "examples", "Tests.RecoveryAudit": "examples",
            "Tests.TicketAudit": "sector", "Tests.TicketExamples": "sector",
            "Tests.PowerAudit": "counting", "Tests.SquareRepeatAudit": "counting",
        }
        return groups.get(mod, "tests"), "test"
    if mod.startswith("Examples."):
        return "examples", "example"
    if mod.startswith("Supplement.Copy."):
        return "copy", "supplement"
    if mod.startswith("Supplement.Sector."):
        return "sector", "supplement"
    if mod.startswith("Supplement.Counting."):
        return "counting", "supplement"
    return "examples", "supplement"


def closure(graph, seeds):
    pending, seen = list(seeds), set()
    while pending:
        m = pending.pop()
        if m in seen:
            continue
        seen.add(m)
        pending.extend(graph[m])
    return seen


def scan(main_only=False):
    """Only test scripts may depend on test helpers. No source imports a script."""
    modules = {}
    graph = {}
    for top in (("RH",) if main_only else ("RH", *AUX)):
        for p in sorted(Path(top).rglob("*.lean")):
            m = name(p)
            check(not p.is_symlink() and p.resolve().is_relative_to(repo)
                  and p == source(m) and m not in modules, str(p))
            text = p.read_text(encoding="utf-8")
            modules[m] = {"file": str(p), "lines": len(text.splitlines()), "sha256": digest(p)}
            graph[m] = {x for x in PATTERN.findall(text) if x.split(".")[0] not in EXTERNAL}
    for m, deps in graph.items():
        kind = classification(m)[1]
        allowed = {
            "proof": {"proof"},
            "supplement": {"proof", "supplement"},
            "example": {"proof", "supplement", "example"},
            "helper": {"proof", "supplement", "example", "helper"},
            "test": {"proof", "supplement", "example", "helper"},
        }[kind]
        for d in sorted(deps):
            check(d in modules and classification(d)[1] in allowed,
                  f"Invalid {kind} dependency: {m} imports {d}")
    core = {m for m in graph if m.startswith("RH.")}
    check(set(Path("inventory/roots.txt").read_text().splitlines()) == set(ROOTS),
          "Unexpected main roots")
    check(core == closure(graph, ROOTS),
          "Unimported RH sources: " + str(sorted(core - closure(graph, ROOTS))))
    scripts = [m for m in graph if classification(m)[1] == "test"]
    used = closure(graph, scripts)
    check(not any(m not in used and classification(m)[1] == "helper" for m in graph),
          "Unreferenced test helper")
    return modules, graph


def tables(modules, graph):
    joint = dict(sorted((m, v) for m, v in modules.items() if m.startswith("RH.")))
    def ordered(ms):
        priority = [INTEGER, *ROOTS]
        return "".join(m+"\n" for m in priority if m in ms) + "".join(
            m+"\n" for m in sorted(set(ms)-set(priority)))
    rows = io.StringIO()
    w = csv.writer(rows, delimiter="\t", lineterminator="\n")
    w.writerow(["suite", "kind", "module", "path", "lines", "sha256"])
    for m, v in sorted(modules.items()):
        if m not in joint:
            w.writerow([*classification(m), m, v["file"], v["lines"], v["sha256"]])
    return {
        "imports.txt": ordered(joint),
        "integer.txt": ordered(closure(graph, [INTEGER])),
        "sources.json": json.dumps(joint, sort_keys=True, indent=1)+"\n",
        "auxiliary.tsv": rows.getvalue(),
    }


def inventory(write=False, main_only=False):
    modules, graph = scan(main_only)
    for f, data in tables(modules, graph).items():
        if main_only and f == "auxiliary.tsv":
            continue
        path = Path("inventory") / f
        if write:
            path.write_text(data, encoding="utf-8")
        else:
            check(path.read_bytes() == data.encode("utf-8"), "Outdated file: "+str(path))
    return modules, graph


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Regenerate source lists only")
    parser.add_argument("--main", action="store_true", help="Ignore the auxiliary directories")
    args = parser.parse_args()
    modules, edges = inventory(args.write, args.main)
    for top in (["RH"] if args.main else ["RH", *AUX]):
        part = [v for m, v in modules.items() if m.startswith(top+".")]
        print(top, len(part), "files,", sum(v["lines"] for v in part), "physical lines")
