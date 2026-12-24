"""Look up declarations used by the ordinary RH proof and the two witness results."""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
from pathlib import Path
import re


def rows(p):
    with p.open(encoding="utf-8") as f:
        yield from csv.DictReader(f, delimiter="\t")


def ensure(ok, msg):
    if not ok:
        raise SystemExit(msg)


def lookup(base, scope):
    src = base / "inventory/sources.json"
    ensure(src.is_file(), "Expected a v2 repository at "+str(base))
    catalog = json.loads(src.read_text())
    reported = {r["module"]: r["source_sha256"] for r in rows(base / "checks/build.tsv")}
    ensure({m: r["sha256"] for m, r in catalog.items()} == reported,
           "The source inventory and recorded build differ.")
    files = {p.relative_to(base).as_posix() for p in (base/"RH").rglob("*.lean")}
    ensure({f["file"] for f in catalog.values()} == files, "Changed module list. Refresh the audit.")
    for entry in catalog.values():
        p = base / entry["file"]
        ensure(hashlib.sha256(p.read_bytes()).hexdigest() == entry["sha256"],
               "Refresh the audit before searching. Changed file: "+str(p))

    def declarations(key):
        return {r["declaration"]: r for r in rows(base / "checks" / (key+"-dependencies.tsv"))}

    main = {"analysis": "rh", "witness": "joint"}.get(scope, scope)
    previous = {"analysis": "integer", "witness": "rh"}.get(scope)
    table = declarations(main)
    exclude = declarations(previous) if previous else {}
    ensure(exclude.keys() <= table.keys(), "Inconsistent dependency tables")
    return table, exclude


def caller_chain(table, name):
    chain, seen = [name], {name}
    while table[chain[-1]]["one_caller"]:
        c = table[chain[-1]]["one_caller"]
        ensure(c in table and c not in seen, "Invalid caller chain at "+c)
        chain.append(c)
        seen.add(c)
    return " -> ".join(reversed(chain))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("pattern", nargs="?", help="Regex on declaration names or module paths")
    cli.add_argument("--root", choices=["integer", "rh", "joint", "analysis", "witness"], default="rh",
                     help="analysis and witness show only the additions to integer and rh, respectively")
    cli.add_argument("--path", action="store_true", help="Print one chain starting at the result")
    cli.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[1])
    args = cli.parse_args()
    table, exclude = lookup(args.repo.resolve(), args.root)
    try:
        pat = re.compile(args.pattern or "")
    except re.error as e:
        cli.error(str(e))
    hits = 0
    for name, row in table.items():
        if name in exclude or not (pat.search(name) or pat.search(row["module"])):
            continue
        hits += 1
        if not args.pattern:
            continue
        file = row["module"].replace(".", "/")+".lean"
        pos = ":"+row["start"] if row["start"] else ""
        print(file+pos, name, sep="\t")
        if args.path:
            print("  "+caller_chain(table, name))
    print(args.root, hits, "matching declarations")


if __name__ == "__main__":
    main()
