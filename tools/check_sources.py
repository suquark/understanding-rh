"""Match the compiled proof back to Lean commands. Report new or stale exceptions."""
from __future__ import annotations

import csv
from collections import Counter, defaultdict
import hashlib
from pathlib import Path
import sys

from catalogue import check, source

WORK = Path(".build/audit")
SUPPORT = Path("inventory/elaboration.tsv")
DECLARATIONS = {"theorem", "lemma", "definition", "abbrev", "structure",
                "inductive", "instance", "opaque", "in", "macro", "notation",
                "elab_rules", "syntax"}


def table(path):
    with path.open(encoding="utf-8") as f:
        yield from csv.DictReader(f, delimiter="\t")


def match():
    names = set(Path("inventory/imports.txt").read_text().splitlines())
    src = {m: source(m).read_text().splitlines() for m in names}
    live = {r["declaration"] for r in table(WORK / "joint-dependencies.tsv")}
    by_line = defaultdict(set)
    owners = {}
    tactic = "RH.Tactics.Diagonal"
    tactic_refs = {}
    tactic_commands = []
    tactic_roots = set()
    located = set()
    with (WORK / "full.tsv").open() as f:
        for row in f:
            m, owner, name, _, pos, _, _, _, ty, value = row.rstrip("\n").split("\t")
            if m != owner:
                continue
            owners[name] = m
            if m == tactic:
                tactic_refs[name] = set(ty.split()) | set(value.split())
            if pos != "-":
                i, c, j, d, *_ = map(int, pos.split(","))
                if (i, c) != (j, d):
                    located.add(name)
                    for line in range(i, j + int(d != 0)):
                        by_line[m, line].add(name)
    check(live <= owners.keys(), "Dependency tables and declaration export differ")
    empty = names - {owners[n] for n in live}
    check(empty == {tactic}, "Review modules without proof terms: "+str(sorted(empty)))
    support = []
    matched = set()
    parsed = set()
    counts = Counter()
    with (WORK / "commands.tsv").open() as f:
        for row in f:
            m, a, col, b, endcol, tag, _ = row.rstrip("\n").split("\t")
            a, col, b, endcol = map(int, (a, col, b, endcol))
            parsed.add(m)
            kind = tag.removeprefix("Lean.Parser.Command.")
            ds = {n for line in range(a, b + int(endcol != 0)) for n in by_line[m, line]}
            if not ds and kind not in DECLARATIONS:
                continue
            check(ds, f"{m}:{a} declaration without a source range ({kind})")
            matched.update(ds)
            if m == tactic:
                tactic_commands.append((a, ds))
                if kind in {"syntax", "elab_rules"}:
                    tactic_roots.update(ds)
            if not live.isdisjoint(ds):
                counts["live"] += 1
                continue
            # One user command can elaborate to many constants. Only the command
            # is reviewed. Its line number can change without changing the review.
            lines = src[m][a-1:b]
            lines[-1] = lines[-1][:endcol]
            lines[0] = lines[0][col:]
            text = "\n".join(lines)
            sha = hashlib.sha256(text.encode()).hexdigest()
            support.append((m, a, kind, sha, text))
    check(parsed == names and matched == located, "Incomplete command coverage")
    # Partial functions have a separate implementation for compiled use. Follow
    # it here only. The theorem dependency walk never follows unsafe bodies.
    for n in tactic_refs:
        if n + "._unsafe_rec" in tactic_refs:
            tactic_refs[n].add(n + "._unsafe_rec")
    ready = list(tactic_roots)
    reached = set()
    while ready:
        n = ready.pop()
        if n not in reached and n in tactic_refs:
            reached.add(n)
            ready.extend(tactic_refs[n])
    for a, ds in tactic_commands:
        check(not reached.isdisjoint(ds), f"Unused tactic command {tactic}:{a}")
    print(len(tactic_commands), "commands reached from the diagonal tactic")
    outside = owners.keys() - live
    print(len(owners), "project declarations,", len(live), "reached,",
          len(outside-located), "outside the proof without independent positions,",
          len(outside & located), "outside with positions")
    print(counts["live"], "source commands with a reached declaration and",
          len(support), "commands to justify by elaboration")
    return sorted(support)


def verify():
    observed = match()
    reasons = {}
    if SUPPORT.exists():
        for r in table(SUPPORT):
            key = (r["module"], r["kind"], r["command_sha256"], int(r["occurrence"]))
            note = r["use"].strip()
            check(key not in reasons and note, "Invalid elaboration entry "+str(key))
            reasons[key] = note
    errors = []
    seen = Counter()
    with (WORK/"support.tsv").open("w") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(["file", "start", "kind", "command_sha256", "use", "source"])
        for mod, line, kind, sha, text in observed:
            key = (mod, kind, sha)
            seen[key] += 1
            use = reasons.pop((*key, seen[key]), "")
            if not use:
                errors.append(f"Unreviewed {source(mod)}:{line} {kind}")
            w.writerow([source(mod), line, kind, sha, use, " ".join(text.split())[:120]])
    for key in reasons:
        errors.append(f"Stale elaboration entry {key}")
    if errors:
        print("\n".join(errors[:15]), file=sys.stderr)
        sys.exit(f"Review {len(errors)} entries against {WORK}/support.tsv")
    print("All remaining source commands outside the three proof terms are accounted for.")


if __name__ == "__main__":
    verify()
