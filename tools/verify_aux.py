"""Build only the requested supplements, worked examples or regression tests."""
from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from catalogue import SUITES, check, classification, closure, digest, inventory, repo, source
from check_intervals import checks as interval_tests, check_log, independent

MAIN = Path(".build/main")
OUTPUT = Path(".build/aux")
ROOT_FILES = {"examples": "example-roots", "sector": "sector-roots",
              "counting": "counting-roots", "copy": "copy-roots"}
EXPECTED = {"examples": 120, "sector": 9, "counting": 8, "copy": 13}


def check_main(modules):
    """Use the same checked project objects for tests as for the proof."""
    for m, rec in modules.items():
        if classification(m)[0] != "main":
            continue
        obj = MAIN / "lib" / rec["file"]
        receipt = MAIN / "receipts" / (m + ".json")
        check(receipt.is_file(), "Run sh verify.sh main before checking "+m)
        r = json.loads(receipt.read_text())
        check(r["source"] == rec["sha256"], "Stale main module "+m)
        check(".olean" in r["outputs"] and all(digest(obj.with_suffix(k)) == h
              for k, h in r["outputs"].items()), "Stale main artifact "+m)


def run(env, title, args):
    log = OUTPUT / (title + ".log")
    with log.open("wb") as f:
        proc = subprocess.run(["sh", "tools/lean.sh", *args], env=env,
                              stdout=f, stderr=subprocess.STDOUT)
    text = log.read_text()
    if proc.returncode or any(x in text for x in ["sorryAx", "uses 'sorry'", "error:"]):
        raise RuntimeError(f"{log} (exit {proc.returncode})\n{text[-2600:]}")
    return text


def verify_module(env, lib, mod):
    test = classification(mod)[1] == "test"
    args = ["-R", str(repo)]
    if not test:
        target = lib / source(mod).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        args.extend(["-o", str(target)])
    text = run(env, mod, [*args, str(source(mod))])
    if not test:
        check(target.is_file(), mod)
    elif mod == "Tests.RecoveryAudit":
        check("18 reconstruction roots checked" in text and "RH before reconstruction" in text,
              "Missing verification of the four-coefficient limit")
    elif mod == "Tests.CopyAudit":
        names = Path("inventory/copy-roots.txt").read_text().splitlines()
        check(all(name+" checked " in text for name in names) and
              "Copy and permutation tests passed" in text, "Missing checks for Appendix C")
    elif mod == "Tests.MatrixAudit":
        check("48 proof roots use only permitted axioms" in text and "10 numerical roots" in text
              and "628 integer matrices checked" in text, "Missing matrix checks")
    elif source(mod).stem in interval_tests:
        check_log(source(mod).stem, text)
    print("Checked", mod, flush=True)


def build(env, lib, graph, selected, jobs):
    pending = set(selected)
    active = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or active:
            todo = pending | set(active.values())
            ready = sorted(m for m in pending if not graph[m] & todo)
            for m in ready[:jobs-len(active)]:
                pending.remove(m)
                active[pool.submit(verify_module, env, lib, m)] = m
            check(active, "Import cycle: "+str(sorted(pending)))
            for future in wait(active, return_when=FIRST_COMPLETED).done:
                active.pop(future)
                future.result()


def replay(env, graph, suite):
    proof = {m for m in graph if classification(m)[0] == suite
             and classification(m)[1] != "test"}
    names = sorted(closure(graph, proof) - set(Path("inventory/imports.txt").read_text().splitlines()))
    roots = Path("inventory", ROOT_FILES[suite]+".txt")
    extra = roots.read_text().splitlines()
    check(len(set(extra)) == len(extra) == EXPECTED[suite], "Check "+str(roots))
    imports = OUTPUT / (suite+"-imports.txt")
    imports.write_text(Path("inventory/imports.txt").read_text()+"".join(m+"\n" for m in names))
    args = ["--run", "tools/Replay.lean", str(imports), "RampSingleBand.from_binary_tables",
            "tools/used.txt", "tools/excluded.txt", "inventory/extra.txt", str(roots)]
    text = run(env, suite+"-replay", args)
    check("kernel replay RampSingleBand.from_binary_tables : RiemannHypothesis\nEXIT 0" in text
          and f"\nroots {len(extra)+3}\n" in text, "Incomplete "+suite+" replay")
    check(set(re.findall(r"^axiom (.*)$", text, re.M)) ==
          {"propext", "Classical.choice", "Quot.sound"}, "Axioms")
    check(extra == roots.read_text().splitlines(), "Root list changed during replay")
    print("Replayed", suite, "with", len(extra), "supplementary roots.", flush=True)


def verify(suite, jobs):
    modules, graph = inventory()
    check_main(modules)
    groups = set(SUITES) if suite == "all" else {suite}
    seeds = {m for m in graph if classification(m)[0] in groups}
    if suite == "intervals":
        seeds = {"Tests."+n for n in interval_tests}
    selected = {m for m in closure(graph, seeds) if not m.startswith("RH.")}
    check(selected, "No checks selected")
    if groups & {"intervals", "tests"}:
        independent()
    OUTPUT.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(prefix="lib-", dir=OUTPUT) as temp:
        lib = Path(temp).resolve()
        env = dict(os.environ, STAGE=os.pathsep.join([str(lib), str((MAIN/"lib").resolve())]))
        build(env, lib, graph, selected, jobs)
        for group in sorted(groups.intersection(ROOT_FILES)):
            replay(env, graph, group)
    check((modules, graph) == inventory(), "Files changed during verification")
    check_main(modules)
    print("Verified", suite, len(selected), "files including prerequisites.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("suite", choices=("all", "intervals", *SUITES), nargs="?", default="all")
    cli.add_argument("--jobs", type=int, default=int(os.environ.get("JOBS", 2)))
    args = cli.parse_args()
    verify(args.suite, max(1, min(8, args.jobs)))
