"""Compare a Mathlib-only statement and the proof exported from the verified build."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUILD = ROOT / ".build"
PROOF = BUILD / "main/lib"
TARGET = "RampSingleBand.from_binary_tables"
LEGAL = ["propext", "Quot.sound", "Classical.choice"]
PRIMITIVES = """Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam""".split()
L4L = "0985461090fdbfc0d69aaf3454bbf9fc25679431"
BATT = "f2effa3d803fda822b1f97b806c47cf2adfbcbc2"

def libraries():
    ml = Path(os.getenv("RH_MATHLIB", ROOT / ".lake/packages/mathlib")).resolve()
    result = [ml / ".lake/build/lib/lean"]
    if not (result[0] / "Mathlib/NumberTheory/LSeries/RiemannZeta.olean").is_file():
        sys.exit("Build Mathlib and set RH_MATHLIB as in the project instructions.")
    for name in "Cli LeanSearchClient Qq aesop batteries importGraph plausible proofwidgets".split():
        for base in (ml, ROOT):
            d = base / ".lake/packages" / name / ".lake/build/lib/lean"
            if d.is_dir():
                result.append(d)
                break
    return result

def environment(toolchain, paths=()):
    return dict(os.environ, LEAN_SYSROOT=str(toolchain), LEAN_NUM_THREADS="1",
                RAYON_NUM_THREADS="2", PATH=str(toolchain / "bin")+os.pathsep+os.environ["PATH"],
                LEAN_PATH=os.pathsep.join(map(str,paths)), STAGE=str(work / "run/lib"))

def checked(cmd, env, cwd=None):
    sp.run(cmd, cwd=cwd or work, env=env, check=True)

def run(name, args, env, cwd=None, output=None):
    print("Checking", name, flush=True)
    start = time.monotonic()
    log = work / (name+".log")
    with log.open("wb") as err:
        out = output.open("wb") if output else err
        try:
            r = sp.run([sys.executable, "-B", HERE/"run_one.py", name, *args], cwd=cwd or work,
                       env=env, stdout=out, stderr=err)
        finally:
            if output:
                out.close()
    with (work/"runs.tsv").open("a", encoding="utf8") as record:
        print(name, r.returncode, f"{time.monotonic()-start:.2f}", sep="\t", file=record)
    if r.returncode:
        sys.exit(f"{name} failed with {r.returncode}. See {log}")
    if log.stat().st_size:
        print(log.read_text()[-1200:].strip(), flush=True)

def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as raw:
        for b in iter(lambda:raw.read(1<<20),b""):
            h.update(b)
    return h.hexdigest()

def compile_exporter():
    # Read 4.34.1 project files with 4.34.1. The writer in 4.35.0 has no parser dependency.
    (work/"LeanExport").mkdir()
    shutil.copyfile(src/"LeanExport/Basic.lean", work/"LeanExport/Basic.lean")
    main = (src/"LeanExport.lean").read_text()
    (work/"Main.lean").write_text(main.replace("import LeanExport.Parse\n",""))
    env = environment(lean,[work])
    checked(["lean","-j1","-o","LeanExport/Basic.olean","-c","LeanExport/Basic.c","LeanExport/Basic.lean"],env)
    checked(["lean","-j1","-c","Main.c","Main.lean"],env)
    checked(["leanc","-O2","-o","export34","LeanExport/Basic.c","Main.c"],env)

def make_exports():
    question = work/"reference"
    question.mkdir()
    shutil.copyfile(HERE/"Question.lean.in",question/"Question.lean")
    ref = environment(lean,[question,*libs])
    proof = environment(lean,[PROOF,*libs])
    run("question",["lean","-j1","--memory=4500","-o","Question.olean","Question.lean"],ref,question)
    run("printed",["lean","-j1","--memory=4700","-DautoImplicit=false","PrintedStatement.lean"],proof,HERE)
    for key,module,env in (("question","Question",ref),("solution","RH.RampMainSingle",proof)):
        path = work/(key+".ndjson")
        run("export-"+key,[work/"export34",module,"--","Quot","Quot.mk","Quot.lift","Quot.ind",
                           TARGET,*LEGAL,*PRIMITIVES],env,output=path)
        with (work/"SHA256SUMS").open("a") as f:
            print(digest(path),path.name,sep="  ",file=f)

def compare():
    env = environment(cli)
    shutil.copyfile(HERE/"CompareExports.lean",work/"CompareExports.lean")
    checked(["lean","-j1","-c","CompareExports.c","CompareExports.lean"],env)
    checked(["leanc","-O2","-o","match-export","CompareExports.c","-lLake"],env)
    run("comparison",[work/"match-export","question.ndjson","solution.ndjson"],env)
    run("kernel",["leanchecker","--from-export","solution.ndjson"],env)

def extra():
    env = environment(cli)
    settings = dict(use_stdin=False,export_file_path=str(work/"solution.ndjson"),
                    permitted_axioms=LEGAL,unpermitted_axiom_hard_error=True,
                    num_threads=2,nat_extension=True,string_extension=True)
    (work/"nanoda.json").write_text(json.dumps(settings))
    run("nanoda",["nanoda_bin","nanoda.json"],env)
    run("paranoid",["leanchecker-paranoid","--from-export","solution.ndjson"],env)
    for name in ("con-leche","con-ron"):
        run(name,[name,"solution.ndjson"],env)

def external_replay(checkout, bundle=None):
    # This kernel needs the primitive definitions of Lean 4.34, including the old Decidable.
    d = work/"checker34"
    d.mkdir()
    archive = d/"sources.tar"
    if bundle is None:
        checked(["git","-C",checkout,"archive","--output",archive,L4L,"Lean4Lean","LICENSE"],dict(os.environ))
    else:
        shutil.copyfile(bundle, archive)
        if digest(archive) != "1406c71d657ab526db1c3d45246964d9dd8b027d4166bc40694ef2845f054ca4":
            sys.exit("Unexpected Lean4Lean source archive")
        print("Verified cached Lean4Lean archive", digest(archive),flush=True)
    sp.run(["tar","-xf",archive],cwd=d,check=True)
    (d/"LeanExport").mkdir()
    for name in ("Json","Parse"):
        shutil.copyfile(src/f"LeanExport/{name}.lean",d/f"LeanExport/{name}.lean")
    shutil.copyfile(HERE/"ReplayExport.lean",d/"ReplayExport.lean")
    batteries = next(f.parents[3] for f in libs if f.parents[3].name=="batteries")
    if not (batteries/".lake/build/ir/Batteries/Tactic/OpenPrivate.c").exists():
        sys.exit("The optional Lean4Lean run needs Batteries C files. Build Batteries at "+BATT)
    env = environment(lean,[*libs,d])
    env["BATTERIES"] = str(batteries)
    checked([sys.executable,"-B",HERE/"compile34.py"],env,d)
    run("lean4lean",[d/"replay34",work/"solution.ndjson"],env)

if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extra", action="store_true", help="also run Nanoda, paranoid, con-leche and con-ron")
    srcs = parser.add_mutually_exclusive_group()
    srcs.add_argument("--lean4lean-archive",type=Path,help="cached git archive of Lean4Lean and LICENSE, verified by SHA-256")
    srcs.add_argument("--lean4lean",type=Path,help="path to a Git checkout containing Lean4Lean commit "+L4L)
    opts = parser.parse_args()
    if not (PROOF/"RH/RampMainSingle.olean").is_file():
        sys.exit("Run sh verify.sh first.")
    os.chdir(ROOT)
    lean = Path(os.environ.get("LEAN_SYSROOT") or sp.check_output(["lean","--print-prefix"],text=True).strip()).resolve()
    cli = Path(os.getenv("CLI35",Path.home()/".elan/toolchains/leanprover--lean4---v4.35.0")).resolve()
    src = cli/"src/lean"
    for prefix,version in ((lean,"4.34.1"),(cli,"4.35.0")):
        v = sp.check_output([prefix/"bin/lean","--version"],env=dict(os.environ, LEAN_SYSROOT=str(prefix)),text=True)
        if "version "+version+"," not in v and "version "+version+" " not in v:
            sys.exit(f"Expected Lean {version}, got {v}")
        print(v.strip())
    libs = libraries()
    work = Path(tempfile.mkdtemp(prefix="comparison-",dir=BUILD))
    (work/"run/lib").mkdir(parents=True)
    print("Output directory",work,flush=True)
    (work/"runs.tsv").write_text("check\texit\tseconds\n")
    compile_exporter()
    make_exports()
    compare()
    if opts.extra:
        extra()
    if opts.lean4lean:
        external_replay(opts.lean4lean.resolve())
    if opts.lean4lean_archive:
        external_replay(None,opts.lean4lean_archive.resolve())
    print("All requested checks passed.")
