"""Compare the compiled integer subsystem to the full proof and trace theorem dependencies."""
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
import json
import sys

if not __debug__:
    raise SystemExit("Run without -O to enable all tests.")

BASE = Path(__file__).resolve().parents[1]
TARGET = "RampSingleBand.from_binary_tables"
ARITH = "RampSingleBand.checked"
SUPP = ["Disk.Binary.shifted_prime_bins", "Disk.Binary.ordinary_prime_bins"]

def read(p):
    return p.read_text(encoding="utf-8").splitlines()

def project(base):
    inv = base/"inventory"
    files = json.loads((inv/"sources.json").read_text())
    assert files.keys()==set(read(inv/"imports.txt"))
    for mod,rec in files.items():
        src=base/rec["file"]
        assert src==(base/Path(*mod.split("."))).with_suffix(".lean"),mod
        assert not src.is_symlink() and src.resolve().is_relative_to(base.resolve())
        assert sha256(src.read_bytes()).hexdigest()==rec["sha256"], mod
        assert len(read(src))==rec["lines"],mod
    assert read(inv/"roots.txt")==["RH.RampMainSingle","RH.RampWitness"]
    assert read(inv/"extra.txt")==SUPP
    assert set(read(inv/"integer.txt"))<=files.keys()
    print("Verified",len(files),"source files against the source inventory.")
    return files

def walk(roots, edges):
    seen = {x:"" for x in roots}
    todo = list(roots)
    while todo:
        key=todo.pop()
        for child in sorted(edges(key)):
            if child not in seen:
                seen[child]=key
                todo.append(child)
    return seen

def tsv(path,size):
    with path.open(encoding="utf-8") as f:
        for line in f:
            fields=line.rstrip("\n").split("\t")
            assert len(fields)==size
            yield fields

def audit(base,out,main,ints,*,record=False):
    catalog=project(base)
    names=set(catalog)
    inv = base/"inventory"
    assert read(inv/"imports.txt")[:3]==["RH.RampInteger","RH.RampMainSingle","RH.RampWitness"]
    integer=set(read(inv/"integer.txt"))
    def modules(pre):
        p=Path(str(pre)+"-imports.tsv")
        return {m:a.split() for m,s,b,a in tsv(p,4) if s=="true"}
    imports=modules(main)
    assert imports.keys()==names
    assert modules(ints)=={m:imports[m] for m in integer}
    def mc(roots):
        return set(walk(roots,lambda m:names.intersection(imports[m])))
    assert mc(["RH.RampInteger"])==integer
    assert mc(read(inv/"roots.txt"))==names
    def lines(pre):
        with Path(str(pre)+".tsv").open("rb") as f:
            return sorted(l for l in f if l.split(b"\t",1)[0].decode() in integer)
    a=lines(ints)
    assert a and lines(main)==a
    print("The integer export agrees on",len(a),"records in",len(integer),"modules.")
    del a
    decls={}
    for m,o,n,k,span,unsafe,th,vh,t,b in tsv(Path(str(main)+".tsv"),10):
        if m!=o: continue
        assert m in names and n not in decls and " " not in n
        first=last=0
        if span!="-":
            i,c,j,d,*_=map(int,span.split(","))
            if (i,c)!=(j,d):
                first,last=i,j-int(d==0)
                assert 1<=first<=last<=catalog[m]["lines"]
        decls[n]=(m,k,first,last,unsafe,vh,set(t.split())|set(b.split()))
    keys = set(decls)
    sources = {}
    reports = {}
    out.mkdir(exist_ok=True,parents=True)
    for label,roots in (("integer",[ARITH]),("rh",[TARGET]),("joint",[TARGET,*SUPP])):
        assert all(decls[x][1]=="theorem" for x in roots)
        deps=walk(roots,lambda n:decls[n][-1].intersection(keys))
        modset=mc([decls[n][0] for n in roots])
        origins=defaultdict(set)
        owners=Counter()
        for n in deps:
            m,k,i,j,f,v,refs=decls[n]
            assert f=="false" and k!="axiom" and m in modset,(n,m)
            assert k not in ("opaque","theorem","def") or v!="-",n
            assert not refs.intersection({"sorryAx","Lean.ofReduceBool","Lean.ofReduceNat"}),n
            owners[m]+=1
            if i:origins[m].update(range(i,j+1))
        assert ARITH in deps
        assert not set(read(base/"tools/excluded.txt")).intersection(deps)
        if label=="rh":
            assert set(read(base/"tools/used.txt"))<=deps.keys()
            assert not set(SUPP).intersection(deps)
        if label=="integer":
            assert modset==integer and "Disk.Binary.rh_of_integer" not in deps
        counts=dict(modules=len(modset),physical=sum(catalog[m]["lines"] for m in modset),
            declarations=len(deps),reachable_modules=len(owners),attributed=sum(map(len,origins.values())))
        reports[label]=counts
        print(label,counts)
        with (out/(label+"-dependencies.tsv")).open("w",encoding="utf-8") as f:
            print("declaration\tmodule\tstart\tend\tone_caller",file=f)
            for name in sorted(deps):
                m,_,i,j,*_=decls[name]
                print(name,m,i or "",j or "",deps[name],sep="\t",file=f)
        for m in modset:
            sources[m,label]=(owners[m],len(origins[m]))
    with (out/"modules.tsv").open("w",encoding="utf-8") as f:
        print("module\tphysical\tinteger_declarations\tinteger_attributed\trh_declarations\trh_attributed\tjoint_declarations\tjoint_attributed",file=f)
        for m in sorted(names):
            print(m,catalog[m]["lines"],*(n for part in reports for n in sources.get((m,part),("",""))),sep="\t",file=f)
    (out/"counts.json").write_text(json.dumps(reports,indent=2)+"\n")
    expected=inv/"counts.json"
    # Keep both the statement roots and each recorded edge tied to this build.
    files = [expected, base/"checks/modules.tsv"]
    files += [base/"checks"/(k+"-dependencies.tsv") for k in reports]
    for dest in files:
        data = (out/dest.name).read_bytes()
        if record:
            dest.write_bytes(data)
        else:
            assert data == dest.read_bytes(), f"Stale proof inventory: {dest}"
    return reports
if __name__=="__main__":
    if sys.argv[1:]==["--sources"]:project(BASE)
    elif sys.argv[1:] in ([],["--record"]):
        work=BASE/".build"/"audit"
        audit(BASE,work,work/"full",work/"integer",record=sys.argv[1:]==["--record"])
    else:
        raise SystemExit("Usage: python3 -B tools/audit.py [--sources|--record]")
