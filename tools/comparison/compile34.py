"""Compile the transitive imports of ReplayExport.lean with the toolchain of the proof."""
from pathlib import Path
import sys, subprocess, re, os
base = Path(os.environ["BATTERIES"])
objects = []
seen = set()
def build(mod):
    if mod in seen:
        return
    seen.add(mod)
    rel = Path(*mod.split('.'))
    battery = mod.startswith('Batteries.')
    src = (base / rel if battery else rel).with_suffix('.lean')
    for name in re.findall(r'(?m)^\s*(?:(?:public|meta|private) +)*import +([\w.]+)', src.read_text()):
        if name.split('.')[0] in ('Lean4Lean', 'LeanExport', 'Batteries'):
            build(name)
    c = rel.with_suffix('.c')
    obj = rel.with_suffix('.o')
    if battery:
        c = base/'.lake/build/ir'/c
        obj.parent.mkdir(exist_ok=True,parents=True)
    elif not c.exists() or not rel.with_suffix('.olean').exists():
        print('Compiling',mod,flush=True)
        subprocess.run(['lean','-j1','--memory=4200','-o',rel.with_suffix('.olean'),'-c',c,src],check=True)
    if not obj.exists() or c.stat().st_mtime_ns>obj.stat().st_mtime_ns:
        subprocess.run(['leanc','-O2','-c',c,'-o',obj],check=True)
    objects.append(obj)
build('ReplayExport')
subprocess.run(['leanc','-o','replay34',*objects],check=True)
