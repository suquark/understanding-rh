"""Verify the constructive proof path in the compiled project.

Read the types and bodies exported by Declarations.lean. The two input
branches meet at a universal integer comparison. Kernel replay also follows
all references into Mathlib and Lean. This index gives local edges only.
"""
from collections import deque
from hashlib import sha256
from pathlib import Path
from io import StringIO
import argparse
import csv
from build import graph, source, check
from entrypoints import MAIN, TARGET, data

INV=Path('inventory')
GRID='ResidueGrowth.Grid.'
ORD='ResidueGrowth.Ordinary.'
PEAK='ExactPrice.Temperatures.Peak.'
LENGTH='ExactPrice.Residue.Room.Length.'

def walk(edges, roots):
    parent = dict.fromkeys(roots, '')
    queue = deque(roots)
    while queue:
        n = queue.popleft()
        for d in sorted(edges[n]):
            if d not in parent:
                parent[d] = n
                queue.append(d)
    return parent

def record(name, columns, rows, refresh):
    buffer = StringIO()
    w = csv.writer(buffer, delimiter='\t', lineterminator='\n')
    w.writerow(columns.split())
    w.writerows(rows)
    path = INV/(name+'.tsv')
    result = buffer.getvalue().encode()
    if refresh:
        path.write_bytes(result)
    else:
        check(path.read_bytes() == result, 'index mismatch: '+str(path))

def compiled(g, ext):
    owner, kind, span, typ, val, unsafe = {}, {}, {}, {}, {}, set()
    selected = {}
    with open('.build/live-imports.tsv',encoding='utf-8') as f:
        for row in f:
            m,sel,_,deps = row.rstrip('\n').split('\t')
            if sel == 'true':
                selected[m] = set(deps.split())
            else:
                check(not m.startswith(('RH.','OAI.','tools.Verification.')),
                      'unexpected project module '+m)
    check(set(selected)==set(g), 'compiled module list differs from source imports')
    for m,refs in selected.items():
        check(refs & g.keys() == set(g[m]), ('local imports changed',m))
        check(set(ext[m])<=refs, ('missing external imports',m))
    with open('.build/live.tsv',encoding='utf-8') as f:
        for row in f:
            m,own,n,k,r,bad,_,_,t,b = row.rstrip('\n').split('\t')
            if m != own:
                continue
            check(n not in owner and m in g, ('bad owner',n,m))
            owner[n] = m
            kind[n] = k
            if bad == 'true':
                unsafe.add(n)
            if r != '-':
                a,_,z,*_ = map(int,r.split(','))
                span[n] = (a,z)
            typ[n] = set(t.split())
            val[n] = set(b.split())
    return owner,kind,span,typ,val,unsafe

def verify(g, owner, edges, val, main):
    small = GRID+'arithmetic_checks'
    finish = GRID+'integer_check_suffices'
    arith = set(walk(edges,[small]))
    analytic = set(walk(edges,[finish]))
    check({small,finish} <= val[TARGET], 'endpoint must use both branches')
    check({GRID+'AllNatural', GRID+'naturalTest', GRID+'exact_test'} <= arith & analytic,
          'branches disagree on the test')
    check({ORD+'checked_from_tables', ORD+'readings_for', ORD+'single_use',
           GRID+'from_rows', PEAK+'certify', PEAK+'contradict', LENGTH+'block',
           LENGTH+'terminates', ORD+'table'} <= arith, 'missing tensor or certificate step')
    erh = 'OAI.NumberTheory.ExtendedRiemannHypothesis.'
    depth = erh+'Envelope.FiniteRows.Depth.'
    cut = depth+'LeafCut.'
    check({cut+'Family.map',cut+'bound',cut+'err',cut+'cuts',cut+'offer'} <= arith,
          'missing exact summands or local norm selection')
    check(cut+'offer' in val[depth+'alternatives'] and cut+'cuts' in val[cut+'offer'],
          'the local approximation must use the finite norm thresholds')
    check({erh+'identify', 'OAI.NumberTheory.Transcendence.Arith.PrimeBase.rank',
           'CyclotomicDigits.primeFieldFactors'} <= arith, 'missing coefficient specialization')
    print('Checked the use of the local norm cuts, the rational field and prime-field factorization.')
    check({'Disk.PrimePoles.translated_bound', 'Disk.nearest_of_wave', 'Disk.rh_of_nearest',
           'Disk.primeGenerator', 'Disk.prime_phase_samples', 'Fractional.direct'} <= analytic, 'missing zero exclusion')
    check({small,ORD+'checked_from_tables',ORD+'readings_for', TARGET}.isdisjoint(analytic),
          'integer implication depends on the proof of its premise')
    check({finish, 'Disk.rh_of_nearest', TARGET}.isdisjoint(arith),
          'arithmetic proof depends on the analytic implication')
    check(owner[GRID+'from_rows'] not in walk(g,[owner[finish]]),
          'analytic imports arithmetic')
    check(owner[finish] not in walk(g,[owner[GRID+'from_rows']]),
          'arithmetic imports analytic')
    check({ORD+'checked', ORD+'pointwise', 'OAI.NumberTheory.ExtendedRiemannHypothesis.direct_conflict',
           'OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis'}.isdisjoint(owner),
          'unexpected separate proof')
    check(GRID+'criterion' not in main, 'stronger all-precision test used in the main proof')
    print('Checked the two branches, the integer interface and the use of finite certificates.')

def main(refresh):
    roots = Path('.build/roots').read_text().splitlines()
    g, ext, _, physical, _ = graph(roots)
    owner,kind,span,typ,val,unsafe = compiled(g,ext)
    names = set(owner)
    edges = {n:(typ[n]|val[n])&names for n in names}
    primary = walk(edges,[TARGET])
    extra = Path('.build/extra.names').read_text().splitlines()
    active = walk(edges,[TARGET,*extra])
    check(not unsafe.intersection(active), 'partial or unsafe dependency')
    for t,count in [('roots',48),('programs',64)]:
        items = data(INV/f'{t}.tsv')
        check(len(items)==len({r['name'] for r in items})==count, 'incomplete '+t)
        for r in items:
            n = r['name']
            check(owner[n]==r['module'], ('owner',n))
            check(n in active, ('entry outside certificate graph',n))
    # Compare against both former procedures, including any unused imports.
    retired = [r['name'] for r in data(INV/'programs-retired.tsv')]
    check(retired == ['OAI.NumberTheory.Transcendence.Tensor.WireGeometry.CatLocal.Approx.Sheet.generate',
                      'ResidueField.pick'], 'retired procedure ledger')
    check(set(retired).isdisjoint(names), 'unexpected reference to an obsolete procedure')
    programs = {r['name'] for r in data(INV/'programs.tsv')}
    check('OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.rowDigits' in programs & set(primary),
          'digit extraction is missing from the proof')
    print('Verified 64 programs and the absence of both retired procedures.')
    verify(g,owner,edges,val,primary)
    project = graph([MAIN])[0]
    check(set(project)==set(Path('.build/integer.modules').read_text().splitlines()),
          'inconsistent proof module list')
    check(all(owner[n] in project for n in primary), 'the proof uses an extra module')
    seen = set()
    for row in data(INV/'sources.tsv'):
        file = Path(row['stage2'])
        check(file not in seen and file.is_file() and not file.is_symlink(), ('source',file))
        check(sha256(file.read_bytes()).hexdigest()==row['stage2_sha256'], ('source changed',file))
        seen.add(file)
    check(seen=={source(n) for n in g}, 'incomplete source credits')
    check(all(Path(row['stage2']) in seen for row in data(INV/'source-credits.tsv')),
          'unknown attribution')
    record('modules','module file proof lines imports external',
           ((n,source(n).as_posix(),int(n in project),physical[n],' '.join(g[n]),
             ' '.join(ext[n])) for n in sorted(g)),refresh)
    def scope(n):
        if n in primary: return 'proof'
        if n in active: return 'supplement'
        return 'other'
    record('declarations','name kind scope module first last called_from type_uses value_uses',
           ((n,kind[n],scope(n),owner[n],*span.get(n,('','')),
             primary.get(n,active.get(n,'')),' '.join(sorted(typ[n]&names)),
             ' '.join(sorted(val[n]&names))) for n in sorted(names)),refresh)
    print('Local declarations reached by the theorem',len(primary))
    print('Additional declarations reached by construction checks',len(active)-len(primary))
    print('All imported local declarations',len(names))
    print('Verified the source digests of',len(seen),'modules.')

if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--write',action='store_true',help='regenerate the two indexes')
    main(cli.parse_args().write)
