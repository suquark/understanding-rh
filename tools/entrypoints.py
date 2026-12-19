"""Compute the import closures for the paper and its construction checks."""
from pathlib import Path
import csv
from build import graph, check, name

MAIN = 'RH.Theorem'
TARGET = 'ResidueGrowth.Grid.via_integer_test'
OUT = Path('.build')


def data(path):
    with open(path,encoding='utf-8-sig') as f:
        return list(csv.DictReader(f,delimiter='\t'))


def emit(f, rows):
    (OUT/f).write_text(''.join(v+'\n' for v in rows))


def main():
    OUT.mkdir(exist_ok=True)
    listed = data('inventory/roots.tsv')
    roots = [MAIN, *sorted({r['module'] for r in listed}-{MAIN})]
    names = [r['name'] for r in listed]
    check(len(names)==len(set(names))==48 and TARGET in names, 'bad list of construction declarations')
    emit('roots', roots)
    emit('extra.names', (n for n in names if n != TARGET))
    for key,mods in [('integer',[MAIN]), ('union',roots)]:
        g, _, _, lines, h = graph(mods)
        check('RH.Proof' not in g, 'unexpected second endpoint')
        if key=='integer':
            core = set(g)
            check(not any(m.startswith('RH.Supplement.') for m in core),
                  'the theorem imports a supplementary check')
        if key=='union':
            actual={name(f) for f in Path('RH').rglob('*.lean')}
            check({m for m in actual if not m.startswith('RH.Supplement.')} == core,
                  'a proof module is outside the theorem imports')
            check(actual==set(g), ('unconnected modules', actual^set(g)))
            for path in sorted(Path('tools/Verification').glob('*.lean')):
                script = name(path)
                used = graph([script])[0]
                check(set(used)-{script} <= set(g), 'unavailable imports: '+script)
        print(key,len(g),'modules',sum(lines.values()),'physical lines, depth',max(h.values()))
        emit(key+'.modules',dict.fromkeys([*mods,*g]))


if __name__=='__main__':
    main()
