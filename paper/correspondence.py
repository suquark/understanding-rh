"""Generate a guide to the formal proof and check its references.

The descriptions in topics.tsv are mathematical judgements. The code checks
locations and reachability, never the equivalence of mathematical arguments.
"""
import argparse
import csv
from collections import Counter, deque
from io import StringIO
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE/'source'))
from audit import check, landmarks, STATEMENTS, SECTIONS

INTEGER = 'ResidueGrowth.Grid.via_integer_test'
SPECIAL = ('arithmetic_family', 'prescribed_intervals', 'bound_on_nearest_zero')


def read(tsv):
    with tsv.open(encoding='utf-8', newline='') as f:
        yield from csv.DictReader(f, delimiter='\t')


def as_table(cols, rows):
    text = StringIO()
    writer = csv.writer(text, delimiter='\t', lineterminator='\n')
    writer.writerow(cols.split())
    writer.writerows(rows)
    return text.getvalue()


def generate(path, value, write):
    data = value.encode('utf-8')
    if write:
        path.write_bytes(data)
    else:
        check(path.read_bytes() == data, ('stale guide', str(path)))


def bfs(graph, roots, values_only=False):
    parent = dict.fromkeys(roots)
    queue = deque(roots)
    while queue:
        current = queue.popleft()
        s = graph[current]
        deps = set(s['value_uses'].split())
        if not values_only:
            deps.update(s['type_uses'].split())
        for next_name in sorted(deps):
            if next_name not in parent:
                parent[next_name] = current
                queue.append(next_name)
    return parent


def path_to(parent, item):
    if item not in parent:
        return []
    out = []
    while item is not None:
        out.append(item)
        item = parent[item]
    return out[::-1]


class Project:
    def __init__(self, root):
        self.root = root
        inv = root/'inventory'
        self.files = {r['module']: r['file'] for r in read(inv/'modules.tsv')}
        self.graph = {r['name']: r for r in read(inv/'declarations.tsv')}
        checks = [r['name'] for r in read(inv/'roots.tsv')]
        check(INTEGER in checks, 'missing proof root')
        self.integer = bfs(self.graph, [INTEGER])
        self.aux = bfs(self.graph, [n for n in checks if n != INTEGER])
        check(set(self.integer) == {k for k,d in self.graph.items() if d['scope']=='proof'}, 'proof graph')
        check(self.integer.keys() | self.aux.keys() == {k for k,d in self.graph.items()
             if d['scope'] in ('proof','supplement')}, 'all project roots')
        self.source = {}
        self.special = {}
        filename = 'tools/Verification/Manuscript.lean'
        for i, line in enumerate((root/filename).read_text(encoding='utf-8').splitlines(), 1):
            for k in SPECIAL:
                if line.startswith('theorem '+k+' '):
                    self.special[k] = i
        check(len(self.special) == len(SPECIAL), 'missing extra statement')
        for name in SPECIAL:
            check('Manuscript.'+name not in self.graph, name)

    def location(self, n):
        d = self.graph[n]
        file = self.files[d['module']]
        if file not in self.source:
            self.source[file] = (self.root/file).read_text(encoding='utf-8').splitlines()
        a, b = int(d['first']), int(d['last'])
        check(1 <= a <= b <= len(self.source[file]), (n, file, a, b))
        return file, a, b

    def report(self, n):
        if n in self.integer:
            return 'proof'
        check(n in self.aux, ('unused selection', n))
        return 'supplement'

    def trace(self, item, mode):
        parent = {'proof':self.integer, 'supplement':self.aux}[mode]
        if item not in self.graph:
            names = sorted(k for k in self.graph if k.endswith('.'+item) and k in parent)
            check(len(names) == 1, ('provide a unique declaration name', item, names[:12]))
            item = names[0]
        route = path_to(parent, item)
        check(route, ('unreachable', item, mode))
        previous = None
        for index, name in enumerate(route):
            d = self.graph[name]
            how = 'root' if previous is None else '+'.join(
                label for label in ('type','value') if name in previous[label+'_uses'].split())
            print(index, how, name, self.files[d['module']]+':'+(d['first'] or '?'))
            previous = d


def fmt_link(k, d):
    prefix = k.split(':')[0]
    number = d['number']
    if prefix in STATEMENTS:
        name = STATEMENTS[prefix]+' '+number
    elif prefix in ('eq', 'fg', 'gh'):
        name = '('+number+')'
    elif prefix == 'fig':
        name = 'Fig. '+number
    else:
        name = 'p. '+str(d['page'])
    return '['+name+'](source/'+d['source']+'#L'+str(d['line'])+')'


def section_name(s):
    return 'Appendix '+s if s in ('A','B') else 'Section '+s


def steps(parent, n):
    route = path_to(parent, n)
    return len(route)-1 if route else ''


def guide(project):
    sections, labels, _, _ = landmarks()
    items = list(read(HERE/'topics.tsv'))
    headings = {item['section'] for item in items}
    check(headings == set(SECTIONS), ('section coverage', headings))
    scope = {}
    topic_names, references = set(), set()
    anchors = []
    body = []
    table = []
    for sec, info in sections.items():
        title = info['title']
        p = labels[info['key']]['page']
        group = [x for x in items if x['section'] == sec]
        key = 'section-'+sec.lower()
        table.append(f'| [{sec}](#{key}) | {title} | [p. {p}](ordinary-rh.pdf#page={p}) | {len(group)} |')
        body += [f'<a id="{key}"></a>', '', '## '+section_name(sec)+' · '+title, '']
        for item in group:
            name = item['topic']
            check(name not in topic_names, ('duplicate topic', name))
            topic_names.add(name)
            keys = item['anchors'].split()
            names = item['lean'].split()
            check(keys and (bool(names) == (sec != '11')) and len(set(names)) == len(names), name)
            check(not references.intersection(keys), ('repeated anchors', name, references.intersection(keys)))
            check(all(labels[t]['section'] == sec for t in keys), ('section mismatch', sec, keys))
            references.update(keys)
            keys = sorted(keys, key=lambda t: labels[t]['page'])
            cited = [fmt_link(k, labels[k]) for k in keys]
            parts = []
            for n in names:
                tag = project.report(n)
                scope[n] = tag
                file, start, end = project.location(n)
                route = [steps(parent, n) for parent in (project.integer, project.aux)]
                anchors.append((sec, name, n, tag, file, start, end, *route))
                short = '.'.join(n.split('.')[-2:])
                parts.append(f'[`{short}`](../{file}#L{start}) ({tag})')
            body += ['### '+name,'',item['use'],'',item['scope'],'',
                     'Paper · '+' · '.join(cited),'']
            if parts:
                body += ['Lean · '+' · '.join(parts),'']
            if sec == '9' and 'eq:cycles' in keys:
                body += ['Additional scalar example · [tools/Verification/PrimeCoefficient.lean](../tools/Verification/PrimeCoefficient.lean)', '']
        if sec == '1':
            checks = [f'[`Manuscript.{k}`](../tools/Verification/Manuscript.lean#L{project.special[k]})'
                      for k in SPECIAL]
            body += ['**A separate check of the quantifiers**','',
                     ' · '.join(checks),'',
                     'The first check gives the strict sample bound at the computed exponent. '
                     'The second bounds the fraction of geometric intervals with no successful sample, including the ends of the translated cells in the prime sum. The third deduces the nearest-pair bound from the integer comparison. '
                     'The final theorem does not depend on these additional checks.','']
    navigation = {'refs:page', 'author:note'} | {k for k in labels if k.startswith('toc:')}
    check(references == labels.keys()-navigation, ('missing or extra labels', (labels.keys()-navigation)^references))
    return body, table, anchors, Counter(scope.values()), labels


def write_guide(project, write):
    body, table, anchors, counts, labels = guide(project)
    heads = ('section topic declaration used_by file first last proof_edges '
             'supplement_edges')
    data = as_table(heads, anchors)
    generate(HERE/'anchors.tsv', data, write)
    target = as_table('label section source line number page destination',
                      [(name, *x.values()) for name,x in labels.items()])
    generate(HERE/'landmarks.tsv', target, write)
    n = sum(counts.values())
    summary = (f'{len(table)} headings, {sum(1 for _ in read(HERE/"topics.tsv"))} topics, {len(labels)} labels, '
               f'{n} distinct project declarations')
    intro = [
        '# The paper and its Lean formalization', '',
        'The [formal theorem](../RH/Theorem.lean) combines a proof of all the integer comparisons with an implication to Mathlib’s Riemann hypothesis. The [interval test](#section-1) bounds a weighted sum at one sample. The [finite comparison](#section-9) supplies the exponent and the samples. The [coefficient bound](#section-10) and [nearest poles](#section-10) give the inequality for the real parts of the zeros.', '',
        'The [dependency diagram](ordinary-rh.pdf#page=4) connects the main results in the paper. The links below identify mathematical counterparts in Lean. A checked dependency path establishes the use of a declaration. The guide records separately where the formal and written arguments differ.', '',
        summary+'. The paper links lead to the corresponding TeX source lines. Page links refer to the [PDF](ordinary-rh.pdf). The [label index](landmarks.tsv) gives the full coordinates of each reference. The [declaration index](anchors.tsv) lists full names and distances.', '',
        '## Reachability in the Lean proof', '',
        '| Mark | Distinct declarations | Reachability in this selection |',
        '|---|---:|---|',
        f'| proof | {counts["proof"]} | Used by the final theorem, possibly also by other checks |',
        f'| supplement | {counts["supplement"]} | Used only by [supplementary construction checks](../inventory/roots.tsv) |', '',
        'Each edge is a reference in a type or a body. A distance of zero identifies a root. An empty distance means that this declaration is unreachable from those roots. The three checks noted in Section 1 and the scalar example in Section 9 are separate checks. Section 11 contains further arguments in the paper only.', '',
        'For a shortest path run `python3 -B paper/correspondence.py --trace Disk.primeGenerator`. To trace from a supplementary declaration add `--root supplement`. See the [instructions](README.md) for index verification.', '',
        '## Contents', '',
        '| Section | Subject | First page | Topics |', '|---|---|---:|---:|']
    generate(HERE/'CORRESPONDENCE.md', ('\n'.join([*intro, *table, '', *body]).strip()+'\n'), write)
    print(summary)
    print('Reachability among selected declarations', dict(counts))


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument('--project', type=Path, default=HERE.parent, help='Lean project directory')
    arg.add_argument('--write', action='store_true', help='regenerate the tracked indexes')
    arg.add_argument('--trace', metavar='NAME', help='print a dependency path instead of checking the indexes')
    arg.add_argument('--root', choices=['proof','supplement'], default='proof')
    options = arg.parse_args()
    project = Project(options.project.resolve())
    if options.trace:
        project.trace(options.trace, options.root)
    else:
        write_guide(project, options.write)


if __name__ == '__main__':
    main()
