"""Check the standalone build. Only files in this source directory are read."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from subprocess import check_output
import csv
import re
from urllib.parse import urlparse
from unicodedata import normalize

HERE = Path(__file__).resolve().parent
SECTIONS = [str(i) for i in range(1, 12)]+['A','B']
STATEMENTS = dict(th='Theorem', prop='Proposition', lem='Lemma', cor='Corollary',
                  rem='Remark', con='Construction', ex='Example', **{'def': 'Definition'})


def check(ok, message):
    if not ok:
        raise ValueError(message)


def landmarks(folder=HERE):
    """Read the label numbers, rendered pages and TeX sites in input order."""
    aux = (folder/'build/paper.aux').read_text(encoding='utf-8')
    labels = {}
    for line in aux.splitlines():
        if not line.startswith(r'\newlabel{'):
            continue
        m = re.fullmatch(r'\\newlabel\{([^}]+)\}\{\{([^}]*)\}\{(\d+)\}\{.*\}\{([^}]+)\}\{\}\}', line)
        check(m, ('unknown label record', line))
        key, num, page, dst = m.groups()
        check(key not in labels, ('duplicate key in auxiliary file', key))
        labels[key] = dict(number=num, page=int(page), destination=dst)

    found, sections, files, refs = {}, {}, [], []
    section = 'Title'
    marking = None
    def walk(name):
        nonlocal section, marking
        file = folder/(name+'.tex')
        check(file not in files, ('repeated include', file))
        files.append(file)
        for i, raw in enumerate(file.read_text(encoding='utf-8').splitlines(), 1):
            line = re.split(r'(?<!\\)%', raw, 1)[0]
            keys = [k for k in re.findall(r'\\(?:label|art)\{([^}]+)\}', line)
                    if not k.startswith('#')]
            m = re.search(r'\\sect\{(.+?)\}\{([^}]+)\}', line)
            if m and not m[2].startswith('#'):
                keys.insert(0, m[2])
            elif (header := re.search(r'\\section\{([^}]+)\}',line)):
                if not header[1].startswith("#"):
                    marking = header[1]
            if 'toc:main' in keys:
                section = 'Contents'
            if 'author:note' in keys:
                section = 'Provenance'
            if 'refs:page' in keys:
                section = 'References'
            if marking and keys:
                k=keys[0]
                section = labels[k]['number']
                check(labels[k]['destination'] in ('section.'+section,'appendix.'+section), (marking,k))
                check(section not in sections, ('duplicate section',section))
                sections[section] = dict(title=marking,key=k)
                marking=None
            for k in keys:
                check(k in labels and k not in found, ('bad label', name, i, k))
                found[k] = dict(section=section, source=file.name, line=i, **labels[k])
            if name not in ('figure-style','paper','navigation'):
                for k in re.findall(r'\\(?!href)[a-z]*ref(?:number)?\*?\{([^}]+)\}', line):
                    if not k.startswith('#'):
                        refs.append((name, i, k))
                for k in re.findall(r'\\hyperref\[([^]]+)\]', line):
                    if not k.startswith('#'):
                        refs.append((name, i, k))
            for child in re.findall(r'\\input\{([^}]+)\}', line):
                walk(child)
    walk('paper')
    check(set(files) == set(folder.glob('*.tex')), ('unread sources', set(folder.glob('*.tex'))-set(files)))
    check(labels.keys() == found.keys(), ('unlocated labels', set(labels)-set(found)))
    check(list(sections) == SECTIONS, ('section sequence', list(sections)))
    for file, i, k in refs:
        check(k in found, ('unresolved reference', file, i, k))
    for tag, kind in STATEMENTS.items():
        labelled = [k for k in found if k.startswith(tag+':')]
        numbered = len(labelled)
        check(all(found[k]['destination'].startswith('theorem.') for k in labelled), (kind,labelled))
        environments = sum(f.read_text(encoding='utf-8').count(r'\begin{'+kind.lower()+'}') for f in files)
        check(numbered == environments, ('unlabelled statement', kind, environments, numbered))
    return sections, found, files, refs


def heading_list(folder=HERE):
    """Read every numbered heading in the ToC, including its nested levels."""
    counts = [0,0,0]
    seen = {}
    for line in (folder/'build/paper.toc').read_text(encoding='utf-8').splitlines():
        head = re.match(r'\\contentsline \{((?:sub){0,2}section)\}\{\\numberline ',line)
        if not head:
            continue
        m = re.fullmatch(r'\\contentsline \{((?:sub){0,2}section)\}\{\\numberline \{([.0-9AB]+)\}(.*)\}\{(\d+)\}\{([^}]+)\}[%\s]*',line)
        check(m,('malformed contents entry',line))
        kind, number, title, pg, dst = m.groups()
        depth = kind.count('sub')
        counts[depth] += 1
        counts[depth+1:] = [0]*(2-depth)
        if number in ('A','B'):
            check(depth == 0 and counts[0] == (12 if number=='A' else 13), ('appendix order', number))
        else:
            check(number == '.'.join(str(i) for i in counts[:depth+1]), ('heading sequence',number))
        check(number not in seen and (not depth or number.rpartition('.')[0] in seen),
              ('parent heading',number))
        seen[number] = (title,int(pg),dst)
    return seen


def check_outline(branch, headings, destinations, page):
    """A bookmark must have the right parent even when the page number agrees."""
    seq = []
    def traverse(items,parent):
        last = None
        for x in items:
            if isinstance(x,list):
                check(last is not None, 'unattached bookmark')
                if last != 'Figures':
                    traverse(x, last)
                continue
            last=x.title
            m=re.match(r'^((?:\d+|[AB])(?:\.\d+)*) (.+)$',x.title)
            if not m:
                check(not parent,('unattached unnumbered bookmark',parent,x.title))
                continue
            num, title=m.groups()
            check(num in headings,('unexpected bookmark',x.title))
            expected, pg, dst = headings[num]
            check(num.rpartition('.')[0]==parent,('wrong parent',num,parent))
            check(destinations.get(dst)==page(x)==pg,('wrong page',num,page(x),pg))
            if '\\' not in expected and '{' not in expected and '$' not in expected:
                check(title == expected,('different heading',num,title,expected))
            last=num
            seq.append(num)
    traverse(branch,'')
    check(seq == list(headings), ('bookmark order',set(seq)^set(headings)))


def entries(seq):
    for obj in seq:
        if isinstance(obj, list):
            yield from entries(obj)
        else:
            yield obj


def main():
    from pypdf import PdfReader
    build = HERE/'build'
    pdf = build/'paper.pdf'
    log = (build/'paper.log').read_text(encoding='utf-8', errors='replace')
    errors = [x for x in log.splitlines() if re.search(
        r'Overfull|LaTeX (?:Font )?Warning|pdfTeX warning|Package .* Warning|Missing character:|^!', x)]
    check(not errors, errors)
    sections, labels, files, refs = landmarks()
    reader = PdfReader(pdf)
    n = len(reader.pages)
    destinations = reader.named_destinations
    def page(obj):
        j = reader.get_destination_page_number(obj)
        check(j is not None and 0 <= j < n, ('invalid navigation', obj))
        return j+1
    positions = {k: page(v) for k, v in destinations.items()}
    for k, d in labels.items():
        check(positions.get(d['destination']) == d['page'], ('label to page', k, d, positions.get(d['destination'])))
    links = Counter()
    targets = {}
    uris = set()
    for i, p in enumerate(reader.pages, 1):
        check((float(p.mediabox.width), float(p.mediabox.height)) == (612., 792.), ('page size', i))
        for item in p.get('/Annots', []):
            item = item.get_object()
            if item.get('/Subtype') != '/Link':
                continue
            action = item.get('/A', {})
            if action.get('/S') == '/URI':
                uri = str(action['/URI'])
                parts = urlparse(uri)
                check(parts.scheme in ('http', 'https') and parts.netloc, ('malformed link', i, uri))
                links['outside'] += 1
                uris.add(uri)
            else:
                target = item.get('/Dest', action.get('/D'))
                check(target in positions, ('unresolved PDF link', i, target))
                links['internal'] += 1
                targets.setdefault(i, set()).add(str(target))

    def require_links(pg, keys):
        wanted = {labels[key]['destination'] for key in keys}
        check(wanted <= targets.get(pg, set()), ('missing links', pg, wanted - targets.get(pg, set())))

    start=labels[sections['1']['key']]['page']
    check(labels['toc:main']['page'] == 1 and labels['th:rh']['page']==start==2,
          'the single page of abstract and contents should precede the theorem')
    headings = heading_list()
    require_links(1, [sections[k]['key'] for k in SECTIONS]+['author:note','refs:page'])
    check_outline(reader.outline,headings,positions,page)
    for k, data in sections.items():
        title, pg, target=headings[k]
        entry=labels[data['key']]
        check((data['title'],entry['page'],entry['destination'])==(title,pg,target),
              ('top-level heading',k,data,entry))
    print('Verified printed contents and all numbered bookmark levels',len(headings))
    check(labels['sec:poles']['page']<=labels['end:proof']['page']<=labels['sec:recovery']['page']
          <=labels['sec:scope']['page']<=labels['sec:verification']['page']<=labels['author:note']['page']<=labels['refs:page']['page'],
          'order of theorem, consequences and scope')
    outline = [(e.title, page(e)) for e in entries(reader.outline)]
    figindex = {int(m[1]): pg for title, pg in outline if (m := re.match(r'^(\d+)\. ', title))}
    figures = {int(d['number']): d['page'] for k, d in labels.items() if k.startswith('fig:')}
    check(sorted(figures) == list(range(1, len(figures)+1)), 'figure numbering')
    check(figindex == figures, ('incorrect figure bookmarks', figindex.items() ^ figures.items()))
    for s, info in sections.items():
        pg = labels[info['key']]['page']
        hit = [title for title, p in outline if p == pg and title.startswith(s+' ')]
        check(hit, ('missing section bookmark', s, pg))
    for kind, depth in [('subsection',1),('subsubsection',2)]:
        count = sum(len(re.findall(r'^\\'+kind+r'\{', f.read_text(encoding='utf-8'), re.M)) for f in files)
        if kind == 'subsection':
            count += sum(len(re.findall(r'^\\sect\{', f.read_text(encoding='utf-8'), re.M)) for f in files)
        check(count == sum(k.count('.')==depth for k in headings),
              ('unlisted heading',kind,count))
    fonts = check_output(['pdffonts', str(pdf)], text=True).splitlines()[2:]
    check(fonts and all(f.split()[-5] == 'yes' for f in fonts), 'unembedded font')
    pages = check_output(['pdftotext', '-layout', str(pdf), '-']).decode().split('\f')
    if not pages[-1].strip():
        pages.pop()
    check(len(pages) == n, 'page boundary count')
    for i, data in enumerate(pages, 1):
        check(len(data.strip()) > 65, ('empty page', i))
        check('??' not in data and '\ufffd' not in data, ('extracted text', i))
    front = ' '.join(normalize('NFKC',pages[0]).split())
    for k in SECTIONS:
        title,pg,_=headings[k]
        check(f'{k} {title}' in front, ('printed entry',k,title,pg))
        check(re.search(re.escape(f'{k} {title}')+r'[\s.]+?'+str(pg)+r'\b',front),
              ('page in printed contents',k,pg))
    for k in headings:
        if '.' in k:
            check(k+' '+headings[k][0] not in front,('subordinate heading on cover',k))
    current = 'Contents'
    first = outline.index(('Figures',1))
    toc = outline[:first]
    check(toc[0][0] == reader.metadata.title, 'title differs from bookmark')
    running = {}
    for label, dest in toc[1:]:
        if re.match(r'^(?:\d+|[AB])\.\d+',label):
            continue
        m = re.match(r'^(\d+|[AB]) (.+)$', label)
        if m and m[1] in sections:
            check(dest == labels[sections[m[1]]['key']]['page'], ('section destination', label))
            check(m[2] == sections[m[1]]['title'], ('section title',label,m[2]))
            head = m[1]+'. '+m[2]
        else:
            check(label in ('References','Sources and author contributions'),('unexpected heading',label))
            head = label
        running.setdefault(dest,[]).append(head)
    for i, data in enumerate(pages, 1):
        if i == 1:
            continue
        possible = running.get(i, [current])
        current = possible[-1]
        first_line = ' '.join(normalize('NFKC', data.strip().splitlines()[0]).split())
        check(first_line in possible, ('page header',i,possible,first_line))
    print('Running heads on all pages following the title', n-1)
    print('Pages', n, 'abstract and contents', start-1,
          'end of proof',labels['end:proof']['page'],
          'first appendix page',labels['sec:scope']['page'])
    counts = Counter(k.partition(':')[0] for k in labels)
    print('TeX files', len(files), 'sections', len(sections),
          'labels', len(labels), 'source reference calls', len(refs))
    print('Statement and example counts', {v: counts[k] for k,v in STATEMENTS.items()})
    print('Named destinations', len(positions), 'bookmarks', len(outline),
          'figure bookmarks', len(figures), 'embedded fonts', len(fonts))
    print('Internal links', links['internal'], 'external annotations', links['outside'],
          'distinct URLs', len(uris), '(syntax checked offline)')
    print('PDF SHA256', sha256(pdf.read_bytes()).hexdigest())
    with (build/'landmarks.tsv').open('w', encoding='utf-8', newline='') as out:
        t = csv.writer(out, delimiter='\t', lineterminator='\n')
        t.writerow(['label','section','source','line','number','page','destination'])
        for k, a in labels.items():
            t.writerow([k, *a.values()])


if __name__ == '__main__':
    main()
