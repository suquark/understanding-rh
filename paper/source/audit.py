"""Check a self-contained six-part manuscript against its TeX, PDF and navigation."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from io import BytesIO
from itertools import chain
from subprocess import check_output
import csv
import re
from urllib.parse import urlparse
from unicodedata import normalize
from xml.etree import ElementTree

HERE = Path(__file__).resolve().parent
PARTS = {'I': (1, 3), 'II': (4, 7), 'III': (8, 10),
         'IV': (11, 14), 'V': (15, 16), 'VI': (17, 17)}
APPENDICES = ['A', 'B', 'C', 'D', 'E']
SECTIONS = [str(i) for i in range(1, 18)]+APPENDICES
PARENT = {str(i): part for part,(a,b) in PARTS.items() for i in range(a,b+1)}
BACK = {'author:note': 'Sources and author contributions', 'refs:page': 'References'}
STATEMENTS = dict(th='Theorem', prop='Proposition', lem='Lemma', cor='Corollary',
                  rem='Remark', con='Construction', ex='Example', **{'def': 'Definition'})
LEVEL = {'section': 0, 'subsection': 1, 'subsubsection': 2}


def check(ok, message):
    if not ok:
        raise ValueError(message)


def plain(s):
    return ' '.join(normalize('NFKC',s).replace('\u00ad','').split())


def title_text(s):
    """Plain-text headings are checked even if the typesetting contains spacing commands."""
    s = re.sub(r'\\texorpdfstring\s*\{[^{}]*\}\s*\{([^{}]*)\}',r'\1',s)
    s = s.replace(r'\&','&').replace('~',' ').replace(r'\protect','')
    s = s.replace(r'\,',' ').replace(r'\!','').replace(r'\space',' ')
    s = s.replace('---','—').replace('--','–').replace('``','“').replace("''",'”')
    s = s.replace(r'\(','').replace(r'\)','').replace('$','')
    check(not re.search(r'[\\{}]',s), ('unsupported heading markup',s))
    return plain(s)


def argument(s, i):
    """Read a balanced TeX argument and return its contents and end offset."""
    while i < len(s) and s[i].isspace():
        i += 1
    check(i < len(s) and s[i]=='{',('expected braced argument',s[i:i+100]))
    start = i+1
    depth = 1
    i += 1
    while i < len(s):
        if s[i] == '\\':
            i += 2
            continue
        if s[i]=='{':
            depth += 1
        elif s[i]=='}':
            depth -= 1
            if not depth:
                return s[start:i], i+1
        i += 1
    raise ValueError(('unterminated argument',s[start:start+100]))


def labels_from_aux(folder):
    labels={}
    for line in (folder/'build/paper.aux').read_text(encoding='utf-8').splitlines():
        if not line.startswith(r'\newlabel{'):
            continue
        m = re.fullmatch(r'\\newlabel\{([^}]+)\}\{\{([^}]*)\}\{(\d+)\}\{.*\}\{([^}]+)\}\{\}\}',line)
        check(m,('unknown label record',line))
        key,num,page,dst=m.groups()
        check(key not in labels,('duplicate key in auxiliary file',key))
        labels[key]=dict(number=num,page=int(page),destination=dst)
    return labels


class Sources:
    """Follow input order. Macro definitions never create headings or labels."""
    commands = re.compile(r'\\(division|sect|section|subsection|subsubsection|input|label|art)\s*(?=\{)')

    def __init__(self,folder):
        self.folder=Path(folder)
        self.labels=labels_from_aux(self.folder)
        self.found,self.sections,self.parts={},{},{}
        self.files,self.refs,self.headings,self.readouts=[],[],[],[]
        self.ref_targets, self.citations = Counter(),Counter()
        self.bibliography=set()
        self.numbers=Counter()
        self.section,self.part='Title',None
        self.pending=None
        self.walk('paper')
        check(set(self.files)==set(self.folder.glob('*.tex')),
              ('unread sources',set(self.folder.glob('*.tex'))-set(self.files)))
        check(self.labels.keys()==self.found.keys(),('unlocated labels',set(self.labels)-set(self.found)))
        check(self.pending is None,('missing section label',self.pending))
        check(list(self.parts)==list(PARTS),('part sequence',list(self.parts)))
        check(list(self.sections)==SECTIONS,('section sequence',list(self.sections)))
        for file,i,k in self.refs+self.readouts:
            check(k in self.found,('unresolved reference',file,i,k))
        check(set(self.citations)<=self.bibliography,('unresolved citations',set(self.citations)-self.bibliography))
        for tag,kind in STATEMENTS.items():
            labelled=[k for k in self.found if k.startswith(tag+':')]
            check(all(self.found[k]['destination'].startswith('theorem.') for k in labelled),(kind,labelled))
            total=sum(f.read_text(encoding='utf-8').count(r'\begin{'+kind.lower()+'}') for f in self.files)
            check(len(labelled)==total,('unlabelled statement',kind,total,len(labelled)))

    def record(self,key,file,i):
        check(key in self.labels and key not in self.found,('bad label',file,i,key))
        d=self.labels[key]
        if key in ('notation:first','notation:second'):
            self.section='Notation'
        if key=='toc:main':
            self.section='Contents'
        if key in BACK:
            self.section='Provenance' if key=='author:note' else 'References'
        if self.pending is not None:
            number=d['number']
            check(d['destination'] in ('section.'+number,'appendix.'+number),('section label',key,d))
            check(number not in self.sections,('duplicate section',number))
            check(self.part==PARENT.get(number),('section under wrong part',number,self.part))
            self.section=number
            self.sections[number]=dict(title=self.pending,key=key)
            self.pending=None
        self.found[key]=dict(section=self.section,source=file.name,line=i,**d)

    def walk(self,name):
        f=self.folder/(name+'.tex')
        check(f not in self.files,('repeated include',f))
        self.files.append(f)
        raw=f.read_text(encoding='utf-8')
        s=re.sub(r'(?<!\\)%[^\n]*','',raw)
        for m in self.commands.finditer(s):
            kind=m[1]
            i=s.count('\n',0,m.start())+1
            arg,end=argument(s,m.end())
            if arg.startswith('#') or '#1' in arg:
                continue
            if kind=='input':
                self.walk(arg.removesuffix('.tex'))
                continue
            if kind in ('art','label'):
                if '#' not in arg:
                    self.record(arg,f,i)
                continue
            if kind=='division':
                title,_=argument(s,end)
                key='part:'+arg
                check(key in self.labels,('unlabelled part',key))
                d=self.labels[key]
                num=d['number']
                check(num in PARTS and num not in self.parts,('part number',key,d))
                check(d['destination']=='part.'+str(len(self.parts)+1),('part destination',key,d))
                check(PARTS[num][0]==1+len(self.sections),('part boundary',key,list(self.sections)))
                self.part,self.section=num,num
                self.parts[num]=dict(title=plain(title),key=key)
                self.headings.append(('part',plain(title),str(f.name),i))
                self.record(key,f,i)
                continue
            if kind=='section':
                check(self.pending is None,('missing section label',self.pending))
                if len(self.sections)==len(PARENT):
                    self.part=None
                self.pending=plain(arg)
            self.headings.append(('subsection' if kind=='sect' else kind,plain(arg),str(f.name),i))
            if kind=='sect':
                key,_=argument(s,end)
                self.record(key,f,i)
        for m in re.finditer(r'\\((?!href)[a-zA-Z]*ref(?:number)?\*?)\s*\{([^}]+)\}|\\hyperref\[([^]]+)\]',s):
            cmd=m[1] or 'hyperref'
            key=m[2] or m[3]
            if '#' in key:
                continue
            calls=self.readouts if cmd.endswith('number') else self.refs
            calls.append((name,s.count('\n',0,m.start())+1,key))
            if not cmd.endswith(('*','number')):
                self.ref_targets[key]+=1
                if cmd in ('ref','secref','thref','propref','lemref','eqref'):
                    self.numbers[key]+=1
        for m in re.finditer(r'\\cite(?:\[[^\]]*\]){0,2}\s*\{([^}]+)\}',s):
            self.citations.update(x.strip() for x in m[1].split(','))
        for k in re.findall(r'\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}',s):
            check(k not in self.bibliography,('duplicate bibliography key',k))
            self.bibliography.add(k)


def landmarks(folder=HERE):
    """Preserve the four-field return value used by check_figures.py."""
    source=Sources(folder)
    return source.sections,source.found,source.files,source.refs


def heading_list(folder=HERE,source=None):
    """Roman parts, continuous decimal sections, five appendices and nested titles."""
    source=source or Sources(folder)
    counts=[0,0,0]
    current=None
    seen={}
    printed_back=[]
    levels=[]
    for line in (Path(folder)/'build/paper.toc').read_text(encoding='utf-8').splitlines():
        m=re.match(r'\\contentsline\s*\{(part|(?:sub){0,2}section)\}',line)
        if not m:
            continue
        kind=m[1]
        item,end=argument(line,m.end())
        pg,end=argument(line,end)
        dst,end=argument(line,end)
        check(pg.isdigit() and not line[end:].strip(' %\t'),('malformed contents entry',line))
        pg=int(pg)
        if kind=='part':
            check(item.startswith(r'\partentry'),('missing part heading',item))
            code,pos=argument(item,len(r'\partentry'))
            name,pos=argument(item,pos)
            span,pos=argument(item,pos)
            check(code in PARTS and not item[pos:].strip(),('malformed part',item))
            first,last=PARTS[code]
            check(span==(str(first) if first==last else f'{first}--{last}'),('section range',code,span,first,last))
            item=r'\numberline{'+code+'}'+name
        if not item.startswith(r'\numberline'):
            check(title_text(item) in BACK.values(),('unexpected unnumbered contents item',line))
            printed_back.append((title_text(item),pg,dst))
            continue
        check(not printed_back,('numbered title after bibliography',line))
        number,off=argument(item,len(r'\numberline'))
        title=plain(item[off:])
        check(number not in seen,('duplicate numbered heading',number))
        levels.append((kind,title))
        if kind=='part':
            check(number in PARTS and PARTS[number][0]==counts[0]+1,('wrong part boundary',number,counts))
            current=number
            anchor=source.parts[number]
        else:
            depth=LEVEL[kind]
            counts[depth]+=1
            counts[depth+1:]=[0]*(2-depth)
            parent=SECTIONS[counts[0]-1] if 1<=counts[0]<=len(SECTIONS) else ''
            want='.'.join([parent]+[str(i) for i in counts[1:depth+1]])
            check(number==want,('heading sequence',number,want))
            if depth:
                check(dst==kind+'.'+number,('subheading target',kind,number,dst))
            if depth==0:
                if number in APPENDICES:
                    current=None
                check(PARENT.get(number)==current,('incorrect parent in contents',number,current))
                anchor=source.sections[number]
            else:
                check(number.rpartition('.')[0] in seen,('missing parent heading',number))
                anchor=None
        if anchor:
            d=source.found[anchor['key']]
            check((title_text(anchor['title']),d['page'],d['destination'])==(title_text(title),pg,dst),
                  ('heading and label differ',number,anchor,pg,dst))
        seen[number]=(title,pg,dst)
    check(list(x for x in seen if x in PARTS)==list(PARTS),('parts missing from contents',list(seen)))
    check([x for x in seen if x in SECTIONS]==SECTIONS,'sections missing from contents')
    children=Counter(num.rpartition('.')[0] for num in seen if '.' in num)
    check(all(k>1 for k in children.values()),('single numbered child',[p for p,k in children.items() if k==1]))
    check(len(source.headings)==len(levels),('unlisted heading',len(source.headings),len(levels)))
    for (kind,title,file,i),(k,t) in zip(source.headings,levels):
        check((kind,title_text(title))==(k,title_text(t)),('heading text or order',file,i,title,k,t))
    expected=[(title,source.labels[key]['page'],source.labels[key]['destination']) for key,title in BACK.items()]
    check(printed_back==expected,('back matter in contents',printed_back,expected))
    starts=[pg for _,pg,_ in seen.values()]+[p for _,p,_ in printed_back]
    check(starts==sorted(starts),'contents pages out of order')
    return seen


def figure_bookmarks(folder,labels):
    """Match every bookmark to its named figure, including two figures on one page."""
    raw=(folder/'navigation.tex').read_text(encoding='utf-8')
    records=[]
    pattern=r'\\bookmark\[level=1,dest=figure\.\\getrefnumber\{([^}]+)\}\]\{\\getrefnumber\{([^}]+)\}\.\s*(.+)\}'
    for line in raw.splitlines():
        if not line.startswith(r'\bookmark[level=1,dest=figure.'):
            continue
        m=re.fullmatch(pattern,line.strip())
        check(m,('malformed figure bookmark',line))
        key,shown,title=m.groups()
        check(shown==key and key in labels,('figure number and target',line))
        d=labels[key]
        check(d['number']==str(len(records)+1),('figure order',key,d))
        records.append((d['number']+'. '+title_text(title),d['page'],d['destination']))
    check(len(records)==sum(k.startswith('fig:') for k in labels),'missing figure bookmarks')
    return records


def outline_entries(items,parent=None):
    """Flatten actual children only after recording their actual parent."""
    last=None
    for x in items:
        if isinstance(x,list):
            check(last is not None and x,('unattached bookmark branch',parent))
            yield from outline_entries(x,last)
            last=None
        else:
            yield parent,x
            last=x


def check_outline(reader,source,headings,positions,page):
    expected=[('start',None,reader.metadata.title,1,'start.0'),('contents',None,'Contents',2,'contents.0'),('notation',None,'Notation',3,'notation.0')]
    for number,(title,pg,dst) in headings.items():
        if '.' in number:
            parent=number.rpartition('.')[0]
        else:
            parent=PARENT.get(number)
        label=number+' '+title_text(title)
        if number in PARTS:
            first,last=PARTS[number]
            span=f'Section {first}' if first==last else f'Sections {first}–{last}'
            label=f'Part {number} ({span}). '+title_text(title)
        expected.append((number,parent,label,pg,dst))
    for k,title in BACK.items():
        d=source.labels[k]
        expected.append((k,None,title,d['page'],d['destination']))
    expected.append(('figures',None,'Figures',1,None))
    for i,(title,pg,dst) in enumerate(figure_bookmarks(source.folder,source.labels),1):
        expected.append(('fig:'+str(i),'figures',title,pg,dst))
    # The examples share the theorem sequence and have a separate PDF bookmark group.
    examples=[(k,d) for k,d in source.found.items() if k.startswith('ex:')]
    series=[int(d['number']) for k,d in source.found.items() if k.split(':')[0] in STATEMENTS]
    check(series==list(range(1,len(series)+1)),'gap or duplicate in the theorem sequence')
    check(examples and len(examples)==40,'missing worked example')
    d=examples[0][1]
    expected.append(('examples',None,'Examples',d['page'],d['destination']))
    for k,d in examples:
        line=(source.folder/d['source']).read_text().splitlines()[d['line']-1]
        title=re.search(r'\\begin\{example\}\[([^\]]+)\]\\label\{'+re.escape(k)+r'\}',line)
        check(title and d['section'].isdigit(),('example style or example in appendix',k))
        expected.append((k,'examples','Example '+d['number']+'. '+title.group(1),d['page'],d['destination']))
    actual=list(outline_entries(reader.outline))
    check(len(expected)==len(actual),('bookmark count',len(expected),len(actual)))
    seen={}
    for (key,parent,title,pg,dst),(owner,obj) in zip(expected,actual):
        check(title is not None and plain(obj.title)==plain(title),('bookmark title or order',key,title,obj.title))
        actual_parent=None if owner is None else seen[id(owner)]
        check(actual_parent==parent,('wrong bookmark parent',key,actual_parent,parent))
        check(page(obj)==pg,('wrong bookmark page',key,page(obj),pg))
        if dst is not None:
            check(positions.get(dst)==pg,('named destination page',key,dst,pg))
            raw=obj.indirect_reference.get_object()
            action=raw.get('/A',{})
            if hasattr(action,'get_object'):
                action=action.get_object()
            target=raw.get('/Dest',action.get('/D'))
            check(str(target)==dst,('wrong bookmark target',key,target,dst))
        seen[id(obj)]=key
    return [(x.title,page(x)) for _,x in actual]


def front_entries(source,headings):
    for number,(title,pg,dst) in headings.items():
        if number in PARTS:
            first,last=PARTS[number]
            span=f'§ {first}' if first==last else f'§§ {first}–{last}'
            yield f'Part {number} {title_text(title)} {span}',pg,dst
        elif number in SECTIONS:
            yield number+' '+title_text(title),pg,dst
    for k,title in BACK.items():
        item=source.labels[k]
        yield title,item['page'],item['destination']


def printed_words(pdf):
    """Word boxes in PDF points with the origin at the bottom left."""
    data=check_output(['pdftotext','-bbox',str(pdf),'-'])
    # A few symbol-font slots in formulas are C0 characters, forbidden in XML.
    # The separate checks on the complete extracted text use the original text.
    data=re.sub(rb'[\x00-\x08\x0b-\x0c\x0e-\x1f]',b' ',data)
    for _,p in ElementTree.iterparse(BytesIO(data),events=('end',)):
        if p.tag.rsplit('}',1)[-1]!='page':
            continue
        words=[]
        for w in p.iter():
            if w.tag.rsplit('}',1)[-1]!='word':
                continue
            x,y,r,b=[float(w.attrib[k]) for k in ('xMin','yMin','xMax','yMax')]
            words.append((plain(w.text or ''),x,r,792-(y+b)/2,792-y))
        p.clear()
        yield words


def checked_words(pdf,source,headings,destinations):
    """Check each /XYZ landing against the top left of the printed heading."""
    by_page={}
    for number,(title,p,dst) in headings.items():
        token='Part' if number in PARTS else number
        by_page.setdefault(p,[]).append((token,dst))
    for key,title in BACK.items():
        d=source.labels[key]
        by_page.setdefault(d['page'],[]).append((title.split()[0],d['destination']))
    for i,words in enumerate(printed_words(pdf),1):
        for token,dst in by_page.get(i,[]):
            d=destinations[dst]
            check(d.typ=='/XYZ' and d.left is not None and d.top is not None,
                  ('missing coordinates of heading',i,dst))
            x,y=float(d.left),float(d.top)
            # Allow 1 pt of rounding and up to one display line above the ink.
            check(any(w==token and abs(l-x)<=1 and -1<=y-top<=18
                      for w,l,r,mid,top in words),('bookmark misses heading',i,dst,token,x,y))
        yield words


def check_reference_numbers(source,rects,words):
    """Read each printed number at its link, in order within ranges such as 5–9."""
    expected=Counter()
    numbers={}
    for key,n in source.numbers.items():
        d=source.labels[key]
        dest,num=d['destination'],d['number']
        check(numbers.setdefault(dest,num)==num,('ambiguous reference number',key,d))
        expected[dest]+=n
    found=Counter()
    for i,(boxes,tokens) in enumerate(zip(rects,words,strict=True),1):
        consumed={}
        for dest,box in sorted(boxes,key=lambda row:row[1][0]):
            left,bottom,right,upper=box
            if dest not in numbers or i==source.found['toc:main']['page']:
                continue
            hit=[(w,x,y) for w,x,r,y,_ in tokens if x<=(left+right)/2<=r and bottom<=y<=upper]
            check(len(hit)==1,('cannot locate reference',i,dest,box,hit))
            token=hit[0]
            num=numbers[dest]
            pattern=re.compile(r'(?<![\d.A-Za-z])'+re.escape(num)+r'(?![\dA-Za-z]|\.\d)')
            match=pattern.search(token[0],consumed.get(token,0))
            check(match,('wrong printed cross-reference',i,dest,num,token[0]))
            consumed[token]=match.end()
            found[dest]+=1
    check(found==expected,('cross-reference count',expected-found,found-expected))


def check_contents(words,front,source,headings,rects):
    """Check complete paper contents, clickable group ranges, section titles and page numbers."""
    def clean(text):
        return re.sub(r'(§§?)\s*',r'\1 ',plain(text))
    rows=list(front_entries(source,headings))
    # The first entry and the two figure links are cross-references.
    key=source.found['notation:first']
    rows.insert(0, ('Notation',key['page'],key['destination']))
    guides=[['fig:proofmap','Figure','Structure of the proof'],
            ['fig:dependencies','Figure','Dependencies of the main theorems']]
    extras=Counter({key['destination']:2})
    for key,kind,title in guides:
        q=source.found[key]
        rows.append((kind+' '+q['number']+' '+title,q['page'],q['destination']))
        extras[q['destination']]+=2
    lines=[clean(x) for x in front.splitlines() if plain(x)]
    check(lines[0]=='Contents' and lines[-1]=='2','contents page heading and folio')
    check(len(lines)==len(rows)+2,('contents row count',len(lines)-2,len(rows)))
    parts={headings[part][2] for part in PARTS}
    expected=Counter()
    for line,(title,pg,dst) in zip(lines[1:-1],rows,strict=True):
        if dst in parts:
            check(line==title,('printed section range',title,line))
            expected[dst]+=1
        else:
            check(re.fullmatch(re.escape(title)+r'[\s.]+'+str(pg),line),
                  ('printed contents entry or page',title,pg,line))
            expected[dst]+=2
    words=[(word,(x+r)/2,y) for word,x,r,y,_ in words]
    starts=[y for token,_,y in words if token=='Contents']
    check(len(starts)==1,'cannot identify printed Contents on page 2')
    actual=Counter(dst for dst,_ in rects)
    check(actual==expected,('missing, duplicate or hidden contents links',actual-expected,expected-actual))
    previous=starts[0]
    for title,pg,dst in rows:
        boxes=sorted(box for key,box in rects if key==dst)
        def under(box):
            x0,y0,x1,y1=box
            return [w for x,w in sorted((x,w) for w,x,y in words if x0<=x<=x1 and y0<=y<=y1)]
        check(max(b[3] for b in boxes)<previous,('contents links out of order',dst,boxes))
        left=boxes[0]
        check(clean(' '.join(under(left)))==title,('contents title points elsewhere',dst,title,under(left)))
        if dst not in parts:
            right=boxes[1]
            check(left[2]<right[0],('overlapping title and page number',dst,boxes))
            check(under(right)==[str(pg)],('contents page points elsewhere',dst,pg,under(right)))
        previous=min(b[1] for b in boxes)
    return expected-extras


def check_printed_headings(source,headings,pages):
    """Compare body headings to source titles on the pages of their destinations."""
    body={}
    openers={headings[k][1] for k in PARTS}
    for i,data in enumerate(pages,1):
        rows=[line for line in data.splitlines() if line.strip()]
        body[i]='\n'.join(rows[:-1] if i in openers else rows[1:-1])
    for number,(title,pg,dst) in headings.items():
        txt=normalize('NFKC',body[pg])
        prefix='Part '+number+'.' if number in PARTS else number
        goal=prefix+' '+title_text(title)
        pattern=r'(?m)^\s*'+r'\s+'.join(re.escape(t) for t in goal.split())+r'(?=\s|$)'
        check(re.search(pattern,txt) or re.search(pattern,re.sub(r'(?<=\w)-\s*\n\s*(?=\w)','',txt)),
              ('numbered heading absent from its printed page',number,pg,title))
    for key,title in BACK.items():
        pg=source.labels[key]['page']
        check(title in plain(body[pg]),('missing back matter heading',pg,title))


def check_running(source,headings,pages):
    current='Contents'
    openers={headings[k][1]:k for k in PARTS}
    running={}
    for number in SECTIONS:
        title,pg,_=headings[number]
        group=' Part '+PARENT[number] if number in PARENT else ''
        running.setdefault(pg,[]).append(number+'. '+title_text(title)+group)
    for k,title in BACK.items():
        running.setdefault(source.labels[k]['page'],[]).append(title)
    for i,data in enumerate(pages,1):
        possible=running.get(i,[current])
        current=possible[-1]
        rows=[plain(line) for line in data.splitlines() if plain(line)]
        # The first mark supplies this page's rightmark. The last carries forward.
        if i in openers:
            check(rows[0].startswith('Part '+openers[i]+'. '),('part opening',i,rows[0]))
        elif i==source.found['fig:dependencies']['page']:
            check(rows[0]=='Dependencies of the main theorems',('reference sheet',i,rows[0]))
        elif i in (3,4):
            check(rows[0]==('Notation' if i==3 else 'Notation (continued)'),('notation header',i,rows[0]))
        elif i>4:
            check(rows[0]==possible[0],('page header',i,possible[0],rows[0]))
        check(rows[-1]==str(i),('page number',i,rows[-1]))


def check_reference_links(source,actual,toc):
    """Account for every internal citation and reference, including repeated calls."""
    expected=toc.copy()
    for k,n in source.ref_targets.items():
        expected[source.labels[k]['destination']]+=n
    for k,n in source.citations.items():
        expected['cite.'+k]+=n
    observed=Counter({dst:n for dst,n in actual.items() if not dst.startswith('Hfootnote.')})
    check(expected==observed,('internal link count by target',expected-observed,observed-expected))


def audit(folder=HERE,write=True):
    from pypdf import PdfReader
    folder=Path(folder)
    build=folder/'build'
    pdf=build/'paper.pdf'
    log=(build/'paper.log').read_text(encoding='utf-8',errors='replace')
    errors=[x for x in log.splitlines() if re.search(
        r'Overfull|LaTeX (?:Font )?Warning|pdfTeX warning|Package .* Warning|Missing character:|^!',x)]
    check(not errors,errors)
    source=Sources(folder)
    sections,labels,files,refs=source.sections,source.found,source.files,source.refs
    headings=heading_list(folder,source)
    reader=PdfReader(pdf)
    n=len(reader.pages)
    def page(obj):
        j=reader.get_destination_page_number(obj)
        check(j is not None and 0<=j<n,('invalid navigation',obj))
        return j+1
    destinations=reader.named_destinations
    positions={k:page(v) for k,v in destinations.items()}
    for k,d in labels.items():
        check(positions.get(d['destination'])==d['page'],('label to page',k,d,positions.get(d['destination'])))
    links=Counter()
    targets=Counter()
    boxes=[[] for _ in range(n)]
    uris=set()
    for i,p in enumerate(reader.pages,1):
        check((float(p.mediabox.width),float(p.mediabox.height))==(612.,792.),('page size',i))
        for item in p.get('/Annots',[]):
            item=item.get_object()
            if item.get('/Subtype')!='/Link':
                continue
            action=item.get('/A',{})
            if hasattr(action,'get_object'):
                action=action.get_object()
            if action.get('/S')=='/URI':
                uri=str(action['/URI'])
                parts=urlparse(uri)
                check(parts.scheme in ('http','https') and parts.netloc,('malformed link',i,uri))
                links['outside']+=1
                uris.add(uri)
            else:
                target=item.get('/Dest',action.get('/D'))
                check(target in positions,('unresolved PDF link',i,target))
                links['internal']+=1
                targets[str(target)]+=1
                boxes[i-1].append((str(target),tuple(map(float,item['/Rect']))))
    start=labels[sections['1']['key']]['page']
    check(labels['toc:main']['page']==2 and labels['notation:first']['page']==3 and labels['notation:second']['page']==4 and labels['th:rh']['page']==start==headings['I'][1]==5,
          'the title and abstract, contents and two pages of notation should precede Part I and the theorem')
    check(labels['th:rh']['number']=='1' and labels['th:rh']['section']=='1',
          'Theorem 1 should open the proof')
    for key,section in [('sec:poles','17'),('end:proof','17'),('sec:scope','A'),
                        ('sec:certificate','B'),('sec:price-enumeration','B'),
                        ('sec:certificate-scale','B'),('sec:certificate-search','B'),
                        ('sec:copy-criterion','C'),('th:free-copy','C'),('th:copy-cuts','C'),
                        ('cor:copy-queries','C'),('sec:recovery','D'),('prop:four-coefficients','D'),
                        ('sec:verification','E')]:
        check(labels[key]['section']==section,('heading or endpoint in the wrong section',key,section))
    outline=check_outline(reader,source,headings,positions,page)
    check(labels['sec:poles']['page']<=labels['end:proof']['page']<labels['sec:scope']['page']
          <labels['sec:certificate']['page']<labels['sec:copy-criterion']['page']
          <labels['sec:recovery']['page']
          <labels['sec:verification']['page']<labels['author:note']['page']
          <=labels['refs:page']['page'],'order of proof, appendices and references')
    figures={int(d['number']):d['page'] for k,d in labels.items() if k.startswith('fig:')}
    check(sorted(figures)==list(range(1,len(figures)+1)),'figure numbering')
    fonts=check_output(['pdffonts',str(pdf)],text=True).splitlines()[2:]
    check(fonts and all(f.split()[-5]=='yes' for f in fonts),'unembedded font')
    pages=check_output(['pdftotext','-layout',str(pdf),'-']).decode().split('\f')
    if not pages[-1].strip():
        pages.pop()
    check(len(pages)==n,'page boundary count')
    for i,data in enumerate(pages,1):
        check(len(data.strip())>65,('empty page',i))
        check('??' not in data and '\ufffd' not in data,('extracted text',i))
    words=checked_words(pdf,source,headings,destinations)
    first=next(words)
    second=next(words)
    toc=check_contents(second,pages[1],source,headings,boxes[1])
    check_reference_numbers(source,boxes,chain([first,second],words))
    check_reference_links(source,targets,toc)
    check_printed_headings(source,headings,pages)
    check_running(source,headings,pages)
    print('Verified printed contents and all numbered bookmark levels',len(headings))
    print('Confirmed title coordinates',len(headings)+len(BACK),
          'and numbers at internal links',sum(source.numbers.values()))
    print('Running heads',n-5-len(PARTS),'part openings',len(PARTS),'reference sheet',1,'contents links',sum(toc.values())+6)
    print('Pages',n,'front matter',start-1,'end of proof',labels['end:proof']['page'],
          'first appendix page',labels['sec:scope']['page'])
    counts=Counter(k.partition(':')[0] for k in labels)
    print('TeX files',len(files),'parts',len(source.parts),'sections',len(sections),
          'labels',len(labels),'source reference calls',len(refs),'number lookups',len(source.readouts))
    print('Statement and example counts',{v:counts[k] for k,v in STATEMENTS.items()})
    print('Named destinations',len(positions),'bookmarks',len(outline),
          'figure bookmarks',len(figures),'embedded fonts',len(fonts))
    print('Internal links',links['internal'],'external annotations',links['outside'],
          'distinct URLs',len(uris),'(syntax checked offline)')
    print('PDF SHA256',sha256(pdf.read_bytes()).hexdigest())
    if write:
        with (build/'landmarks.tsv').open('w',encoding='utf-8',newline='') as out:
            t=csv.writer(out,delimiter='\t',lineterminator='\n')
            t.writerow(['label','section','source','line','number','page','destination'])
            for k,a in labels.items():
                t.writerow([k,*a.values()])


if __name__=='__main__':
    audit()
