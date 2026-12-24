"""Report the six parts, the disjoint section counts, and the actual first pages."""
from pathlib import Path
from pypdf import PdfReader
from audit import HERE, PARTS, SECTIONS, BACK, Sources, check, heading_list, title_text


def page_link(p):
    return f'[{p}](../ordinary-rh.pdf#page={p})'


def measure(folder=HERE):
    folder=Path(folder)
    book=PdfReader(folder/'build/paper.pdf')
    source=Sources(folder)
    headings=heading_list(folder,source)
    labels=source.found
    destinations=book.named_destinations
    n=len(book.pages)

    def number(dst,expected):
        check(dst in destinations,('missing destination',dst))
        p=book.get_destination_page_number(destinations[dst])+1
        check(p==expected and 1<=p<=n,('anchor',dst,expected,p))
        return p

    pages={s:number(dst,p) for s,(_,p,dst) in headings.items()}
    for key in BACK:
        item=labels[key]
        pages[key]=number(item['destination'],item['page'])
    starts=[pages[k] for k in SECTIONS+list(BACK)]
    check(starts==sorted(starts) and starts[0]==5 and labels['notation:first']['page']==3 and labels['notation:second']['page']==4 and labels['toc:main']['page']==2,'order')
    for part,(a,b) in PARTS.items():
        check(pages[part]==pages[str(a)]<=pages[str(b)],('part start',part,a,b))
    end=labels['end:proof']
    proof=number(end['destination'],end['page'])
    dependency=number(labels['fig:dependencies']['destination'],labels['fig:dependencies']['page'])
    check(pages['17']<=proof<dependency==pages['A']-1,('proof endpoint',proof,dependency))
    check(labels['sec:certificate']['number']=='B','location of the sector search')
    results=labels['sec:recovery']['number']
    check(labels['sec:copy-criterion']['number']=='C' and results=='D',
          'locations of the copying criteria and zero estimates')
    print('# Parts and sections of the paper\n')
    print(f'The [paper](../ordinary-rh.pdf) has {n} physical pages. '
          f'The proof of Theorem 1 ends on page {page_link(proof)}. '
          f'[Appendix B](../ordinary-rh.pdf#page={pages["B"]}) gives the separate sector search. '
          f'[Appendix C](../ordinary-rh.pdf#page={pages["C"]}) studies free copying and bipartite comparisons. '
          f'Appendix {results} uses Theorem 1 to estimate a conjugate pair of zeros.\n')
    print('| Part | Subject | Sections | First page |\n|---|---|---|---:|')
    for part,(a,b) in PARTS.items():
        title=title_text(headings[part][0])
        span=str(a) if a==b else f'{a}–{b}'
        print(f'| {part} | {title} | {span} | {page_link(pages[part])} |')
    print('\n## Page counts\n')
    print('A page shared by two sections is assigned to the section that begins on it. '
          'The last row groups the sources, author contributions and references.\n')
    print('| Section | Subject | Pages | Count |\n|---|---|---|---:|')
    print('| | Title and abstract | 1 | 1 |')
    print('| | Contents | 2 | 1 |')
    print('| | Notation | 3–4 | 2 |')
    total=4
    for i,s in enumerate(SECTIONS):
        a=pages[s]
        b=dependency-1 if s=='17' else starts[i+1]-1
        check(1<=a<=b<=n,('range',s,a,b))
        title=title_text(headings[s][0])
        group=s
        pp=str(a) if b==a else f'{a}–{b}'
        total+=b-a+1
        print(f'| {group} | {title} | {pp} | {b-a+1} |')
        if s=='17':
            print(f'| | Dependencies of the main theorems | {dependency} | 1 |')
            total+=1
    a=pages['author:note']
    pp=str(a) if a==n else f'{a}–{n}'
    total+=n-a+1
    print(f'| | Sources, author contributions and references | {pp} | {n-a+1} |')
    check(total==n,('page count',total,n))
    print('\n## First pages\n')
    print('The entries give the actual starting pages, including pages shared by adjacent sections.\n')
    print('| Section | Heading | First page |\n|---|---|---:|')
    for s,(title,p,_) in headings.items():
        if s in PARTS or s.count('.')>=2:
            continue
        title=title.replace('\\(','$').replace('\\)','$')
        print(f'| {s} | {title} | {page_link(p)} |')
    for key,title in BACK.items():
        print(f'| | {title} | {page_link(pages[key])} |')


if __name__=='__main__':
    measure()
