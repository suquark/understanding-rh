"""Use section destinations to report starts and a disjoint page allocation."""
from pypdf import PdfReader
from audit import HERE,SECTIONS,check,landmarks,heading_list

book=PdfReader(HERE/'build/paper.pdf')
sections, labels, _, _=landmarks()
names=SECTIONS+['Note','References']
titles=[sections[s]['title'] for s in SECTIONS]+['Sources and author contributions','References']
keys=[sections[s]['key'] for s in SECTIONS]+['author:note','refs:page']
pages=[]
dest=book.named_destinations
for key in keys:
    item=labels[key]
    p=book.get_destination_page_number(dest[item['destination']])+1
    check(item['page']==p,('anchor',key,p))
    pages.append(p)
n=len(book.pages)
check(pages==sorted(pages) and pages[0]==2 and labels['toc:main']['page']==1,'order')
parts=[(k,sections[k]['title']) for k in SECTIONS]
print('# Sections of the paper\n')
print(f'The [paper](../ordinary-rh.pdf) has {n} physical pages. '
      'The first table assigns a page shared by two sections to the section that starts on that page. '
      'The second table gives the actual first page of each numbered section and subsection. '
      f'The proof of Theorem 1 ends on page {labels["end:proof"]["page"]}. '
      'Section 11 gives consequences and numerical examples.\n')
print('| Sections | Subject | Pages | Count |\n|---|---|---|---:|')
print('| | Abstract and contents | 1 | 1 |')
total=1
for i,(s,title) in enumerate(parts):
    a=pages[names.index(s)]
    j=names.index(parts[i+1][0]) if i+1<len(parts) else len(names)
    b=pages[j]-1 if j<len(names) else n
    check(1<=a<=b<=n,('range',s,a,b))
    group='B and notes' if s=='B' else s if s==names[j-1] else f'{s}–{names[j-1]}'
    pp=f'{a}–{b}' if b!=a else str(a)
    total+=b-a+1
    print(f'| {group} | {title} | {pp} | {b-a+1} |')
check(total==n,('page count',total,n))
print('\n| Section | Heading | First page |\n|---|---|---:|')
for s,(title,p,_) in heading_list().items():
    if s.count('.')>=2:
        continue
    title=title.replace('\\(','$').replace('\\)','$')
    print(f'| {s} | {title} | [{p}](../ordinary-rh.pdf#page={p}) |')
