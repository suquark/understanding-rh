"""Draw the two prime sums in the section on the real pole.

Use only Python's standard library. The plotted ordinates are rounded to
five decimal places. The paper proves a bound for the tail of both sums.
Floating-point rounding here is for the figure, not a proof of a limit.
"""
from math import isqrt, log, sqrt
from pathlib import Path

N, A, LAST = 2**20, 24, 200


def primes(n):
    keep = bytearray(b'\x01') * (n + 1)
    keep[0:2] = b'\x00\x00'
    for p in range(2, isqrt(n)+1):
        if keep[p]:
            keep[p*p::p] = b'\x00' * ((n-p*p)//p+1)
    return (j for j, ok in enumerate(keep) if ok)


def curve(squares):
    # The first difference of W_k is a difference of two Poisson atoms.
    diff = [0.0]*(LAST+1)
    for p in primes(isqrt(N) if squares else N):
        n = p*p if squares else p
        weight = (1 if squares else p-1) * log(p)/(p*p)
        x, y = A*log(n), A*log(2*n)
        left, right = weight/n**A, weight/(2*n)**A
        diff[0] += left-right
        for k in range(1,LAST+1):
            left *= x/k
            right *= y/k
            diff[k] += left-right
    sums, mass = [], 0.
    for k, step in enumerate(diff):
        mass += step
        sums.append((mass if squares else log(2)-mass)*(1+1/(2*A))**(k+1))
    return sums


def plots():
    top, low = curve(False), curve(True)
    assert 0 <= min(top+low) and max(top+low)<1.0
    def path(values):
        return '\n'.join(' '.join('(%d,%.5f)' % (k,values[k])
                  for k in range(j,min(j+8,LAST+1))) for j in range(0,LAST+1,8))
    tex = [r'\begin{scope}[shift={(33,21)},x=1.78pt,y=116pt]',
       r'\foreach \k in {0,40,...,200}{\draw[ln](\k,0)--(\k,1);'
       r'\node[lab,anchor=north]at(\k,-.02){\(\k\)};}',
       r'\foreach \v in {0,.25,.5,.75,1}{\draw[ln](0,\v)--(200,\v);'
       r'\node[lab,anchor=east]at(-2,\v){\(\v\)};}',
       r'\draw[graphite,densely dashed](0,%.7f)--(200,%.7f);' % ((sqrt(2)-1,)*2),
       r'\draw[accent,line width=1.05pt]plot coordinates{',path(top),'};',
       r'\draw[outside,line width=1.05pt,dash pattern=on 4pt off 1.4pt]plot coordinates{',
       path(low),'};',r'\node[anchor=west] at (204,.036){\(k\)};',
       r'\node[anchor=west,fill=white,inner sep=1pt]at(2,.472){common limit \(\sqrt2-1\)};',
       r'\draw[ink,thin](28,.437)--(28,.4142136);',
       r'\fill[accent](200,%.5f)circle(1.6pt);' % top[200],
       r'\draw[ink,->,line width=1pt](200,%.5f)--(200,.4142136);' % top[200],
       r'\node[lab,fill=white,inner sep=1pt] at (160,.79){\((\sqrt{2}-1)-A_{200}\simeq-0.1210\)};',
       r'\draw[graphite,thin](193,.79)--(206,.79)--(206,.478)--(201,.478);',
       r'\node[lab,anchor=west,text=accent]at (0,1.14){\(A_k\) (prime deficit)};',
       r'\draw[accent,thick](56,1.14)--(70,1.14);',
       r'\node[lab,anchor=west,text=outside]at (101,1.14){\(S_k\) (prime squares)};',
       r'\draw[outside,thick,dash pattern=on 4pt off 1.4pt](162,1.14)--(176,1.14);',
       r'\end{scope}']
    return '\n'.join(tex)+'\n', top, low


if __name__ == '__main__':
    import sys
    src=Path(__file__).with_name('prime-profile.tex')
    picture, a, b = plots()
    if sys.argv[1:] == ['--write']:
        src.write_text(picture,encoding='utf-8')
    elif sys.argv[1:]:
        raise SystemExit('Use --write to regenerate the plot or no option to verify it.')
    else:
        if picture!=src.read_text(encoding='utf-8'):
            raise SystemExit('Plot data differ from the distributed figure.')
    for k in range(0,LAST+1,40):
        print(k, 'deficit %.7f   squared primes %.7f' % (a[k], b[k]))
