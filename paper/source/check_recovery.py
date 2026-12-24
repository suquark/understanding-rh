"""Recompute every row of both four-coefficient tables and the certified disk."""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from fractions import Fraction as F
from math import comb, isqrt
import re
from subprocess import check_output
import sys
from paper_test import here, pieces
import recover as r

chapter = pieces["recovery"]
# Trial division gives a count independent of the sieve in prime_sample.
top = 2**16
powers = set()
for p in range(2, top+1):
    if any(p%d == 0 for d in range(2, isqrt(p)+1)):
        continue
    v = p
    while v <= top:
        assert v not in powers
        powers.add(v)
        v *= p
assert len(powers) == 6635
assert r"\alpha=24" in chapter and r"65\,536" in chapter and r"6\,635" in chapter
assert 136 < 24*16*F(2, 3)  # log(2) > 2/3 by the first atanh term

# Running the coarser calculation separately keeps its fixed-point scale local.
output = check_output([sys.executable, "-B", str(here/"prime_sample.py")], text=True)
assert f"prime powers through {top} : {len(powers)}" in output
coarse = re.findall(r"^(\d+) \[([\d.]+), ([\d.]+)\] \[([\d.]+), ([\d.]+)\]$", output, re.M)
written = re.findall(r"^\s*(\d+)\s*&\s*\\\(\[([\d.]+),([\d.]+)\]\\\)\s*&\s*"
                     r"\\\(\[([\d.]+),([\d.]+)\]\\\)", chapter, re.M)
assert [int(row[0]) for row in coarse] == [36,72,100,120,128,132]
assert coarse == written, (coarse, written)
for _, lo1, hi1, lo2, hi2 in coarse:
    assert F(lo1) < F(hi1) and F(lo2) < F(hi2)
print(f"Matched all {len(coarse)} prime-power rows and {len(powers)} terms.")

# The weight of j^-s obtained by expanding finite differences equals the
# binomial tail used by the faster computation, including j=N.
for n in range(1,28):
    for j in range(1,n+1):
        unsigned = sum(F(comb(k,j-1),2**(k+1)) for k in range(j-1,n))
        assert unsigned == F(sum(comb(n,i) for i in range(j,n+1)),2**n)
assert r"\alpha=1" in chapter and "900" in chapter
assert r.BITS == 1024 and r.Q == 1<<1024
logs = r.logarithms(900)
eta = r.eta_series(900,204,logs)
coeff = list(r.counts(eta,logs[2]))
fine = re.findall(r"^\s*(\d+)\s*&\s*(\d+\.\d+)\s*&\s*(\d+\.\d+)\\\\", chapter, re.M)
assert [int(row[0]) for row in fine] == [12,24,48,96,200], fine
for order, re_text, im_text in fine:
    pair = r.estimate(coeff,int(order))
    actual = [r.decimal(r.rounded(x,16),16) for x in pair]
    assert actual == [re_text, im_text], (order, actual, re_text, im_text)
print(f"Matched all {len(fine)} Euler rows at 16 places.")

real, imag = [r.rounded(x,28) for x in pair]
centre = re.findall(r"s_0\s*=\s*(\d+\.\d+)\s*\+\s*(\d+\.\d+)",chapter)
assert len(centre) == 1
assert [F(v) for v in centre[0]] == [F(a,10**28) for a in (real,imag)]
assert F(1,2) == F(real,10**28)
assert F(10,3)**2 < 12
assert F(571,40)+F(1,8) == 48*F(3,10)
assert 2**262 * F(3,10)**205 / (1-F(3,10)) < F(1,2**93)
radius = F(1,2**80)
assert F(1,2**85) + 2**21*(8*radius)**2/(1-8*radius) < radius/2
print(r.verify_disk(real,imag,10**28,eta))
