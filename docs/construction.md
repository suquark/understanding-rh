# Computing the rational witnesses

[Corollary 4](../paper/ordinary-rh.pdf#page=9) asks for a scale above a given cutoff and a rational dilation in most of a finite collection of intervals. The program below produces the witnesses. The tensor argument proves that it returns enough of them. The algorithm can test an individual candidate without calculating tensor prices.

## Choose the scale

Let $\epsilon$ be rational with $0\lt\epsilon\lt 1/2$ and let $N$ be a positive integer. Put

```math
J=\max(100000,\lceil26/\epsilon\rceil),\qquad
t=\max(N,1+\lceil 2^{152}/\epsilon\rceil),\qquad
b=2^t,\quad m=b^J,\quad X=2^{(2J+100)t}.
```

The [integer parameters](../RH/Primes/Witnesses/BinaryMomentBinsMass.lean#L10-L11) determine [the power and the list of answers](../RH/Primes/Witnesses/BinaryMomentExplicit.lean#L46-L54). In particular $X\gt N$. With $\nu=1/(2J+100)$, the upper end $X^\nu$ is exactly $b$.

## Test a candidate

For the ordinary estimate use the interval $(1,2]$ and select the primes with $X\lt sp\le 2X$. For the shifted version set $C=Xb^4$ and $z_i=1+i/C$ for $0\le i\le C$. Choose an integer $-t\le e_i\lt t$ for each $0\le i\lt C$. Select $p$ if $sp/X$ is in at least one of the cells $2^{e_i}(z_i,z_{i+1}]$. Taking every $e_i=0$ gives the ordinary selection. Only primes through $Xb^2$ need be enumerated for $1/b\le s\le b$.

Let $P$ be the selected set. Compute

```math
D=\prod_{p\in P}p^2,\qquad M=\prod_{p\in P}p^{D/p-D/p^2}.
```

Both products equal one for an empty set. [The test](../RH/Primes/Tests/BinaryEndBase.lean#L42-L46) is $M^m\le(2^m m^{32})^D$. Taking logarithms and dividing by $mD$ shows why this test gives the right weight. The contribution of $p$ is $(1/p-1/p^2)\log p$. At a passing point their sum is at most $\log 2+32(\log m)/m$, which the corollary bounds strictly below the requested threshold.

## Enumerate the intervals and report the result

Start with $j=0$ and $\tau=1+\epsilon$. Test the closed intervals $[\tau^j,\tau^{j+1}]$ in order and stop before the first with right endpoint greater than $b$. Multiplying successively by the rational number $\tau\gt1$ terminates.

For a selected cell $(l,d]$ and a prime $p$, membership holds exactly for $s$ in $(lX/p,dX/p]$. Mark both ends of each such interval. Inside each closed interval being tested, [list the marks](../RH/Primes/Tests/BinaryEndScan.lean) and add both endpoints of the closed interval. Remove duplicates, order the resulting rational numbers increasingly and [return the first that passes](../RH/Primes/Witnesses/BinaryMomentWitness.lean). If none passes, return `none` for this interval.

Moving any point to the next listed point at or above it preserves membership in every half-open interval. Thus `none` excludes a real solution of the **integer test** there. A point could still satisfy the weaker prime-sum bound. [The two witness theorems](../RH/RampWitness.lean) show that fewer than an $\epsilon$-fraction of the answers are missing and that every returned point satisfies the prime-sum estimate.

The [digit cost certificate](../paper/map/B.md) uses the lower bound in the proof of Theorem 2. Computing these rational witnesses does not require that certificate.

The value of $t$ alone makes a complete enumeration impractical. [Appendix A](../paper/ordinary-rh.pdf#page=163) separates termination of this algorithm from the auxiliary searches in the proof.
