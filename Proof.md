# A fixed partition and its exact threshold

For a finite set $S$, write $\Sigma(S)$ for all subset sums, including zero. The [formal definition](Bits.lean) puts the choice of colouring **before** the universal quantifier over targets. [The main theorem](Cutoff.lean) states that such a colouring exists from $N$ onward if and only if $37\le N$.

## 1. Every proposed start below 37 fails

To cover all of $[36,50]$ it suffices to consider the primes through 47. Larger primes exceed 50. Assign each of the fifteen primes to one pool.

The mask $B(S)$ has bit $j$ set precisely when $j\in\Sigma(S)$. Start at $B(\varnothing)=1$. On inserting a new prime $p$, take the bitwise union of $B(S)$ and $2^p B(S)$. This expresses the choice to omit $p$ or use it once. [Bits.lean](Bits.lean) proves the equivalence for any list without repetitions. [Obstruction.lean](Obstruction.lean) branches on every prime, relates the branches to every possible colouring and checks the negative result by kernel reduction.

Only four assignments cover 36 through 49 in both colours. Ignoring the swap of the two colours, they are obtained from the two pools

$$
\{2,5,13,17,19,23,41\},\qquad \{3,7,11,29,31,37,43\}
$$

by putting 47 in either pool. The first pool cannot represent 50 in either case. The [table](figures/obstruction.csv) records the first failure counts. A program using ordinary sets of totals reproduces the obstruction separately.

## 2. A partition starting at 37

For the first 24 primes use the lists in [Construction.lean](Construction.lean). Give each later prime of odd index to red and each of even index to blue. The indices start with 1 at the prime 2.

For either colour let $S$ contain its primes up to an integer $x\ge89$. Put $m=|S|$ and $T=\sum_{p\in S}p$. We maintain

$$
[37,T-37]\subseteq\Sigma(S), \quad T\ge459,\quad 62m\le T+285.
$$

At $x=89$ both pools have size 12. The sums are 459 and 504. Two exact mask checks give the required intervals. The numerical inequalities persist because all later primes exceed 62.

If $x+1=p$ is a prime of our colour, adding it once gives the translated interval $[37+p,T-37+p]$. This joins the old interval provided $p+37\le T-37+1$. The next estimate gives more than enough room. All other steps in $x$ leave the pool unchanged.

## 3. Why the intervals always join

Let $d=\lfloor\log_2 x\rfloor+1$. The colouring gives $\pi(x)\le 2m+1$. By [Mathlib’s prime-counting bound](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Chebyshev.lean), we have $x\log 2\le\pi(x)\log x+\log(x+1)$. Since $x+1\le 2^d$,

$$x\le d(\pi(x)+1)\le d(2m+2).$$

- For $d\le12$, this gives $x+142\le24m+166$. If $m\le12$ the right side is at most 454. For $m\ge13$ it is at most $62m-285$. In either case $T\ge x+142$.
- For $d\ge13$, induction gives $20d^2\le 2^{d-1}\le x$. At most $4d$ terms can lie below $4d$, so $4dm\le T+16d^2$. Therefore $2x\le T+16d^2+4d$ and $T-x\ge4d(d-1)\ge142$.

For any desired $n\ge37$, take $x=n+89$. Both intervals now contain $n$. This proves sufficiency and completes the proof.

[Formal result](Cutoff.lean) · [PDF](Two-fixed-colours-for-prime-sums.pdf) · [Sources](ATTRIBUTION.md)
