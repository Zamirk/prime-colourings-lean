# Two fixed colours for prime sums

[![Lean verification](https://github.com/Zamirk/prime-colourings-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Zamirk/prime-colourings-lean/actions/workflows/verify.yml)

**Colour each prime red or blue, once. Can you make every sufficiently large integer using only red primes, and again using only blue primes?** Each sum must use distinct primes.

**Yes. The earliest possible start is 37.** [Lean proves both directions](Cutoff.lean). One colouring works for all integers from 37 onward. Every colouring misses at least one target from 36 to 50 in at least one colour.

[Research note · PDF](Two-fixed-colours-for-prime-sums.pdf) · [Proof guide](Proof.md) · [Lean audit](verification/lean.txt) · [Earlier work](ATTRIBUTION.md)

| Target | Red | Blue |
|---:|:---|:---|
| 37 | 37 | 5 + 13 + 19 |
| 38 | 7 + 31 | 3 + 5 + 13 + 17 |
| 39 | 2 + 37 | 3 + 17 + 19 |
| 40 | 2 + 7 + 31 | 17 + 23 |

A prime may appear again for a different target. It keeps its colour. [See all 386 pairs of examples through 422.](figures/witnesses.csv)

## How to colour the primes

Use the two rows in the diagram through 89. Then alternate colours, starting with red at 97. Counting 2 as the first prime, every prime after 89 with odd index is red. Every one with even index is blue.

![The red seed primes cover 37 to 422. Blue covers 37 to 467.](figures/seeds.svg)

The [inductive proof](Construction.lean) keeps a consecutive interval of attainable totals in each colour. Each new prime lets us translate the old interval. A bound on prime counts guarantees that the two intervals join without a gap.

## Why starting at 36 is impossible

Only 15 primes can occur in a sum of at most 50. [Lean checks](Obstruction.lean) all 32,768 red and blue assignments. Four reach 49. None reaches 50.

![The count of remaining colourings drops from 17,536 after testing 36 to zero at 50.](figures/obstruction.svg)

[Counts by target](figures/obstruction.csv) · [Subset sums in Lean](Bits.lean)

## Relation to A382871

[OEIS A382871](https://oeis.org/A382871) allows the two disjoint prime sets to change with the target. An [earlier proof](https://github.com/lefttosolve2/open-math-agents/pull/54748) covers all targets from 28 for that question. [PR #270536](https://github.com/lefttosolve2/open-math-agents/pull/270536) proposes a shorter proof of that same statement. This repository asks what happens when the two pools must be fixed in advance.

## Reproduce the results

Use Elan, Git, Bash and Python 3.10 or later. Run these commands from the repository root.

~~~sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get $(sed -n 's/^import \(Mathlib.*\)/\1/p' *.lean | sort -u)
lake env bash verify.sh
python3 graphs.py
git diff --exit-code -- figures/
~~~

The [workflow](.github/workflows/verify.yml) checks eleven named results, replays all four modules in Lean’s kernel and checks the regenerated figures and file hashes. Python enumerates the seed subsets and the possible colourings independently. The Lean proof does not depend on those computations.

Samir Kahvedzic ([@Zamirk](https://github.com/Zamirk)) with OpenAI Codex. [Attribution and limits](ATTRIBUTION.md) · [Citation](CITATION.cff) · [Apache 2.0](LICENSE).
