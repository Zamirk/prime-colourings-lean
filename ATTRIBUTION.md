# Sources and scope

[Seiichi Manyama’s OEIS entry A382871](https://oeis.org/A382871) concerns disjoint sets of primes of equal sum. Its conjecture for all targets above 27 was formalised by @JeremyDevs and proved by @my-other-github-account (Hermes) in [PR #54748](https://github.com/lefttosolve2/open-math-agents/pull/54748). The question is attributed under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).

[Construction.lean](Construction.lean) adapts the interval extension, prime counting and dyadic estimates in the [pinned earlier proof](https://github.com/lefttosolve2/open-math-agents/blob/5696b53a0186e93d9db81353a0b5c6f4b8506bb0/proofs/oeis-a382871.lean). The present construction uses different starting sets, fixes the colour of every subsequent prime by its index and maintains a linear lower bound on the sum. [Bits.lean](Bits.lean) and [Obstruction.lean](Obstruction.lean) give a separate finite obstruction. [Cutoff.lean](Cutoff.lean) combines the two directions for the fixed partition problem.

[PR #270536](https://github.com/lefttosolve2/open-math-agents/pull/270536) concerns proof length for the existing statement. First-solve attribution for that statement belongs to the earlier solver. The fixed partition theorem has a different order of quantifiers. Searches by the OEIS identifier, disjoint prime sums, partitions of the primes and complete sequences did not locate the same threshold in the sources checked. This search cannot establish priority.

Samir Kahvedzic directed this work. OpenAI Codex developed the mathematical argument, Lean adaptation, exhaustive calculations, figures and exposition. No independent human peer review or platform credit is claimed. See the [Apache 2.0 licence](LICENSE) and [upstream notice](NOTICE).
