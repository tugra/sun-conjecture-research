# Sun conjecture research

An AI-assisted investigation of Zhi-Wei Sun's normalized divisor-sum conjecture ([OEIS A001157](https://oeis.org/A001157)), November–December 2026.

**The conjecture remains unresolved by this work.** This is a research archive, not a peer-reviewed paper or a claim of priority.

For positive integers n and integer k ≥ 2, define F_k(n) = σ_k(n)/n^k = Σ_{d|n} d^(-k). Sun conjectured that distinct positive integers have distinct fractional parts of F_k(n) for each fixed k. Since 1 ≤ F_k(n) < 2, this is equivalent to injectivity.

## Contents

- [Research summary](docs/research.md): structural reductions, limitations and unresolved directions.
- [Formal proofs](proofs/): four source-matched Lean modules containing 87 named axiom audit commands, including auxiliary lemmas.
- [Experiments](experiments/): selected exploratory exact-arithmetic programs.
- [Reproduction](docs/reproduction.md): pinned dependencies, commands and verification limitations.
- [References](docs/references.md).

## AI assistance

Research directed by Tuğra Tengilimoğlu, independent researcher. OpenAI ChatGPT generated substantial portions of the mathematical arguments, Lean formalizations, experiment code and documentation. The human investigator directed the research, maintained the archive and ran local verification procedures. No independent human derivation, peer review or mathematical priority is claimed.

The investigation ended on 19 December 2026 without a general proof or counterexample. The formal modules were previously checked in local runs; no fresh Lean build was performed for this public export. Analytic arguments outside those modules and experimental coverage claims require further review.

Original repository material is released under the MIT license; external dependencies retain their own licenses.

## Supplementary research drafts

[Research drafts](research/drafts/) preserve selected analytic arguments, including real exponents, CRT obstructions, two-prime certificates and cyclotomic rank methods. They are AI-generated working notes, not independently verified results. Some operational lines were removed. Additional experiment scripts accompany them. This is a curated archive, not a complete export of the original working repository.
