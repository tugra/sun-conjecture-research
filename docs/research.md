# Research summary

## Structural reduction

For integers d ≥ 1 and t ≥ 2, let k = dt and R = rad(nm), the product of distinct primes dividing nm. Set N = R^(t−1)n^t and M = R^(t−1)m^t. For each p dividing R and a ≥ 0,

    Σ_{j=0}^{ta+t−1} p^(−dj)
      = (Σ_{j=0}^{t−1} p^(−dj))(Σ_{j=0}^{a} p^(−dtj)).

Multiplication over primes gives F_d(N) = F_d(R^(t−1)) F_k(n), and similarly for M. Thus a distinct collision at k lifts to one at d. Taking a prime divisor d of k reduces the conjecture to prime exponents. In particular, injectivity at k=2 implies injectivity at every positive even exponent. This elementary argument is not claimed to be novel.

## Formal work

The main Lean module contains range bounds, multiplicativity, divisibility monotonicity, special-case injectivity, parity, cancellation conditions and transfer identities. The three smaller modules establish conditional arithmetic implications and valuation budgets for normalized mixed equalities. They do not establish general mixed-case exclusion. The 87 audit commands include auxiliary results.

## Computational and analytic investigations

The research explored exact rational comparisons, repunit equations, valuation constraints, and cyclotomic component counts. The original research recorded a two-prime certificate involving 2,080 prime pairs up to 313 and 275,948 groups. This public selection does not reproduce that certificate; its all-exponent interpretation depends on analytic coverage arguments. The included programs are exploratory, not a general proof.

Real-exponent collisions were investigated, including squarefree pairs. A proposed density argument and rational-exponent reduction were not independently reviewed and are not asserted here as established results.

## Obstacles and endpoint

Cross-base cancellation defeats a naive largest-prime denominator argument. Repunit identities do not automatically rule out arbitrary transfers. Finite congruence checks cannot be treated as exact equality tests. Effective height bounds for restricted families do not imply nonexistence without excluding the remaining finite cases.

The final analytic direction used cyclotomic components, valuation matrices, logarithmic linear forms and Taylor expansions to investigate rank obstructions for fixed changed-prime sets and restricted external-prime budgets. The last proposed extension concerned two donors with polylogarithmic endpoint gaps, bounded cores, prime inactive cofactors and disjoint component supports. These arguments depended on earlier reductions and were neither Lean-verified nor independently audited. Mixed-order configurations, broader supports and the general conjecture remained unresolved.

This curated export omits unfinished analytic chains and private research history rather than presenting them as established mathematics.
