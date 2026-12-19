> AI-assisted historical research draft. Not independently audited or Lean-verified. Some operational lines omitted. Conditional claims require checking their dependencies.

# Prior-art audit follow-up — 2026-11-29

Decision: PIVOT within A001157, prioritizing structural valuation/order obstructions over theorem count and larger finite searches. No full proof, counterexample, or established scientific novelty.

## Evidence and limits



Known/strong overlap: multiplicativity, geometric sums, monotonicity, classical solitary/reduced-denominator arguments, and the classical abundancy–Goormaghtigh connection. Candidate novelty (unconfirmed): global exponent lifting with initially different supports, leading-divisor dominance, gcd bound, particular infinite solitary families, and exact two-prime transfer conditions. Full statement-by-statement 72-declaration prior-art audit remains pending.

## Static implementation review


## Next mathematical target (PROPOSED, not Lean-verified)

For distinct primes ell and q with ell odd, let d=ord_ell(q^k), L=e+1. Apply multiplicative order and LTE to sigma_k(q^e)=(q^(kL)-1)/(q^k-1). If d=1, the ell-adic valuation is v_ell(L). If d>1 and d does not divide L, it is zero. If d>1 and d divides L, it is v_ell(q^(kd)-1)+v_ell(L/d). For ell=2, q odd and k even, v_2(sigma_k(q^e))=v_2(e+1). These are standard number-theoretic tools; novelty would require a new consequence, not the formulas themselves.

Use the exact source statements in proofs/A001157TwoPrimeTransfer.lean (blob 08c8287a3233dedab1f4a3c97dcac76df4a508b3): two_prime_transfer_both_dvd requires p^(kr)|sigma_k(q^b) and q^(ks)|sigma_k(p^a). For k=2, p=2, q odd, r,s positive, the first condition forces 2^(2r)|b+1. Seek a genuinely stronger obstruction from both directions, then investigate multiple-prime cycles. Do not assume a finite dominant row stays dominant in the infinite system. Do not promote this proposal to VERIFIED or increase the 72 count.

## Turkish briefing

