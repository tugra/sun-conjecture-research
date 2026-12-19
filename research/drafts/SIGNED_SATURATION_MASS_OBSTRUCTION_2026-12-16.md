> Archived AI-generated research draft. Not independently reviewed or Lean-verified. Claims are provisional and may depend on unverified earlier reductions. Operational/provenance lines were omitted; this is not a certified proof.

# Signed saturated-complement mass obstruction


## 1. New general lemma and application

Use the inherited fixed three-changed-prime support S, even K, N<=10 globally high-high external primes. Enlarge the previous effective height cap as necessary. Retain the earlier structural bounds, all twelve half vertices having at least two globally high-high prime incidences, each donor's four reduced vertices pairwise coprime, and signed valuation conservation. Denote the sign of upper endpoint at donor q by eps_q, lower by -eps_q.

Suppose an endpoint at donor a is saturated, of type (v,T)=(2,2) or (1,3). Its complementary endpoint at the same donor has the opposite sign. No endpoint at a distinct donor b with the SAME sign as this complementary endpoint can have type (v,T)=(3,1),(4,1), or (1,2). This is a new signed capacity/mass obstruction. It uses no numerical support-prime cutoff or lift cutoff.

For the support S=(2,p,t) with all contributing high orders odd-core, the preceding classification leaves (v_L2,v_U2,D2,#active odd donors)=(1,1,4,2),(1,2,2,1),(1,3,2,1),(2,1,2,1), signs (+,-,-) up to reversal. The last case has saturated lower endpoint at 2 and one odd donor with type (3,1) at its lower endpoint, which has the same sign as the upper endpoint at 2. The new lemma excludes this entire fourth shape above the effective cap. The other three shapes are not claimed excluded.

## 2. Saturated prime partition and mass

Write E=max U_q, W=max q^U_q, Z=log_2 W, l=bit_length E. Recall E<=Z<=b0 E with b0=bit_length max S, and every endpoint q^e has log_2(q^e)>Z-P, P=O_S(l^2), with g_q=gcd(L_q,U_q)<=D_q=O_S(l). All asymptotic constants below are computable from S, using the inherited bounds.

By SIX_COMPONENT_SATURATION, N=10, the saturated endpoint at a has e_a=f_a*s_a with f_a=2^v*u bounded on fixed S and s_a a sufficiently large prime, s_a>=E/(2*b0*F_Q). Its six cyclotomic values
  A_i=Phi_(d_i*s_a)(a)=Phi_(d_i)(a^s_a)/Phi_(d_i)(a), d_i|f_a,
are distinct globally high-high primes, each with full valuation one there. Denote their set by A. The complementary endpoint contains exactly four distinct globally high-high primes (two on each half), forming a disjoint set B. These ten labels exhaust all globally high-high primes throughout the graph. Define Bmass=product_(ell in B) ell^v_ell(a^e_complement-1 after reduction). 

For any endpoint, all factors that are not globally high-high are supported on a fixed finite set of primes, apart from the common gcd cancellation. Indeed every external prime that survives cancellation must occupy at least two donors by exact conservation. If it is not globally high-high, at least one occupied donor has multiplicative order <=2, so it divides product_(q in S)(q^2-1). Include S and 2 in the finite stripped set. At each fixed prime the binomial valuation is O_S(l) by LTE (if the prime divides the base the valuation is zero). The canceled common binomial is <=a^g_a and log_2(a^g_a)=O_S(l). Hence
  log_2 Bmass >= Z-O_S(l^2).
Explicitly one may use P+1+b0*g_a plus the sum over the finite set of the bounds (fixed LTE constant + l) times log_2 prime as the loss. This is an effective lower bound even if some stripped primes are also counted elsewhere; subtracting extra factors only weakens it.

## 3. Near-pure product exclusion (analytic)

At a distinct donor b, suppose the other endpoint is of type (3,1),(4,1), or (1,2). Its core f_b has at least four divisors and is bounded on fixed S. The inactive cofactor m in e_b=f_b*m must be prime at large height. To see this, if h is its least prime factor and m composite, the two disjoint lists d*m,d*m/h (d|f_b/2) give 2*v*T qualifying minus orders, and analogously the plus lists for d|f_b not dividing f_b/2 give 2*T. Disjointness uses gcd(f_b,m)=1. All orders are >=sqrt(m)>=(f_b*m)^(1/3) since m>=f_b^2. For v=3,4 and T=1 this forces at least six minus incidences, whereas the other three vertices at that donor require at least two each and N<=10 gives at most four minus incidences. For v=1,T=2, both halves require at least four, exceeding the donor capacity after including the other endpoint. Thus m=s_b prime.

After enlarging height as in SIX_COMPONENT_SATURATION, every component
  F_d=Phi_(d*s_b)(b)=Phi_d(b^s_b)/Phi_d(b), d|f_b,
has only primitive prime factors, all globally high-high, surviving gcd cancellation and stripping; distinct d have disjoint prime supports at b. Each component is >1 and has logarithm >=c_S E for some effective positive c_S, because s_b>=E/(2*b0*F_Q). No assumption that F_d is a prime power is needed.

Claim: for ANY fixed effective C_S>0, above a further effective bound, no such component can be expressed as
  F_d=H * product_(i=1..6) A_i^n_i,
where n_i are nonnegative integers and 1<=H<=2^(C_S*l^2). Each n_i is bounded by a constant depending only on S: log A_i>=c'_S E by the same cyclotomic lower bound and log F_d<=Z<=b0 E. Thus powers of the fixed denominators Phi_(d_i)(a) are uniformly bounded. The claim follows by comparing leading monomials of these fixed cyclotomic polynomials. Put
  R = (H*Phi_d(b)/product_i Phi_(d_i)(a)^n_i) * a^(s_a*sum_i n_i*phi(d_i)) / b^(s_b*phi(d)).
The exact product identity and monic polynomial relative errors O_S(a^(-s_a)) and O_S(b^(-s_b)) imply |R-1|<=C'_S*exp(-c''_S E), uniformly because the n_i are bounded. If R=1, unique prime factorization at b gives b^(s_b*phi(d)) dividing H*Phi_d(b), impossible above an effective cutoff since log H=O_S(l^2). If R!=1, the same inherited three-positive-rational Matveev lower bound as in SIX_COMPONENT_SATURATION applies to a,b and the positive rational coefficient in parentheses, with height O_S(l^2), exponent sizes O_S(E), yielding |R-1|>exp(-C''_S*l^3). The two inequalities contradict each other at sufficiently large E. All constants computable; choose dyadic height cutoffs using exponential vs polynomial-log growth. The case of coefficient 1 can simply use the two-rational version (or drop that term); no multiplicative independence assumption required for a nonzero form. The result only asserts exclusion for small H, not arbitrary H, and does not use a general effective multi-term S-unit theorem. Inherited Matveev and cyclotomic estimates not independently rechecked in this turn.

## 4. Signed mass contradiction

First take H=1 in the claim: each F_d must contain at least one prime from B since A and B exhaust the entire global set. The at least four distinct components at donor b have disjoint prime supports, so all four B primes occur at the indicated endpoint at b (if there are five components this alone is impossible). Assume its sign equals that of the complementary endpoint at a. Then for every ell in B, signed valuation conservation requires a third occurrence at the only remaining donor c, necessarily on its opposite-sign endpoint, with exponent equal to the sum of its exponents at a and b. Thus the product of Bmass and the total B-primary part H_b at the indicated endpoint at b divides c^e_c-1. Since c^e_c<=W,
  H_b <= W/Bmass <= 2^(C_S*l^2)
for a computable C_S. For each F_d, its B-primary part H divides H_b; all its other prime factors belong to A. This gives precisely the forbidden expression of section3 and contradicts large height. The sign condition is essential; opposite signs at the two occurrences would not imply additive exponents at the third donor. This proves the lemma and the fourth-shape exclusion of section1. The proof is an effective fixed-support result, not noncollision below the cap. Neither the cap nor collision counts below it are materialized.

## 5. Symbolic integration and actual execution

Executed JS functions serialized into experiments/signed_saturation_filter.js, commit 95eb6c1cd4d9848f37bcd7e3f32296b4d7df71a1, fetched blob 754a542376cd810eadb730518701590edcf0df61, 3464 characters. Uses the prior unrestricted ordered-support affine profile model (mode1) and distinct-receiver filter, retaining saturation and blocking type flags for each oriented endpoint in the compression. Test blocked(p,s) compares signs exactly as in section1. Only those flags, costs, affine triples, and dyadic difference constraints are used; no actual prime realizability inferred.

All-odd support: donor lists 248,254,260, 249384 sign/profile tests, 5791 row-feasible tests before new lemma and 5399 after it, 392 removed. 47 masks before, 46 after; mask38 (0->1,0->2,1->2 on increasing support) has no survivor after the new filter. Support containing2: lists 186,72,76, 9858 sign/profile tests, 77 row-feasible tests before and 67 after, 10 removed, all nine previous masks still possible in the general model. All four compressed mask6 tests with saturated lower endpoint at base2 were removed. This last count is a control and is not added to the removed count; the all-odd-core fourth-shape exclusion follows separately from the prior exact classification plus the lemma. Total 259242 tests, 402 row-feasible tests removed. Baseline masks match the 2026-12-15 report; raw profile counts are NOT directly comparable to previous scripts because of the additional oriented flags and early concentration filter. No claim of actual collisions or actual prime-support enumeration. This is a symbolic consequence check, not a numerical or formal verification of Matveev or of the analytic proof.

## 6. Open and provenance

