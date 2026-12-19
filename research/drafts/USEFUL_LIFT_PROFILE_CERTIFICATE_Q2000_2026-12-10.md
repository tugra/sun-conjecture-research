> AI-assisted historical research draft. Not independently audited or Lean-verified. Some operational lines omitted. Conditional claims require checking their dependencies.

# Useful-lift obstruction and ten-prime profile certificate through Q=2000


## 1. Donor budget and useful lifts

Retain notation and the fixed-support cap H_core(S) of ACTIVE_CORE_RESOURCE_PROFILES, including its inherited analytic inputs. Let S be the set of three changed prime bases, Q=max S, K even, N<=10 globally high-high primes (both orders>2 on some edge; all incidences counted), e=L_q or U_q, D_q=U_q-L_q, and eps_q in {-1,+1} the transfer signs. Above the prior effective cap, K=2, and for every donor q define its active odd set A_q and core e=2^v u m as in that report, with T=tau(u). The exact necessary resource inequality is
    sum_endpoints C(v,T)<=3N-24<=6,
where C(1,1)=0, C(v,1)=max(2,v-1) for v>=2, C(1,T)=2(T-1) for T>=2, and C(v,T)=(v+1)T-3 for v,T>=2. C is nondecreasing in both arguments on positive integer inputs. Zero cost is equivalent to v=1,u=1; a zero-cost endpoint has the same receiver valuation vector as every other zero-cost endpoint at the same donor.

Write delta_q[t]=v_t(q^U_q-1)-v_t(q^L_q-1) for distinct q,t in S, with diagonal zero. At least two distinct donors have a nonzero outgoing difference vector. Otherwise the sole active donor's receiver row (or every row when none) is zero, contradicting
    D_t=eps_t sum_(q!=t) eps_q delta_q[t]>0.
Each nonzero outgoing vector requires at least one nonzero-cost endpoint, hence donor pair cost at least two. If ANY donor pair had cost>=5, all other pairs combined would have cost<=1, thus zero outgoing vectors. The costly donor's own row would be zero. Therefore each donor's combined endpoint cost, and in particular every individual endpoint cost, is at most FOUR. This is a stronger necessary local restriction than the previous cost<=6 enumeration. It does not assume all donors are active.

For an odd receiver t distinct from q, put d=ord_t(q), lambda=v_t(q^(t-1)-1). The exact valuation is
    V(q,t,e)= lambda+v_t(u) if d|2^v u, otherwise 0.
All odd factors of d, and t itself, are in A_q. If d<=2 then all even endpoints hit, so lambda cancels in every difference. Replacing lambda by 1 does not alter any difference. If d>2, put
    d=2^a w, w odd,
    c_hit(d)=C(max(1,a),tau(w)).
Whenever an endpoint hits d, its v>=max(1,a), w|u, and tau(u)>=tau(w). Monotonicity gives C(v,tau(u))>=c_hit(d). Therefore if c_hit(d)>4 there is no hit at either endpoint of any donor in the budget-six regime, independently of lambda. Such a high lift cannot affect the valuation rows either.

Define a directed useful high pair (q,t) by
    t odd, q!=t, lambda(t,q)>=2, ord_t(q)>2, c_hit(ord_t(q))<=4.    (U)
This is a necessary support condition, not a sufficient condition for an actual nonordinary contribution. For clarity, the possible orders d>2 with c_hit(d)<=4 are exactly
    4,8,16,32; r,2r,4r; r^2,2r^2,
where r is an odd prime. Indeed for tau(w)=1 the powers of two with cost<=4 have a<=5. For tau(w)=2 the possibilities are a<=2, and for tau(w)=3 the possibilities are a<=1, including a=0. Larger tau(w) costs at least six. This classification is independent of prime magnitude.

If a fixed support S contains no pair (U), then every actual odd-receiver valuation difference equals the one obtained by formally replacing ALL odd-receiver lambdas by one (at t=2 use the unchanged even-prime formula). The neutral-relative deviations used in the previous ordinary-lift proof are unchanged as well: for d<=2 subtract the neutral baseline lambda, for d>2 an unusable order never hits. The previous TEN_ELEVEN_PRIME_ADAPTIVE_RESOURCE section4 ordinary-lift proof uses only these deviations, exact order divisibility, and the actual endpoint resource/congruence constraints; it does not require lambda=1 independently of the deviations. Thus it applies unchanged to exclude this large-height case. This extends that theorem to supports with arbitrary irrelevant high lifts, without a numerical Q restriction. In particular, any remaining large-height N<=10 candidate must contain a useful pair (U). No claim that such a pair is sufficient or that all possible supports are eliminated.

## 2. Optimized finite exact solver

Use the previous core_profiles.py implementation with pair generation at budget4 instead of6, retaining global budget6. The donor-budget argument above proves necessity. The receiver cap for each t is the sum of maximal absolute differences from the other two restricted pair lists. As before, merge each pair by its outgoing delta vector and exact allowed positive even D-set up to this cap, retaining a least-cost representative. This is an existence-preserving compression of the relaxed necessary conditions only.

For the largest receiver Q index the third donor profiles by allowed D_Q. For each sign choice (three nonconstant vectors up to reversal) and first two profiles compute D_Q and visit only its indexed third profiles, still checking all cost and row conditions. Index lists inherit nondecreasing cost order; breaking when the budget is exceeded cannot drop a smaller-cost profile. All arithmetic is exact integer arithmetic. The new solver is a necessary filter, not an enumeration of actual exponent lengths or collisions.

For a support bound Q<=B0, enumerate all primes up to B0, and compute (U) by exact modular exponentiation: lambda>=2 iff q^(t-1)=1 mod t^2. Compute order by factoring t-1 and testing modular powers, then compute c_hit from its factorization. Enumerate all triples containing any useful pair, deduplicating supports. The preceding theorem covers every other triple. No heuristic exclusion based on prime size or likelihood.

## 3. Actual execution and certificate

Final source experiments/useful_core_profiles.py commit fd112c79e3f6470c685d3b29a0b5e01cd047c1bb, Git blob 20cb635eeb18d663ef3101734fa2dcc811df8680, SHA256 5958f682e62a1647d35910868e675e1712c6530a7b04403286ff06221bdb8c8f. Actual locally executed 2893-byte source matches final fetched remote blob and exact text. Uses previous committed core_profiles.py (blob c0dbfaae86d1ce5bed96017f6b494e21402c6f74). Two disjoint completed invocations in local stdlib Python:
    --limit 1000
    range 0 1000 total supports 776216 useful directed pairs 136 explicit supports 21905
    finished 21905 {'last': 23}
    --limit 2000 --low 1000
    range 1000 2000 total supports 3814335 useful directed pairs 244 explicit supports 49697
    finished 49697 {'last': 1}
No SURVIVOR output in either completed run. Thus among all 4,590,551=binom(303,3) triples of primes<=2000, 71,602 containing useful pairs were explicitly tested and 24 compressed profiles reached the final row; all failed. The other 4,518,949 triples are covered by the analytic useful-lift theorem in section1, not individually enumerated over exponents. There are 244 useful directed pairs up to 2000, compared to 512 directed high pairs before the useful-order filter. These are pairs, not triples.

An attempted third invocation --limit 5000 --low 2000 printed 310723 explicit supports in that range, but timed out after progress at 65000 with 14 final-row evaluations and no survivor printed. It is incomplete and NOT part of the certificate. Do not report Q5000 as completed or add the partial progress count to the completed results.

THEOREM (computational with symbolic necessary reduction). For every fixed three-prime support with Q<=2000, all even-K collisions with N<=10 globally high-high primes have computable absolute exponent height. In fact for arbitrary fixed S with no pair (U), the same effective result is analytic, with no prime magnitude bound. The cap is the inherited H_core(S) together with the prior adaptive and ordinary-lift caps; no new transcendence theorem needed or independently re-audited in this turn. No exponent enumeration below this enormous cap. The new Q2000 certificate supersedes the Q500 certificate in range, not in proof of actual injectivity.

## 4. Actual controls

Final source experiments/useful_core_controls.py commit f22fabb5cf4c7018a29754d76a8f118357a04f1b, Git blob 05573884c0e90bc99df0f057baf5089ad8827770, SHA256 2df9532d3ff494afd710a30e2c1d26617592183ea45ebad6ed9fa3a0afd065e0. Local executed 1776 bytes match fetched exact remote. Actual stdout:
    {'solver comparisons': 455, 'irrelevant lift deviations': 35806, 'order-cost controls': 37265}
    ALL CHECKS PASSED
455 solver existence comparisons on all triples of primes<=47 compare the previous budget-six and new donor-budget-four filters. 37265 exact order/cost monotonicity checks use types of budget4; 35806 irrelevant-lift deviation controls are a subset of these order-cost groups, not independent counts. 37720 primary groups (455+37265). The additional 1093 high-lift fixture checks that the order-cost criterion agrees with the useful-pair filter, not a claim that its order is inexpensive. These are exact ingredient checks, not Lean verification of the earlier resource theorem or actual Sun collision searches.

## 5. Remaining targets

