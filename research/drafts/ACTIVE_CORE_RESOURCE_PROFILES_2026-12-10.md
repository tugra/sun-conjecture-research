> AI-assisted historical research draft. Not independently audited or Lean-verified. Some operational lines omitted. Conditional claims require checking their dependencies.

# Active-core divisor resource bound and ten-prime profile certificate through Q=500


## 1. Inherited notation and effective regime

S={p1,p2,p3}, Q=max S, b=bit_length Q, even K>=2, six scaled endpoint lengths e=L_i,U_i, D_i=U_i-L_i, g_i=gcd(L_i,U_i), E=max U_i, W=max p_i^U_i, Z=log2 W>=E, l=bit_length E. Globally high-high means both multiplicative orders>2 on at least one edge, counting every occupied half vertex. Above the effective caps in TEN_ELEVEN_PRIME_ADAPTIVE_RESOURCE section5 (including singleton cap C_single(S,11)) assume N<=11 and
    c_v>=2, N2+X=3N-24<=9, X=sum_v(c_v-2), c_v<=11,
    e>=E/(2b), log2(p_i^e)>Z-P, P=J l^2+c+2l+4,
    K,g_i,D_i<=c+2l, v2(e)<=11.
Every divisor d|e with d>=e^(1/3)/8 yields a surviving globally high-high primitive prime of order d at its base, in the minus half if d|e/2, otherwise plus. Distinct orders require distinct primes. All these are inherited, not newly independently audited. By the previous adaptive theorem the only remaining even K at this height is K=2.

For donor q define the finite active odd-prime set
    A_q = {t in S: t odd, t!=q} union
          {odd prime divisors of ord_t(q): t in S odd, t!=q}.
All its members are <=Q. For an endpoint at q write
    e=2^v u m,   u=prod_(r in A_q) r^v_r(e),  m odd, gcd(m,u)=1,
    T=tau(u).
The residual m has no prime factor in A_q. It may contain inactive small primes: we do not pretend it is necessarily prime or rough. For each r in A_q, v_r(e)<=10 above a fixed threshold, because v_r(e)>=11 yields twelve qualifying orders e/r^j, 0<=j<=11. Thus all cores 2^v u are in a finite computable set, bounded for example by F_Q=2^11 prod_(odd primes r<=Q)r^10. Enlarge the structural cutoff so e>F_Q^3 and e is sufficiently large relative to 2^11. Every divisor formed by dividing e by any divisor of 2^v u then qualifies. If m>1 is composite and t is its smallest prime factor, e/t and e/(2t) also qualify, since t<=sqrt(m). All of these threshold conditions can be made effective in E using e>=E/(2b). No external prime magnitudes assumed bounded.

## 2. New full-core resource function

For a fixed support and above a computable height, each endpoint at q with core data (v,u), T=tau(u), consumes at least
    C(v,T) = 0                              if T=1,v=1
             max(2,v-1)                     if T=1,v>=2
             2(T-1)                         if T>=2,v=1
             (v+1)T-3                       if T>=2,v>=2.
All charges are distinct resources (extra incidences or pair-supported high-high primes), across all six endpoints. Consequently
    sum_(six endpoints) C(v,tau(u)) <= N2+X = 3N-24.          (A)
In particular this strengthens the earlier marked-factor multiplicity bound when two distinct active odd factors occur, and the old two-resource bound for high two-adic lengths. It is a necessary condition, not a construction of actual graph realizations.

### 2a. Core with T>=2

For every d|u, e/d and e/(2d) give qualifying plus/minus orders. More generally e/(2^j d), j=1,...,v, give vT different minus orders. Therefore c_plus>=T, c_minus>=vT. If T>=7 the two halves already require X>=10, impossible at budget9. Hence T<=6. There are at most two distinct primes in u (three would give tau>=8).

For the plus half: if c_plus>=T+1, charge T-1 excess incidences. Otherwise c_plus=T. Since e>F_Q^3, m>1. If m is composite its least prime factor t is not in A_q and e/t is a new qualifying plus order distinct from all e/d, contradiction. Thus m=s is an odd prime. Enlarge the threshold so s>Q^(F_Q+1), s>g_i, and s>F_Q. This follows effectively from s>=E/(2b F_Q) and g_i<=c+2l. All T cyclotomic components Phi_(2^v d s)(p) for d|u have nonempty disjoint prime supports and only primitive prime factors: the only possible nonprimitive prime would be s, which would divide p^(2^v d)-1<s. Every such prime exceeds s, hence is outside S and the factors of every base's q^2-1, and survives common cancellation because its order exceeds g_i. Exact allocation makes every such prime globally high-high, with its full valuation in that half (it exceeds every prime factor of e). Since c_plus=T each component is one prime power. In particular the highest component is
    Phi_(2^v u s)(p)=Phi_(2^v u)(p^s)/Phi_(2^v u)(p)=ell^a.
The analogous argument for the minus half when v=1,c_minus=T uses Phi_(d s)(p) for d|u and the highest Phi_(u s)(p). The least factor argument uses e/(2t) in that case. If v=1 and c_minus>=T+1 we charge T-1 extras instead. For v>=2, minus already has vT-2 extra incidences, so no minus anchor needed.

For either selected highest component, write f=2^v u for plus or f=u for minus with v=1. These f belong to a finite computable family f<=F_Q. The polynomials Phi_f are monic with simple nonzero roots and integer coefficients, computable by exact cyclotomic division (no assertion of coefficient absolute value one for general f). Write s=3h+j, j=0,1,2, x=p^h. Then
    Phi_f(p^j x^3)=Phi_f(p) ell^a.
For a>=2 apply the already inspected Berczes-Evertse-Gyory 2013 Theorems 2.1,2.2,2.3 over Q, only infinite place. The polynomial has degree>=3, simple roots, and ell prime>=2; coefficients and RHS constant range in a finite computable family. This gives effective absolute height for s and E<=2b F_Q s. Hence above that bound a=1. This uses the published theorem as recorded in the previous report, not a fresh independent literature audit in this turn.

Now phi(u)/u>= (1-1/3)(1-1/5)=8/15 (at most two distinct odd prime factors, repeated factors do not lower this ratio). The degree of the selected component is
    phi(f s)=(e/2)*(phi(u)/u)*(1-1/s) >=4e/15-F_Q.
The inherited elementary cyclotomic lower bound Phi_n(p)>p^phi(n)/4 gives
    log2 ell > (4/15)(Z-P)-F_Q b-2.
Thus 2 log2 ell>Z/2+1 whenever Z>16P+60F_Q b+150, a sufficient (deliberately enlarged) inequality. Therefore ell^2>sqrt(W)+1 and ell is pair-supported, valuation one at its two vertices, by exact conservation and the earlier mass lemma. Charge that pair prime and T-2 excess incidences (total T-1). This yields T-1 resources at plus, and T-1 at minus if v=1 or vT-2 if v>=2. Their sums are precisely the claimed core cost.

### 2b. Core with T=1

If v=1 no resources need be charged. If v=2, the local four-divisible endpoint proof of NINE_PRIME_QUARTER_MASS_CLOSURE section3 gives two resources. It does not require absence of inactive odd factors: c_minus>=4 directly pays two extras; otherwise e=4s with s odd prime by the divisor count, s large; at c_minus=2 both Phi_s(p),Phi_(2s)(p) are single prime powers, and at c_minus=3 at least one is. The inherited quarter-square obstruction makes each chosen prime pair-supported. This proof for v=2 is unaffected by the new core definition.

For v>=3, c_minus>=v from orders e/2^j, 1<=j<=v. If c_minus>=v+1, charge v-1 extras. If c_minus=v, write e=2^v m; m>1 by large e. If m composite, t its smallest prime factor, the 2v different divisors 2^j m and 2^j m/t, 0<=j<v, are qualifying minus orders (minimum>=sqrt(m), v<=11 fixed, e large). Contradiction. Thus m=s prime, s>=E/(2b*2^11) large. All v components Phi_(2^j s)(p), j=0,...,v-1, in minus are nonempty, primitive, globally high-high as in section2a, with disjoint supports and full valuations. So each is a single prime power. Choose the highest, written
    Phi_(2^(v-1) s)(p)=(p^(h s)+1)/(p^h+1)=ell^a,
    h=2^(v-2)<=512, e=4hs.
The same finite-family superelliptic argument, using p^(hj)x^(3h)+1=(p^h+1)ell^a, gives a=1 effectively. Its size is less than p^(hs)<=W^(1/4), but its square cannot divide any raw half-binomial at another donor above an effective height. Indeed the exact quarter-square proof in the preceding report applies with bounded h<=512: C0=p^h+1<=2^(512b+1), x0=p^(hs), log2 x0>(Z-P)/4, y=q^(f'/2), log2 y>(Z-P)/2. If y+tau=a0 ell^2, then a0<=2^(P/2+1024b+5), and the rational R=a0 p^(2hs)/(C0^2 q^(f'/2)) satisfies |R-1|<=8/min(x0,y). R=1 forces y|a0 by distinct bases. Otherwise standard three-rational product-form Matveev, with rational coefficient height O_S(l^2), gives |R-1|>2^(-C_S l^3) for an explicit support constant. Both cases imply E<=C'_S l^3, so there is a computable dyadic cutoff. The same constants can be enlarged to cover the two h=1 signs used at v=2. Thus selected quarter prime occurs at exactly two vertices, valuation one, by exact conservation. Charge one pair prime and v-2 extras, total v-1.

### 2c. Disjointness and effectiveness

All excess charges are at their own vertices and at most the available c_v-2. Same-donor selected primes are distinct by reduced-half coprimality or distinct primitive orders within a half. Marked prime charges in section2a exceed W^(1/4); quarter charges in section2b are strictly smaller than W^(1/4), so cannot coincide. Within each group, equality of two selected primes at distinct donors implies equality of fixed polynomial quotients
    Phi_d(p^s)/Phi_d(p)=Phi_f(q^t)/Phi_f(q).
Here d,f from a finite computable family <=F_Q (quarter d=1,2 or a power of two), s,t>=E/(2b F_Q), coefficients and denominators bounded by computable constants. If A bounds absolute coefficients, relative errors of monic polynomials at X=p^s,Y=q^t are <=A/(X-1), A/(Y-1). For X,Y>=4A+4 the ratio of the leading monomials with fixed denominator coefficients differs from one by at most 8A/min(X,Y). If it equals one, unique prime factorization bounds s by the bit length of a fixed coefficient denominator (distinct bases). Otherwise the inherited three-rational Matveev bound gives a lower bound 2^(-M_S l) with computable M_S; hence min(s,t)<=M_S l+bit_length(8A)+1. Both yield an effective E cap because s,t>=E/(2b F_Q). This generalizes the previous comparison to arbitrary bounded integer coefficients; it is not a claim of effective arbitrary multi-term S-unit bounds.

To construct an explicit computable cap, start with the previous adaptive cap, impose the structural inequalities above by dyadic doubling, enumerate the finite polynomial family up to F_Q and its coefficient bounds. For each polynomial use the explicit BEG bounds as recorded in the previous report with a common degree bound 3F_Q (or larger) and maximum joint coefficient height calculated from Phi_d(p^j X^3),Phi_d(p),p in S,j=0,1,2. Enlarge the previous quarter-square constants by replacing h<=2 with h<=512, and the fixed polynomial comparison constants with the finite family bounds just given. All inequalities are of the form E<=constant or E<=constant*l^j for fixed j, which have effective dyadic cutoffs. Taking their maximum supplies one computable height H_core(S) above which (A) holds for every N<=11. This is an effective algorithm for the cap, not a materialized numerical value or a practical exponent bound. No new external analytic theorem needed.

## 3. Finite active-core profile algorithm

With K=2, let B=3M-24 for a chosen upper bound M=10 or11. By (A) enumerate all possible active cores u for each donor with 2(tau(u)-1)<=B and 1<=v<=B+1, retaining C(v,tau(u))<=B. This covers every actual core, since (A) and positivity imply both restrictions (v=1 neutral allowed). It need not cover all actual inactive factors; those are intentionally unconstrained. For odd receiver t!=q, multiplicative order divides t-1; all of its odd prime factors are in A_q, and t itself is in A_q. Hence exact valuation
    V(q,t,v,u)=lambda(t,q)+v_t(u) if ord_t(q)|2^v u, else 0.
At t=2 the exact valuation is lambda(2,q)+v-1, so for differences use v-1. All diagonal entries set zero. No rounding or heuristics. Unlike the earlier three-shape filter this handles arbitrary orders, repeated active factors, multiple active factors, and high lifts.

Enumerate ordered endpoint pairs per donor with costs summing to <=B. Compute vector delta_q=V_upper-V_lower. For D=U-L>0 even, R=D/2, impose exact necessary congruences from unequal valuations: if vL!=vU, v2(R)=min(vL,vU)-1; if equal v then 2^v divides R. For any active odd prime r dividing uL or uU, if valuations differ, v_r(R)=min(v_r(uL),v_r(uU)); if equal a, r^a divides R. This follows from the elementary unequal-valuation sum rule; in the equal two-adic case the two normalized odd integers differ by an even integer. Inactive odd factors are ignored, giving a relaxation, not a false exclusion.

For each of three nonconstant sign vectors up to global sign reversal, compute the exact receiver rows
    D_t=eps_t sum_(q!=t) eps_q delta_q[t].
Check positive even D_t and all congruences, total cost <=B. Every genuine large candidate must pass; passing profile is not necessarily realizable by large exponents, binomials or external graph, so cannot assert collision.

Optimization: for each donor t compute a finite cap on D_t by summing the maximum absolute delta_q[t] over the two other donors' pair lists. For each pair form its allowed positive even D-set up to cap. Pairs with the same delta vector and same allowed D-set may be replaced by the least-cost pair, since all remaining tests involve only those quantities and total cost. This preserves existence of a passing relaxed profile, not multiplicity of raw profiles. Check largest receiver first and then the other two. Code contains no floating point.

## 4. Actual certificate through Q=500

Previous TEN_ELEVEN_PRIME_ADAPTIVE_RESOURCE gives N<=11,K>=4 on all fixed supports, and all even K,N<=10 when all directed lifts at odd receivers equal1. For N<=10 it therefore suffices to enumerate triples containing at least one ordered pair (q,t) with t odd and lambda(t,q)>1. Compute every such pair among the primes<=500 by exact modular exponentiation and include every possible third prime. This is an exhaustive cover of the residual support class, no magnitude or order heuristic.

Actual final source experiments/core_profiles.py, commit a0361b4197a8072fc89b119ce49598e97089ceec, Git blob c0dbfaae86d1ce5bed96017f6b494e21402c6f74, SHA256 9acb057ff9db8c11e9bcc22660d4000c9d368021c98f7375154df2a8b3ef0c62. Executed in local container, exact fetched remote blob matches local git hash-object. Actual final invocation:
    python core_profiles.py --limit 500 --budget 6 --high-only
stdout:
    all supports 138415 directed high pairs 135 explicit supports 11628
    {'supports': 11628, 'last': 22}
No SURVIVOR output. There are 95 primes<=500, binom(95,3)=138415. All 11628 residual supports with a nonordinary directed odd lift were explicitly tested with budget6; 22 compressed profiles reach the final row and none pass. The other 126787 supports are covered by the previous ordinary-lift theorem, not directly searched for actual collisions. Earlier unoptimized exploratory run to Q<=97 tested 2300 supports with zero survivors; an unoptimized Q500 high-only run timed out and was not counted as completed. Optimized Q300 high-only completed 4317 explicit of 37820 total, zero survivors (subset of Q500, not additional groups). The final Q500 execution completed successfully after merging profiles.

THEOREM (computational with symbolic effective reduction). On every fixed three-prime support with Q<=500, all even-K collisions with N<=10 globally high-high primes have computable absolute exponent height. The previous analytic cap together with H_core(S) suffices. This result has no ordinary-lift restriction within Q<=500. No exponent search up to the height cap; not a collision absence certificate. General Q>500 remains open.

## 5. Actual controls and an honest obstruction at eleven primes

Executed experiments/core_profile_controls.py, commit 6954f1add483b1238f53e5e9a62ff82be208aa30, Git blob 160774358a97a1e3423b2b0229f1336cc12f0e26, SHA256 9aef7a986e5f7caf973d67ca59cc5bdfddb3d834d08e7b14239c251e128b7ba0. Local executed hash matches fetched exact remote. Stdlib Python.
    valuation controls 27756 increment congruences 155895 brute solver equivalence 56
    budget-nine positive profile control 2 ((1, -1, -1), ((3, (0, -2, -1), 2, 5, 1, 1), (3, (1, 0, 1), 1, 1, 2, 5), (3, (-3, 0, 0), 4, 1, 1, 1)), (2, 2, 2))
    ALL CHECKS PASSED
The 183707 primary ingredient groups (27756+155895+56) check exact valuation compression on sampled actual lengths, congruences on actual ordered length pairs, and equality of existence results between the compressed and uncompressed finite solvers at all 56 triples of primes<=19. The positive budget9 control is deliberately not included in that total. It demonstrates the limitation of the relaxation: for S=(2,5,11), signs (+,-,-), D=(2,2,2), endpoint core pairs (v,u) at 2: (2,5)->(1,1); at 5: (1,1)->(2,5); at 11: (4,1)->(1,1). Each pair costs3, total9. This is a real necessary-profile survivor under the relaxed arithmetic conditions, NOT an actual collision. No assumption of existence of full exponent lengths or graph realizing it. An exploratory budget9 ordinary-lift run to Q47 timed out after finding some such survivors; no complete Q47 result asserted. Hence cannot copy the ten-prime argument to eleven primes unchanged.

## 6. Limits and next target

