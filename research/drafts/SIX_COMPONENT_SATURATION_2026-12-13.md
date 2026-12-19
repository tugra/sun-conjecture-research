> Archived AI-generated research draft. Not independently reviewed or Lean-verified. Claims are provisional and may depend on unverified earlier reductions. Operational/provenance lines were omitted; this is not a certified proof.

# Six-component saturation obstruction and closure of the single useful high-edge class


## 1. Statement

Fix a three-changed-prime support S, even K and N<=10 globally high-high external primes. Above a computable support-dependent height (enlarging H_core(S) if necessary), there can be at most one endpoint with active-core type (v,T)=(2,2) or (1,3). Type (5,1) is impossible. Consequently, by the preceding symbolic classification, all fixed supports having at most one useful high edge have effectively bounded exponent height, without a numerical restriction on Q or on the lift. For a remaining large-height N<=10 candidate, at least two useful high edges are necessary. Multiple useful edges remain open.

## 2. Per-donor capacity (new)
Use the inherited four pairwise coprime reduced half vertices at each donor, with c_v counting every occupied globally high-high prime there, even a low-order leaf. Each globally high-high prime can occupy at most one vertex of a given donor. Thus for EACH donor p, sum of its four vertex counts <= N <=10. This is stronger in local applications than the aggregate resource budget.
For one endpoint e=2^v u m, T=tau(u), the inherited qualifying divisor argument gives c_plus>=T, c_minus>=vT, and every vertex has count>=2. The other endpoint's two vertices therefore have total count>=4. In particular max(2,T)+max(2,vT)<=6.
This excludes (5,1), since 2+5>6. For (v,T)=(2,2), the lower bounds on the four vertices are (2,4,2,2); for (1,3) they are (3,3,2,2). Both sums are 10. Hence N=10 and ALL these lower bounds are exact. In each special endpoint the two halves have precisely T and vT primes, no excess. A second such endpoint cannot be at the same donor, since its own two vertices require six rather than two+two.

## 3. Six forced pure components

Write f=2^v u. In either saturated type tau(f)=(v+1)T=6; u=r for (2,2) and u=r^2 for (1,3), r an odd active prime. For large height m>1 and m>=f^2, since f<=F_Q and e>F_Q^3. If m is composite let h be its least prime factor. The minus divisors a*m and a*m/h for a|f/2 are 2*vT distinct divisors of e/2: gcd(m,f)=1 and h does not divide f. Every one is >=sqrt(m)>=(f*m)^(1/3), so qualifies under the inherited divisor lemma. This contradicts c_minus=vT. Thus m=s is prime.

Enlarge the effective cutoff so s>Q^(F_Q+1), s>g_p and s>F_Q. This is effective since s=e/f>=E/(2bF_Q), and g_p<=c+2 log_2 E as in the previous report. The six cyclotomic components Phi_(d*s)(p), d|f, each have only primitive prime factors: the only possible nonprimitive prime is s (largest index prime); if s divides the component, ord_s(p)|d, hence s divides p^d-1, impossible by size. Every primitive prime is 1 mod d*s, exceeds s, and so lies outside S and all small-order base factors p_i^2-1. Its order exceeds the common cancellation gcd. The inherited exact allocation therefore counts it as globally high-high. Distinct d give disjoint prime supports within the donor. Exactly vT components lie in minus (d|f/2) and T in plus (d not dividing f/2). All components are positive integers >1 at these heights. Since the half counts attain these exact minima, each component is a single prime power:
    Phi_(d*s)(p)=Phi_d(p^s)/Phi_d(p)=ell_d^a_d.
This argument applies to EVERY d|f, not merely the highest component used for mass charges in the old theorem.

## 4. Effective purity and distinctness across donors

For fixed support, all p,d in the above expressions range over a computable finite set. Write s=3h+j, j in {0,1,2}, x=p^h. Then
    Phi_d(p^j*x^3)=Phi_d(p)*ell_d^a_d.
The polynomial has degree 3*phi(d)>=3 and only simple roots: Phi_d has simple nonzero roots, and differentiation of the composition is nonzero at each root. RHS coefficient is positive and fixed for p,d. The Berczes-Evertse-Gyory 2013 Theorems 2.1,2.2,2.3 over Q with only the infinite place give an effective bound on a_d>=2 and then on log x, since ell_d>=2 is neither zero nor a root of unity. Thus bound s, and E<=2bF_Q*s. Above the maximum over this finite family all a_d=1. Rechecked the original paper (DOI 10.5486/PMD.2013.5748, printed page730, including PDF screenshot) this turn: https://publi.math.unideb.hu/paper/1797/download/10_5486_PMD_2013_5748.pdf .

Suppose one pure component at p equals one at distinct prime base q:
    Phi_d(p^s)/Phi_d(p)=Phi_k(q^w)/Phi_k(q).
Let C=Phi_d(p), D=Phi_k(q), A>=1 bound absolute coefficients of all relevant monic cyclotomic polynomials. Set X=p^s, Y=q^w. Relative errors in the leading monomial approximations have magnitude <=A/(X-1) and <=A/(Y-1). Hence for X,Y>=4A+4 the positive rational
    R=(D/C)*p^(s*phi(d))*q^(-w*phi(k))
satisfies |R-1|<=8A/min(X,Y). If R=1, unique prime factorization implies p^(s*phi(d))|C, bounding s by log_2 C. If R!=1, apply the standard Matveev lower bound for a product of three positive rationals minus 1: p,q,D/C, with fixed heights and exponent sizes <=E (since phi(d)<=d<=f). For example, the form stated in Theorem 1 of https://www.mdpi.com/2227-7390/9/20/2588 (Matveev 2000 DOI 10.1070/IM2000v064n06ABEH000314), rechecked this turn. This yields |R-1|>exp(-M_S*(1+log E)), with computable M_S depending only on the support/finite family. Comparison bounds min(s,w) by a fixed constant times (1+log E), whereas min(s,w)>=E/(2bF_Q). This gives a computable E cutoff by dyadic doubling. No linear independence hypothesis is needed for the nonzero case; the exact zero case was handled separately. This is the same analytic comparison as ACTIVE_CORE_RESOURCE_PROFILES section2c, now for ALL six components at each saturated endpoint. No equality of primes across two distinct donors' saturated components can hold above that cutoff.

## 5. Contradiction and new theorem

A saturated endpoint requires six distinct globally high-high primes. Two saturated endpoints at distinct donors require disjoint six-element sets by section4. Thus N>=12, contrary to N<=10. Same-donor occurrence was already excluded in section2. This proves the general at-most-one saturated endpoint restriction, even with multiple useful edges. Type (5,1) is also excluded and can be removed from future exact symbolic profile enumeration.

By SINGLE_USEFUL_LIFT_SYMBOLIC_CLASSIFICATION, the remaining all-odd unique-useful-edge profiles force lower endpoint (v,T)=(2,2) at both q and z. The new obstruction rules them out, independently of lambda, reciprocal-order constraints, Fibonacci descent or Q. Supports containing2 with one useful edge were already excluded; supports with no useful edge were covered by USEFUL_LIFT_PROFILE_CERTIFICATE_Q2000. Hence for arbitrary fixed three-prime S with at most one useful high edge, even K,N<=10, E is effectively bounded. This is a new extension of the effective-height theorem, not injectivity. It relies on inherited graph, primitive-divisor qualification, single-edge symbolic classification and structural bounds; these were not re-proved in this turn. No external prime-size scan was extended.

## 6. Actual controls, provenance, limits

