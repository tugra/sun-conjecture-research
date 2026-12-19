> Archived AI-generated research draft. Not independently reviewed or Lean-verified. Claims are provisional and may depend on unverified earlier reductions. Operational/provenance lines were omitted; this is not a certified proof.

# Effective two-prime transfer exclusion — 2026-11-29


## 1. Third deep-research report follow-up

- Squarefree kernel argument: from verified cross-divisibility X>Q, and V< Q in its notation. For P<Q, JX+HY>PVX>V^2, whereas the positive integer product (JX-HY)(JX+HY)=V^2-U^2<V^2. This supplies the precise magnitude contradiction missing from the report's partial view.
- Six-term nondegeneracy: unique minimum p/q valuation forces both signed pairs to stay together in any zero subsum. Four nonzero block sums remain; a proper zero subset and its complement each require two blocks. The three pairings with Y^2 are all nonzero (including Y^2-X^2 by distinct prime powers). No flaw found.
- Global ESS signature injectivity: for two solutions with equal partition and normalized ratios, select all terms whose new/old ratio has valuation -deltaA_p != 0. This is a union of full zero blocks. Its original sum is -x_p L if deltaB differs, impossible, or -x_p L+y_p R if both increments agree. Original equality then gives L=R and x_p=y_p, contradiction to reduced support. If only deltaB changes, exchange sides. This addresses precisely the block-scaling issue, with zero exponents on either input allowed. ESS supplies only projective counts, not height bounds. Independent expert review still pending; this self-review does not count as independent external verification.
- Report's three-term rearrangement correct; fixed r,s gives fixed coefficients, but general six-term effectiveness does not follow from Bajpai–Bennett. Its suggested constant-fraction coefficient smallness is not by itself sufficient; the logarithmic bound below is much stronger. No new assumptions on exceptional lifting.

## 2. Effective theorem for EVERY fixed pair p,q, ALL k>=2

Let p,q distinct primes, a,b>=0, r,s>=1, k>=2; assume F_k(p^(a+r)q^b)=F_k(p^a q^(b+s)). Define U=k(a+1), V=k(b+1), R=kr, S=ks; all >=2. Then
  (1-p^(-R))/(p^U-1) = (1-q^(-S))/(q^V-1)                 (E)
by the geometric sum formula and multiplicativity. This is an equivalence.
Clearing denominators and taking p- and q-valuations gives exactly
  R=v_p(q^V-1)-v_p(q^S-1), S=v_q(p^U-1)-v_q(p^R-1).
Let c(p,q)=v_p(q^(p-1)-1) for odd p and v_2(q^2-1) for p=2. For odd p, if t=ord_p(q)|V then LTE gives v_p(q^V-1)=v_p(q^t-1)+v_p(V)=c(p,q)+v_p(V), since t|(p-1); otherwise zero. For p=2, V odd gives v_2(q-1)<=c; V even gives v_2(q^2-1)+v_2(V)-1. Consequently
  p^R <= p^c(p,q) V, q^S <= q^c(q,p) U.
With H=max(U,V), C0=c(p,q)log p+c(q,p)log q, get R log p+S log q <= C0+2 log H. This bound handles exceptional valuations as finite computable constants, no generic-Wieferich assumption.

Put X=p^U,Y=q^V and alpha=(1-p^(-R))/(1-q^(-S)). From E, X=alpha(Y-1)+1. Both numerator and denominator of alpha in [3/4,1), hence 3/4<alpha<4/3, X>=3/4 max(X,Y)>=3/4*2^H. alpha !=1 by distinct prime powers. Set Z=alpha q^V/p^U-1=(alpha-1)/X. Then 0<|Z|<2^(-H). Define L=log(1+Z)=V log q-U log p+log alpha. Thus L!=0, |L|<2*2^(-H) (H>=2). Also |L/log p|<4*2^(-H) because log p>=log2>1/2.

Matveev, Izv. Math. 64 (2000) 1217–1269, Corollary 2.3 (not requiring logarithmic independence): for n=3, K=Q, D=1, real case kappa=1, integer b_i, nonzero L, log|L| > -C1(3)(1+log B) A1 A2 A3. B can be max |b_i|. C1(3)<= (3e/2)*30^6*3^3.5 < 2*10^11. Choose b=(-U,V,1), alpha_i=(p,q,alpha); A1=log p, A2=log q, A3=C0+2 log H >=max(h(alpha),|log alpha|,0.16), B=H. Indeed alpha=(p^R-1)q^S/[p^R(q^S-1)], rational logarithmic height <= R log p+S log q. Therefore
  H log 2 < log 2 + 2*10^11 log p log q (1+log H)(C0+2 log H).      (B)
LHS grows linearly, RHS quadratically in log H; beyond H>=e^2 the RHS/H decreases (each factor's logarithmic derivative sums to <1/H, C0 positive; add constant term also decreasing). This gives a computable finite cutoff for H for EVERY fixed p,q, with r,s,k also bounded, unlike ESS count-only finiteness. Can use rational overestimates and doubling to find an explicit integer cutoff. No need for a general six-term effective S-unit theorem.

Primary source https://doi.org/10.1070/IM2000v064n06ABEH000314 ; https://www.mathnet.ru/php/archive.phtml?jrnid=im&option_lang=eng&paperid=314&wshow=paper ; English PDF text Corollary 2.3 and (2.4)/(2.6) directly checked, screenshot retrieval cache miss. This is an application of an established theorem, not a new axiom or Lean proof. Bajpai–Bennett https://arxiv.org/abs/2308.05162 not needed for this argument.

## 3. Uniform initial H<10^20 for all primes <=313

For p,q<=313, log p,log q<6 and C0<=2*312*6=3744 (use c(p,q)log p <= max(2,p-1)log q). At H0=10^20, log H0<60, RHS of (B) <1+2*10^11*36*61*(3744+120)<2*10^18, while H0 log2>5*10^19. Monotonic RHS/H for H>=H0 excludes all H>=H0. Hence the integer cap M=10^20 used in code is valid. Bound on R,S by floor log_p(p^c M), floor log_q(q^c M), calculated with integer division.

## 4. Exact interval reduction, all R,S in cap

Define tau=log q/log p and mu=log alpha/log p. E implies
  0<|V tau-U+mu|<4*2^(-H).
If H>=300, choose integer approximant J/T of tau, T>2M, gcd(J,T)=1. Write e=|T tau-J|. For each possible R,S, if
  dist(T mu,Z) > M e + 4T*2^(-300),
then no solution H>=300: T(V tau-U+mu) differs from integer VJ-TU plus Tmu by at most Me. Continued fractions of the rational midpoint of certified tau intervals merely propose J,T; no assumption that these are actual convergents of true tau is used. All inequalities verified by outward intervals.

If alpha=p^i q^j (detected by exact factor stripping), mu=i+j tau. Let W=V+j, Z0=U-i. If T>M+|j| and (M+|j|)e+4T*2^(-300)<1, then integer |WJ-Z0 T|<1, so it is zero. gcd(J,T)=1 and |W|<T imply W=Z0=0, contradicting nonzero L. This covers dependent logarithms without incorrectly asserting mu distance positive.

Interval implementation: integer endpoints scaled by D=10^100; log of positive rational range-reduced to log z + j log2 with 1<=z<=2. With t=(z-1)/(z+1) in [0,1/3], log z=2 sum_{l>=0} t^(2l+1)/(2l+1). Tail after 120 terms <= (9/4)3^(-241)<1/D, checked by integers. Multiplication/division/addition use outward rounding, denominator intervals positive; reciprocal log via sign reversal. Dist-to-integer lower bound is zero if interval crosses an integer, otherwise min distances to enclosing integers. All decisions use integers/Fraction, not floating point. The code rejects any uncovered R,S, never silently drops one. All R,S>=2 included, even gcd(R,S)=1 cases that cannot arise for k>=2.

Once H<300, use LTE cap with H=299; compare exact fractions (p^R-1)/(p^R(p^U-1)) and (q^S-1)/(q^S(q^V-1)) by dictionary equality (not a modular hash-only check). Enumerate U,V=2..299; any exact equality with gcd(U,V,R,S)>=2 would be a Sun transfer for an appropriate common k. In actual run no exact equalities even in this enlarged domain. Hash collisions in Python dictionary cannot create a missed exact match because Fraction equality is used.

## 5. Result and reproducible evidence

For any two distinct primes p,q<=313, ALL k>=2, ALL a,b>=0 and r,s>=1:
  F_k(p^(a+r)q^b) != F_k(p^a q^(b+s)).
Equivalently injective on positive integers with prime factors contained in any such fixed pair (monotonicity excludes comparable exponent vectors; arbitrary identical coprime prime factors can be canceled). Scope: differing exponent support size at most two with both changed primes <=313, NOT all integers with all prime factors <=313. This is a computer-assisted mathematical proof with human-reviewed analytic reduction plus exact certificate; NOT merely a finite search over a priori bounded exponents. NOT Lean-verified; no assertion of publication novelty. General arbitrary p,q effective finite algorithm follows from (B), but no uniform exclusion for all primes or for >=3 changed primes yet.

Executed in assistant container Python 3.13.5, 11.51 seconds wall:
  pairs 2080 inhomogeneous 275935 homogeneous 13 uncovered 0 exact-match pairs 0



