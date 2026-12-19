> AI-assisted historical research draft. Not independently audited or Lean-verified. Some operational lines omitted. Conditional claims require checking their dependencies.

# Effective fixed-support height bounds without mixed-limit exclusions — 2026-11-30


## 1. Setup and general p-adic bound

Fix d distinct primes S, k>=2 (valuation and rational-height arguments also valid for k=1), positive integers A_p,r_p, signs epsilon_p=+/-1. Put
  X_p=p^(k A_p), Z_p=p^(k r_p),
  rho_p=(X_p Z_p-1)/(Z_p(X_p-1))=1+(1-1/Z_p)/(X_p-1),
  E=max_p k(A_p+r_p).
Study product rho_p^epsilon_p = T=a/b>0, a,b positive coprime integers. For T=1 this is exactly the reduced Sun collision after canceling identical prime powers. A collision is PRIMITIVE here iff no nonempty proper subset of its changed primes has signed product 1. This is a definition about transfer factors, not the S-unit expansion's zero subsums.

For distinct primes p,q set c(p,q)=v_p(q^(p-1)-1) for odd p and v_2(q^2-1) for p=2. By multiplicative order and LTE, v_p(q^u-1)<=c(p,q)+v_p(u), for every positive integer u. For odd p, order t|p-1; when t|u the valuation is c+v_p(u), otherwise zero. For p=2 use the odd/even LTE cases, with q odd. For each p, v_p(rho_p)=-kr_p, while v_p(rho_q)=v_p(q^(k(A_q+r_q))-1)-v_p(q^(k A_q)-1) for q!=p. In the signed equation, rearrange and multiply by epsilon_p. Discard the negative of a nonnegative valuation in each q summand, keeping at most one of the two valuations. Then
  kr_p <= |v_p(T)| + sum_{q!=p} [c(p,q)+v_p(u_q)], u_q<=E.
Consequently
  Z_p <= C_p E^(d-1), C_p=p^(|v_p(T)|+sum_{q!=p}c(p,q)).
Let C=max C_p. All exceptional lifts are included in the exactly computable C. This improves the previous increment-only estimate by linking every increment to the largest scaled upper length E. For fixed S,T, C is independent of k,A,r. c can be computed by modular exponentiation modulo successive p powers; no factoring of q^(p-1)-1 is necessary.

## 2. Rational separation in increasing lower-base order

Sort X_1<X_2<...<X_d (distinct by prime factorization). Let P_j=prod_{i<=j}rho_i^epsilon_i, P_0=1. In lowest terms or not, P_j=N_j/D_j has positive numerator and denominator <=prod_{i<=j}X_i Z_i, since each local numerator and denominator is at most X_i Z_i (including inverses). If P_j!=T,
  |T/P_j-1|=|a D_j-b N_j|/(b N_j) >= 1/[b prod_{i<=j}X_i Z_i].
But all remaining factors lie between L^-1 and L where L=X_{j+1}/(X_{j+1}-1)>1. Their signed product T/P_j lies in [L^(-(d-j)),L^(d-j)], hence
  |T/P_j-1| <= L^(d-j)-1
             <= (d-j)2^(d-j-1)/(X_{j+1}-1)
             <= d 2^(d-1)/(X_{j+1}-1).
Here L<=2 and the finite geometric sum identity gives the middle inequality. Combining,
  X_{j+1} <= 1 + b d 2^(d-1) prod_{i<=j}X_i Z_i.    (R)
Valid for j=0 whenever T!=1 and all proper j for which P_j!=T. No approximation/limits to classify and no nondegenerate multi-term S-unit theorem required.

## 3. Effective fixed-support theorem

Assume either:
(A) T!=1, with P_j!=T for every j<d (automatic for all signs +1; also for any signed representation with no nonempty subset of remaining terms having product 1); or

More generally suppose for some positive integers C,w,
  Z_i <= C E^(d-1) X_i^(w-1).                         (V)
Fixed S uses w=1 and C above. For K=max(2,D^D,b d 2^d C^d), M=d(d-1), write B(E)=K E^M.
In (A), (R) at j=0 gives X_1<=1+b d 2^(d-1)<=B(E). In (B) X_1<=D^D<=B(E).
For every j=1,...,d-1, combining R and V, since prod X_i^w>=1, E>=1,C>=1,
  X_{j+1} <= B(E) prod_{i<=j}X_i^w.
Induct on j to obtain X_i <= B(E)^((w+1)^(i-1)), since 1+w sum_{i<=j}(w+1)^(i-1)=(w+1)^j.
At a prime attaining E, 2^E <= X_i Z_i. Therefore with f=w(w+1)^(d-1),
  2^E <= C K^f E^m, m=d-1+d(d-1) f.                (H)
All constants are known. Explicit integer cutoff: let ell=bit_length(C)+f*bit_length(K), so C K^f<2^ell. Start H=max(2,2m,ell+1); double until H>=ell+m bit_length(H). Termination because H grows faster than log H. Then 2^H>C K^f H^m, since log2 H < bit_length(H); and for integers E>=H>=2m the function 2^E/E^m increases, by Bernoulli 2(E/(E+1))^m>=2(1-m/(E+1))>1 (m=0 also fine). Thus E<H. This explicitly bounds k and every A,r simultaneously, with no pre-imposed k cutoff in (A).

Consequences:
1. For fixed S and positive rational T>1, ALL products of local ratios at these distinct primes equal to T are effectively enumerable, even over all k>=2. No restriction on number d of fixed primes or any lower/upper exponent. A fixed allowed set may be handled by all subsets. This strengthens the previous two-ratio result in number of factors but does not remove its unrestricted-prime feature; for >=3 factors the general arbitrary-prime fixed-target problem remains open.
2. For fixed S and D, ALL primitive reduced collisions with dmin<=D are effectively enumerable across all k>=2. No bound on any other lower root or any increment. This is stronger than fixing all lower roots. If a collision is decomposable, recursively split a proper signed product-1 subset from its complement until each component is primitive. A component containing the minimum root still has dmin<=D. Thus existence/nonexistence of ANY collision with changed support contained in a fixed finite allowed set and dmin<=D is decidable by checking primitive components on all nonempty subsets. This is not a full enumeration of decomposable collisions whose other components have unbounded roots. No assertion of effective fixed-support finiteness without a minimum root bound for T=1.
3. Signed T!=1 representations that contain a separate product-1 component are not covered by case (A); don't claim full signed-target effectiveness. All-positive representations are automatically covered.

## 4. Uniform extension to arbitrary primes under a bounded-lift hypothesis

Do not fix S itself; fix only d, T and a nonnegative integer c bounding all ordered pair lifts c(p,q)<=c for p!=q in S. Then from section 1,
  Z_i <= max(a,b) p_i^(c(d-1)) E^(d-1)
      <= max(a,b) X_i^ceil(c(d-1)/2) E^(d-1),
since X_i>=p_i^2 and k>=2.
This is (V) with C=max(a,b), w=1+ceil(c(d-1)/2). Thus the entire height argument applies with constants independent of the primes themselves. E<H and X_i<=B(E)^((w+1)^(i-1)) bound each prime and all exponents effectively; finite enumeration, testing distinct primality, lift restriction, and exact ratio equality. Applies to all-positive fixed-target representations, and primitive homogeneous collisions with fixed d,D,c. Also applies to fixed d,D,c nonexistence decision for general decomposable collisions on at most d changed primes, by taking the primitive component containing the minimum root (lift condition inherited by subsets). This is an unconditional implication under explicitly stated bounded-lift hypotheses, not an assumption that all prime pairs have bounded lifts. In particular, any infinite sequence of such primitive collisions with bounded dmin and fixed d would force unbounded maximal lift. No implemented arbitrary-prime enumeration in this checkpoint; uniform_cap computes the bound, and positive controls check it.

## 5. Exact fixed-support DFS and reproducibility

Source experiments/a001157_fixed_support_effective.py (commit 5e9009894a149a7bf1d0e005033bb4bb7899b85c; local git hash-object and fetched blob fce9fef50291403184867ddb6dc9c5aaa02a8169; SHA256 ce32eddc23e26fde7e584f85c905e0dc9e84f909f0d2c9350dce931c24e37729). Python stdlib only, exact integers/Fraction. For a fixed support and sign vector, compute strict E cutoff, all per-prime increment caps from C_p E^(d-1). Enumerate increasing X, first bounded by D^k for T=1 or by the nontrivial residual ratio bound. At a prefix with residual U=T/P_j!=1, select the sign matching U>1 or U<1 (invert U if needed); if t factors remain on that sign, their product must be >=max(U,1/U). Upper bound L^t then gives next root X<=1+t*2^(t-1)/(max(U,1/U)-1). Each remaining prime is tried at all lengths satisfying this and E cutoff. For each candidate, prune if the product of remaining matching-sign limits at their smallest allowed roots is <=max(V,1/V), where V is the updated residual; the actual finite product is strictly smaller than that limit product. For the last prime p, invert the ratio exactly: r=-v_p(rho)/k, X=1+(1-p^(-kr))/(rho-1). Check integer pure p power with positive multiple-of-k exponent, all caps and exact equality. Proper residual 1 branches skipped (all primitive solutions retained); the code may also find decomposable solutions without a zero prefix, but does not purport to enumerate all decomposable cases. No floating point used in decisions (timer only floating). Signs for T=1 enumerate up to global reversal, which does not lose existence. The existing divisor lemma safely skips p^A<k when T=1.

Actual assistant runs:
  D=7  S=(2,3,5,7)       nodes 4817   max strict cap 1552   hits 0, 0.093s
  D=30 S=(2,3,5,7)       nodes 9851   max strict cap 2392   hits 0, 0.269s
  D=250 S=(2,3,5,7)      nodes 27662  max strict cap 31896  hits 0, 1.015s
  D=7  S=(2,3,5,7,11)    nodes 287529 max strict cap 6092   hits 0, 11.307s
  D=30 S=(2,3,5,7,11)    nodes 639103 max strict cap 9548   hits 0, 24.172s
Additional D=30 run for all five 4-element subsets of (2,3,5,7,11):
  (2,3,5,7) 9851/2392/0
  (2,3,5,11) 5171/2398/0
  (2,3,7,11) 8108/2398/0
  (2,5,7,11) 3431/2392/0
  (3,5,7,11) 1931/2398/0
  Total 28492 DFS nodes, 0 hits, 0.748s.

Combined corollaries:
- If all changed primes lie in {2,3,5,7} and dmin<=250, no collision for any k>=2, any exponents or any identical prime factors outside this set. Primitive size 4 excluded by new certificate; size <=3 by previous LOWER_ROOT_EFFECTIVE section 7. Decomposition argument covers all.
- If all changed primes lie in {2,3,5,7,11} and dmin<=30, no collision for any k>=2, any exponents or unchanged factors. Primitive size 5 and all 4-element subsets excluded by new certificates; primitive size <=3 by previous section 7. These statements use actual exact computer checks plus analytic reductions, not a guessed exponent bound or Lean verification.
- For exactly 4 or 5 changed primes in these fixed small supports, decomposition would require a component of size <=2, excluded by earlier two-prime theorem (all primes <=313). The more general component argument above is sufficient even without this observation.

## 6. Limits and next research

