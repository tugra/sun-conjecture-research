> Archived AI-generated research draft. Not independently reviewed or Lean-verified. Claims are provisional and may depend on unverified earlier reductions. Operational/provenance lines were omitted; this is not a certified proof.

# Twelve-component cross-elimination obstruction


## 1. Result

In the inherited fixed three-changed-prime support regime, even K, N<=10 globally high-high external primes, above a computable support-dependent height, the following configuration is impossible: at donor a, one endpoint has (v,T)=(1,2) and the other (3,1); at a distinct donor b, an endpoint has (3,1). No sign condition is required. In particular the base-two common odd-core branch on S=(2,p,t) with all contributing high orders odd-core cannot have (v_L2,v_U2,D2,#active odd donors)=(1,3,2,1). The remaining common-core shapes are (1,1,4,2) and (1,2,2,1); the earlier (2,1,2,1) was excluded in SIGNED_SATURATION_MASS_OBSTRUCTION. This is an effective height statement, not absence of collisions below the cap.

## 2. Fixed component product separation (new extension)

Use the inherited structural bounds E=max U, W=max p^U, E<=log2 W<=b0 E, e>=E/(2b0), and the finite core bound F_Q. For any endpoint of the indicated types with e=f*s and s a sufficiently large prime, f fixed in the finite core family, define P_(p,d,s)=Phi_d(p^s)/Phi_d(p)=Phi_(d*s)(p), d|f. These are positive integral values and have log P >= c_S E after increasing the cap, by the inherited cyclotomic lower bound and s>=E/(2b0 F_Q). All constants and finite families depend only on S.

Claim: for any fixed computable polynomial exponent bound C E^k, two nonempty positive products of these components at distinct prime donors a,b cannot be equal above a further computable height. The factors at one donor may come from BOTH endpoints, with different large cofactors. Specifically,
  product_i P_(a,d_i,s_i)^alpha_i != product_j P_(b,k_j,t_j)^beta_j
when the weights are positive integers <= C E^k and the lists consist of finitely many of the donor's components. The number of possible components at a donor is bounded on S.

Proof. Let C_i=Phi_(d_i)(a), D_j=Phi_(k_j)(b), both fixed positive integers in finite families. Put
  A=sum_i alpha_i s_i phi(d_i), B=sum_j beta_j t_j phi(k_j),
  R=a^A b^(-B) product_j D_j^beta_j / product_i C_i^alpha_i.
Monic polynomial leading-term errors are O_S(exp(-c'_S E)) in each factor. If the exact products are equal, then |R-1| <= C'_S E^k exp(-c'_S E) at large height, by the product or logarithm estimate for finitely many factors and polynomially bounded weights. Here A,B=O_S(E^(k+1)). In the nonzero case apply the inherited Matveev product-minus-one theorem to the FIXED positive rational bases a,b and each C_i,D_j (omit ones; duplicates may be combined, zero exponents omitted). Their number, heights and logarithms are bounded in the fixed finite family, while exponent magnitudes are polynomial in E. The lower bound is exp(-M_S*(1+log E)), contradicting the exponential upper bound. Crucially do NOT combine the powered denominators into a single rational with potentially growing height. No multiplicative independence assumption is needed for the nonzero form.

If R=1, take valuations at the two distinct primes a,b. Each of A and B is bounded by C''_S times H=sum alpha_i+sum beta_j, since only the fixed denominator primes can compensate those leading monomials. But A+B >= E H/(2 b0 F_Q) as every s_i,t_j>=E/(2 b0 F_Q) and every degree>=1. Contradiction for sufficiently large E. All cutoffs effective by finite enumeration of coefficients and dyadic growth comparisons. This argument uses the same inherited Matveev theorem as before (not a fresh independent source check), now with a bounded number of fixed rational bases rather than a three-term form with a variable rational coefficient. The exponent bound needed below is k=2, with an effectively computable C from log W<=b0 E. No general multivariate S-unit theorem assumed.

## 3. Component counts and primality

At type (1,2) the core f=2r, r odd active prime, and there are four divisors d|f (two for each half). At type (3,1) f=8, also four divisors (three minus, one plus). In either case the inactive cofactor must be a prime s at large height: if composite m, least factor h, the two lists d*m,d*m/h for all d|f are distinct qualifying orders because gcd(f,m)=1 and m>=f^2, so all are >=sqrt(m)>=e^(1/3). At type (1,2) this forces at least four high-high incidences per half, leaving insufficient capacity for the other endpoint's at least four; at (3,1) it forces six minus incidences, exceeding the per-donor capacity with three other half vertices each at least two. The usual effective s thresholds and primitive factor arguments from SIX_COMPONENT_SATURATION apply. All four components have nonempty mutually disjoint prime supports, entirely globally high-high and surviving reduction. Different components at the same donor even across endpoints have disjoint supports (reduced halves are pairwise coprime, distinct orders within a half).

Call a component pure if it has only one distinct prime factor. Above the inherited effective superelliptic cap (enlarge finite family if needed), that component IS its prime, not a higher prime power, by the cubic substitution and BEG used earlier. Pure primes at different donors are distinct by section2 with unit exponents. The proof below needs no assertion about the multiplicities of mixed components.

## 4. Forced twelve-component configuration

Donor a has eight components, four at each endpoint. All have disjoint nonempty prime supports. Since at most ten globally high-high labels exist, at least six of its eight components are pure. Donor b has four components at its specified endpoint, with at most six distinct high-high labels there (other endpoint requires at least four). Hence at least two of these four are pure. Let A,B be the sets of pure primes at the respective donors' indicated components, and P_a=|A|>=6, P_b=|B|>=2. These sets are disjoint. Let X be the set of all remaining globally high-high labels.

Every mixed component at a must contain a prime from X. Indeed its factors cannot belong to A because all component supports at a are disjoint; if supported only on B, it would give an equality between a component at a and a positive product of components at b, forbidden by section2 (weights at most log2 W). Likewise every mixed component at b must contain a prime from X. At each donor those required labels are distinct by disjointness, so
  |X| >= max(8-P_a,4-P_b).
Since N=P_a+P_b+|X|<=10, we obtain P_b<=2 and then P_b=2, |X|>=2, P_a<=6. Thus N=10, P_a=6, P_b=2, |X|=2.

At a there are six pure components and two mixed components; the latter each have at least two labels. These exhaust the entire ten-label capacity, with exactly two labels per mixed component. Since each must contain an X label and cannot contain A, each contains exactly one X and one B, and both X labels appear. At b there are two pure and two mixed components, with at most six labels in that endpoint. Each mixed component again has exactly two labels; it contains an X and cannot contain B, and since the two X labels are disjointly used, it must contain exactly one A and one X. Both X labels occur at b as well. This logic does not assume that any residual fixed factors vanish: counting only the indicated components already saturates the relevant capacity.

Choose either shared prime x in X. Let G be its mixed component at a and F its mixed component at b. Their factorizations are
  G=B_i^k x^m, F=A_j^h x^n
with all four exponents positive. Consequently
  G^n A_j^(h*m)=F^m B_i^(k*n).
The left is a nonempty positive product of components at a and the right at b. All exponents are <=(log2 W)^2<=b0^2 E^2, because each original valuation is <=log2 W. This contradicts section2. Therefore the entire configuration of section1 is effectively bounded. This is an analytic contradiction conditional on the prior reductions, not an inference from the finite control script.

## 5. Actual execution

Executed JS BigInt controls serialized into standalone experiments/twelve_component_cross_elimination.js, commit 63918d0d49d08468133ee5745896b116da35de01, fetched blob fbfbac6b8d6820d5e01508d3e033b56b36d17047, 1658 characters. Actual output: 27 integer count cases, unique feasible tuple (N,A,B,X)=(10,6,2,2); 240 labeled mixed-component placement controls, each shares both X labels across donors; 3888 exact integer cross-elimination identity controls. These fixture integers are not actual cyclotomic realizations and the placement count is not a count of supports or collisions. All assertions passed.

