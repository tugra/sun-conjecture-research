> Archived AI-generated research draft. Not independently reviewed or Lean-verified. Claims are provisional and may depend on unverified earlier reductions. Operational/provenance lines were omitted; this is not a certified proof.

# Exact transfer, Pell obstruction and fixed-support S-unit finiteness — 2026-11-29


## 1. Exact two-prime transfer equation, k=2

Let p,q be distinct primes; a,b>=0 and r,s>=1. Set A=a+1, B=b+1, P=p^r, Q=q^s, X=p^A, Y=q^B. The local factor is F_2(p^a)=(1-p^(-2A))/(1-p^(-2)). Hence
  F_2(p^(a+r))/F_2(p^a) = 1 + (1-P^(-2))/(X^2-1).
Multiplicativity gives the exact equivalence (not merely a necessary condition):
  F_2(p^(a+r) q^b)=F_2(p^a q^(b+s))
  iff (1-P^(-2))/(X^2-1)=(1-Q^(-2))/(Y^2-1)
  iff Q^2(P^2-1)(Y^2-1)=P^2(Q^2-1)(X^2-1).
Equivalently Q^2(P^2-1)Y^2-P^2(Q^2-1)X^2=P^2-Q^2.
All quantities divided by are positive. This preserves the full rational equality, including external prime valuations. For general k>=1 replace each square by kth power in the first identity/equivalence.

The same equation gives an alternative exact signed condition:
  2r = v_p(Y^2-1)-v_p(Q^2-1),
  2s = v_q(X^2-1)-v_q(P^2-1).
This compares the lower length and increment rather than lower and upper lengths. Standard LTE/order splits still apply; do not assume exceptional lifts are impossible. These are only two of all valuations, not sufficient by themselves.

Using verified cross-divisibility, P^2 | sigma_2(q^b) < Y^2 and Q^2 | sigma_2(p^a) < X^2. Thus Y>P and X>Q. From exact equation, X<Y iff P<Q (P != Q by prime factorization). It follows both X,Y>max(P,Q), hence A>r and B>s. For an odd receiving prime p, Y^2=1 mod P^2, so Y=+/-1 mod P^2 (the two factors Y-1,Y+1 have gcd dividing 2), and Y>=P^2-1. Symmetric for odd q; for 2, do not use the two-root claim. In particular if p and q are both odd, A>2r and B>2s: assume P<Q, then X>=Q^2-1 by odd q and X is odd, so X>=Q^2+1 (Q odd); Y>X, and X>P^2. The other order is symmetric. These are necessary conditions, not injectivity.

If r|A and s|B, writing A=rL,B=sM gives equality of geometric sums geo(P^2,L+1)=geo(Q^2,M+1). By A>r,B>s both lengths >=3. This extends the adjacent transfer connection, but is restricted to those divisibilities; no appeal to a conjecture as proof.

## 2. Infinite noncollision family: equal squarefree kernels

Claim: for arbitrary r,s>=1, if P^2-1 and Q^2-1 have the same squarefree part, no collision exists for any a,b>=0. Equivalently their ratio is a rational square.
Proof: write P^2-1=D U^2, Q^2-1=D V^2 for positive integers D,U,V; WLOG P<Q, hence U<V. Put H=Q U, J=P V. The exact equation becomes H^2(Y^2-1)=J^2(X^2-1). Since J^2-H^2=V^2-U^2>0, we obtain
  (JX-HY)(JX+HY)=V^2-U^2.
Both factors are positive integers because JX>HY>0. But X>Q>V from cross-divisibility and D V^2=Q^2-1. Thus JX+HY>JX=P V X>V^2>V^2-U^2, contradiction. No bound on a,b is used. P=4,Q=31 (p=2,r=2,q=31,s=1) has D=15; P=5,Q=49 (p=5,r=1,q=7,s=2) has D=6. These show the class includes nonadjacent transfers; no claim that infinitely many distinct prime-power base pairs satisfy the squarefree condition.

## 3. Two-prime S-unit finiteness, all transfer sizes

Expand exact equation in rational units:
  Y^2 - X^2 - Y^2/P^2 + X^2/Q^2 + 1/P^2 - 1/Q^2 = 0.
These six signed terms have magnitudes in the positive rational S-unit group for S={p,q}. Every hypothetical collision is nondegenerate (no nonempty proper zero subsum). Proof: among six terms, p-valuation -2r appears only in -Y^2/P^2 and +1/P^2; any zero subsum contains both or neither (unique minimum valuation cannot sum to zero). Similarly q-valuation -2s forces +X^2/Q^2 and -1/Q^2 together or absent. Treat these two pairs as blocks and the two remaining terms as singleton blocks. The four block sums are Y^2, -X^2, -(Y^2-1)/P^2, +(X^2-1)/Q^2, all nonzero. A proper zero subset of blocks and its complement must both have at least two blocks, hence exactly two each. Pair Y^2 with -X^2: nonzero because distinct prime powers X,Y>1. Pair it with -(Y^2-1)/P^2: positive. Pair with +(X^2-1)/Q^2: positive. Their complements cannot be zero either. This proves nondegeneracy.
Divide by one term; ESS (below) gives finitely many projective ratios, uniformly in p,q. The ratios recover A,B,r,s: e.g. ratios of term 1 to term 3 and term 2 to term 4 give P^2 and Q^2 in absolute value; term 3 to term 5 gives Y^2, term 4 to term 6 gives X^2. Thus for each fixed pair p,q there are finitely many possible collision quadruples, with no exponent cutoff. This is a count bound, not effective height bound or proof that there are zero.

## 4. Global fixed-support finiteness and uniform count (stronger than the two-prime result)

Theorem (human proof using ESS): let S be any fixed nonempty finite set of d distinct primes. Among pairs of positive integer exponent vectors (A_p),(B_p) with A_p != B_p for every p in S, only finitely many ordered pairs satisfy
  product_{p in S}(1-p^(-A_p)) = product_{p in S}(1-p^(-B_p)).
Moreover the number is bounded by a function of d alone, not by the actual primes. No assumption that the expanded equation is nondegenerate.

Proof: write x_p=p^(-A_p), y_p=p^(-B_p). Expand left minus right; the constants 1 cancel. There are N=2(2^d-1) signed, labeled nonzero monomials, with a term for each nonempty subset of S on each side. Their magnitudes are S-units. Partition the terms into minimal nonempty zero-sum blocks, possible by recursive removal of a minimal zero subsum. Every block has >=2 terms and no proper nonempty zero subsum. There are finitely many partitions. For each fixed block, normalize by a distinguished term. ESS yields a finite, uniform-in-S number of possible signed ratios within that block: the normalized tuple lies in a finite-rank multiplicative group (for size h, U_S^(h-1), rank d(h-1)). Call partition and all block ratio vectors the signature.

Injectivity of signatures on the reduced solutions: suppose two solutions have identical signature. Write deltaA_p=A'_p-A_p and deltaB_p=B'_p-B_p. Each term's new/old ratio is constant within its block. Fix a prime p for which either delta is nonzero. If deltaA_p != 0, consider the terms whose new/old ratio has p-valuation -deltaA_p. This is a union of whole zero-sum blocks, so their ORIGINAL signed sum is zero. By distinctness of the primes, exactly the left terms containing p qualify, plus the right terms containing p iff deltaB_p=deltaA_p. Write L=product_{q != p}(1-x_q)>0 and R=product_{q != p}(1-y_q)>0. The sum of left terms containing p is -x_p L and the sum of right terms containing p is +y_p R.
- If deltaB_p != deltaA_p, the zero sum would equal -x_p L<0, impossible.
- If deltaB_p=deltaA_p, the zero sum gives x_p L=y_p R. The original equality (1-x_p)L=(1-y_p)R then yields L=R and x_p=y_p, contradicting A_p!=B_p.
If deltaA_p=0 but deltaB_p!=0, interchange sides. Thus all deltas vanish, proving injectivity of the signatures. Finite partitions times finite block signatures prove the theorem. Uniformity follows from the ESS bound depending only on h-1 and rank. A deliberately loose count bound: N^N * exp(N*(6N)^(3N)*(d*N+1)), using at most N blocks; not a height bound.

Application to Sun for all k>=1: cancel identical prime powers from both sides by multiplicativity; let S be exactly the primes at which v_p(n)!=v_p(m), including exponents zero on one side. For each p in S put A_p=k(v_p(n)+1), B_p=k(v_p(m)+1). The local geometric formulas give precisely the displayed product equality (the denominators 1-p^(-k) cancel). Thus for each fixed S there are finitely many reduced collision exponent pairs, even allowing k to vary, because the resulting A,B are finite and k divides their positive entries. For fixed finite allowed prime support T, use its finitely many nonempty subsets S. In particular there exists a finite threshold K(T) beyond which all k>=K(T) have no collision among T-smooth inputs. Also there is a finite bound on exponents of reduced collisions for fixed T; unchanged common factors may be arbitrarily large and must not be counted as new reduced collisions.
Important: no effective exponent/height bound or explicit K(T) has been derived. No uniform bound on the union of primes in a collision. The result does not imply Sun, nor contradict k=1 collisions. Example F_1(6)=F_1(28)=2 has a reduced vector on S={2,3,7}. A finite nonzero set is allowed. Avoid assuming full expansion is nondegenerate for d>=3; minimal block partition is essential.

## 5. External literature and limitations

Primary theorem checked in the arXiv full-text HTML: Evertse, Schlickewei, Schmidt, Linear equations in variables which lie in a multiplicative group, Ann. Math. 155 (2002) 807–836, Theorem 1.1 (rendered 0.1 in arXiv HTML), https://annals.math.princeton.edu/2002/155-3/p04 ; https://arxiv.org/abs/math/0409604 ; DOI 10.2307/3062133. For n variables and rank r, count <= exp((6n)^(3n)*(r+1)). Apply with K algebraic closure of Q. This is a published theorem, not ours and not a Lean axiom.
Bajpai–Bennett, Effective S-unit equations beyond three terms: Newman's Conjecture, Acta Arith. 214 (2024), 421–458, https://arxiv.org/abs/2308.05162 ; DOI 10.4064/aa230725-14-9, treats five-term equations in the stated small S regime; our two-prime equation has SIX terms, so cannot directly invoke it for effective heights. Need a special matching or reduction argument and full hypothesis check.

## 6. Computation and next tasks

Next: independent proof audit, especially signature injectivity, then determine whether special six-term structure allows effective bounds (Baker/p-adic logarithms, matching at places, Thue-Mahler/Pell). Revisit exact signed conditions and external valuations/cyclotomic factors for an actual uniform noncollision argument. Formalize useful elementary results separately when ready; do not add ESS as custom axiom. No terminal task yet. Preserve 72 checkpoint.