> AI-assisted historical research draft. Not independently audited or Lean-verified. Some operational lines omitted. Conditional claims require checking their dependencies.

# Arbitrary two-prime transfer equivalence and a multi-prime obstruction — 2026-11-30


## 1. Reduced-fraction identity

For prime p, integers k>=1, a>=0, r>=1, write A=a+1, d=gcd(A,r), x=p^(kd), i=A/d, j=r/d. Let G(x,l)=(x^l-1)/(x-1)=1+x+...+x^(l-1) for l>=1.
The local multiplicative increase is
  F_k(p^(a+r))/F_k(p^a) = 1 + (1-p^(-kr))/(p^(kA)-1).
The fraction after the 1 is, in lowest terms,
  G(x,j) / [x^j G(x,i)].
Proof: gcd(p^(kr)-1,p^(kA)-1)=p^(kd)-1, by Euclidean algorithm on exponents; numerator coprime to p^(kr). Thus dividing numerator and denominator of (p^(kr)-1)/(p^(kr)(p^(kA)-1)) by p^(kd)-1 gives exactly the displayed fraction. Also G(x,i+j)=G(x,j)+x^j G(x,i). Consequently the entire ratio is G(x,i+j)/[x^j G(x,i)] in lowest terms (adding an integer preserves reducedness). No missing factors, all variables positive.

## 2. Complete two-prime transfer classification (all k>=1)

Let distinct primes p,q, a,b>=0, r,s>=1. Use A=a+1, B=b+1, d=gcd(A,r), e=gcd(B,s), x=p^(kd), y=q^(ke), i=A/d, j=r/d, h=B/e, l=s/e. Equality F_k(p^(a+r)q^b)=F_k(p^aq^(b+s)) is equivalent to equality of local ratios, by multiplicativity and positivity. By reduced-fraction uniqueness applied to the increment after 1:
  G(x,j)=G(y,l),                  (I)
  x^j G(x,i)=y^l G(y,h).          (II)
Adding I and II and using geometric block identity gives
  G(x,i+j)=G(y,h+l).              (III)
Conversely I and III imply II, so this pair of repunit equalities is exact, even without any external theorem.
Theorem 1.3 of Bo He and Alain Togbe (2008), Indagationes Mathematicae 19(1), 65–72, DOI 10.1016/S0019-3577(08)80015-8, says for fixed distinct integer bases >1 there is at most one solution to G(x,u)=G(y,v) with u,v>1. Publisher abstract explicitly states scope, also see Ryan 2009 Theorem 1.5. Since x,y are distinct prime powers, if j>1 then l>1 (G(z,1)=1, G(z,t)>1 for t>1). I and III would then be distinct solutions with both lengths >1, a contradiction. Symmetric if l>1. Thus j=l=1, i.e.
  r | (a+1) and s | (b+1).
Now put X=p^(kr), Y=q^(ks), M=(a+1)/r+1, N=(b+1)/s+1.
III is exactly G(X,M)=G(Y,N). Both lengths >=2; neither is 2: if M=2 then X=Y G(Y,N-1), so q|X, contradicting distinct primes. Similarly N=2. Equal lengths impossible by strict monotonicity in base. Conversely, if r|A,s|B and G(X,M)=G(Y,N), subtract 1 to obtain X G(X,M-1)=Y G(Y,N-1); the original increment fractions are reciprocals of these equal integers, proving the original collision. Thus:
  collision iff r|A, s|B, and G(p^(kr), A/r+1)=G(q^(ks), B/s+1).
This is an unconditional exact classification using a published theorem, not a proof of nonexistence of all solutions. It works with exponent zero on either lower input as well (length 2 impossible).

For any FIXED k>=2, two-prime injectivity for arbitrary primes and exponents (including equal common coprime factors) is EQUIVALENT to nonexistence of Goormaghtigh solutions in distinct bases p^(kr),q^(ks) and lengths M,N>=3. Reverse construction: from such a solution choose a=r(M-1)-1, b=s(N-1)-1 (>=0); then n=p^(a+r)q^b and m=p^a q^(b+s) are distinct and collide. For k=2 this is the distinct-prime-power-square-base subproblem of Goormaghtigh. Full Goormaghtigh conjecture would imply all two-prime exclusions for k>=2 (known solutions have smaller base 2, never a kth power), NOT general Sun for >=3 changed primes.

## 3. Unconditional consequences independent of the prime bound

- Every two-prime transfer with r not dividing a+1 or s not dividing b+1 is impossible, all k>=1. Also gcd(a,a+r)=gcd(a,r)=1 and gcd(b,b+s)=1, since r|a+1 and s|b+1. Hence if two distinct positive integers are both perfect t-th powers for some fixed integer t>=2, and differ in at most two prime exponents, they cannot collide for any k>=2 (monotonicity handles one changed prime or comparable exponents; any changed prime on opposite sides has both exponents divisible by t, violating gcd=1).
- If max(p^(kr),q^(ks))<=100000, all two-prime transfers excluded for k>=2 by Bennett–Garbuz–Marten 2020 Theorem 3, not just adjacent. This is a bound on the effective bases, not on p,q alone. The previous exact certificate remains stronger for arbitrary r,s and p,q<=313.
- Consecutive lengths impossible for coprime kth-power bases, k>=2: WLOG X<Y, M=N+1. Modulo Y-X, G(X,M)=G(Y,N) implies Y-X divides X^N. gcd(X,Y-X)=1, so Y-X=1, impossible for two positive kth powers >1. This is elementary and extends beyond the numerical length limits of the general arbitrary-base theorem. More generally Y-X divides G(X,M-N), by subtracting repunit sums modulo Y-X and canceling X^N. This latter property is classical; see Shorey 1984 proof of Theorem 3 and Bennett et al. section 4.
- By Le's result for length 3 and coprime bases (see Ryan 2009 p.1303 and Le 2001 publisher abstract), the only coprime length-3 nontrivial solution is bases 2,5. Thus M,N>=4 for k>=2. This last consequence uses published result, not a Lean proof. Separately the elementary consecutive-length exclusion does not depend on Le.
- Existing adjacent modular/gap conditions apply with effective bases X,Y. Do not conflate prime bounds with effective-base bounds, or count these consequences as independently novel.

## 4. A genuinely multi-prime elementary exclusion (any number of changed primes)

Let k>=2, n,m positive distinct. For each changed prime p let a_p=min(v_p(n),v_p(m)), r_p=|v_p(n)-v_p(m)|>0. Define disjoint sign sets I={p:v_p(n)>v_p(m)}, J={p:v_p(m)>v_p(n)}. Identical prime powers cancel. A collision is equivalent to product of local increase ratios over I equal to the product over J; if either set is empty, strict increase excludes it.
Assume every changed prime satisfies
  a_p+1 | r_p,
equivalently the smaller exponent plus one divides the larger exponent plus one. Then NO collision can occur.
Proof: let d_p=a_p+1, t_p=r_p/d_p>=1, x_p=p^(k d_p). The local increase equals
  G(x_p,t_p+1)/x_p^t_p = sum_{j=0}^{t_p} p^(-k d_p j).
Its reduced denominator is a power of p, and it exceeds 1. It is at most F_k(p^r_p) (the displayed exponents d_p j are a subset of 0..r_p). Thus each sign-side product lies strictly between 1 and 2: by multiplicativity it is at most F_k(product_{p in side} p^r_p)<2 for k>=2. Its reduced denominator has prime factors only in its own sign set. Since I,J are disjoint, equal rationals would have a common reduced denominator dividing two coprime integers, hence denominator 1, impossible in (1,2).
This theorem covers arbitrary prime sets, arbitrary exponents and all k>=2, including cases with nonunitary gcd (a_p>0), and is not implied merely by absence of small input denominators. Example exponent pattern n=2^5*3^3*5^2, m=2^2*3*5^5 (changed lower lengths 3,2,3, increments 3,2,3) excluded. Both sides may contain arbitrarily many changed primes. No claim it covers all collisions; two-prime classification instead forces the reverse divisibilities r_p|a_p+1. It proves every collision must contain at least one changed prime with a_p+1 not dividing r_p.
Variant: if one sign side consists of a single prime p and every changed prime on the other side satisfies a_q+1|r_q, no collision is possible, regardless of p's exponents. Indeed the reduced denominator of the p-side local ratio is divisible by p^(kr_p) by section 1, while the opposite denominator has no p factor. No range bound needed for this variant. This can handle some >=3-prime cases when the main criterion fails.

## 5. Prior art correction and effectiveness

He–Togbe DOI https://doi.org/10.1016/S0019-3577(08)80015-8 ; publisher https://www.sciencedirect.com/science/article/pii/S0019357708800158 abstract checked; direct full-text fetch 403. Exact theorem also reproduced in Ryan.
Balasubramanian–Shorey, Math. Scand. 46 (1980),177–182, https://doi.org/10.7146/math.scand.a-11861 ; https://www.mscand.dk/article/download/11861/9877 . Theorem 1 p.177 text and screenshot checked: effective bounds for a G(x,m)=b G(y,n) with all prime factors of a,b,x,y bounded, gcd(a,b)=1 and a(y-1)!=b(x-1), m,n>1. Apply a=b=1 and x,y distinct p^(kr),q^(ks), supported on fixed prime pair. Therefore EFFECTIVE two-prime finiteness already follows from 1980 theorem + arbitrary transfer reduction. Our recent explicit LTE/Matveev certificate for 2,080 prime pairs remains a concrete reproducible result, but the abstract effective-finiteness statement is not to be claimed novel.
Bennett–Garbuz–Marten https://personal.math.ubc.ca/~bennett/BeGaMa-PMD-2020.pdf Theorem 3 and Prop 2.5 checked visually (pp.2,6). Their theorem addresses effective bases <=1e5; our p,q<=313 result has unbounded effective bases. Further restrictions on multiplicative orders in Prop 2.5 and Cor 2.6 are promising for the square prime-power base subproblem.
Le, Exceptional Solutions of Goormaghtigh's Equation, 2001, https://zkxb.jsu.edu.cn/EN/Y2001/V22/I1/29 (publisher abstract checked: exceptional solutions require noncoprime bases); Ryan 2009 p.1303 states coprime length-3 consequence. Shorey 1984 https://hrj.episciences.org/100/pdf p.1 visual check confirms 1980 theorem; proof of Theorem 3 uses gap divisibility.

## 6. Actual local sanity checks

Executed in assistant container: 64,512 exact Fraction checks over p<q from {2,3,5,7,11,13,17,19}, k=1..4, a,b=0..5,r,s=1..4. Verified reduced numerator and denominator, collision iff increment equality iff simultaneous I and III. Exactly one match: (p,q,k,a,b,r,s)=(2,5,1,3,1,1,1), classical F_1(80)=F_1(200), correctly mapped to bases (2,5), lengths (5,3). No k>=2 match. These are sanity checks, not proof of the classification.
Executed 27,216 exact multi-prime sanity checks: support {2,3,5,7}, k=2,3,4, lower lengths 1..3 independently, multipliers 1..2 independently, 7 sign partitions up to orientation. Verified both side products in (1,2), reduced denominators coprime, no equality. Not the proof of the general theorem.

## 7. Next research

Focus two-prime problem on square prime-power base Goormaghtigh, not general six-term equations. Exploit simultaneous p-adic order restrictions, exact valuations of G(X,M)-1=G(Y,N)-1, perfect power gaps, and classical small-length results. Need uniform-in-primes nonexistence, not another arbitrary prime-range increase. For global >=3 support, use local reduced numerator/denominator formula to analyze constrained factor cancellation; aim to show some nontrivial sign-side denominator survives, or construct a counterexample. The all-simple and singleton-side criteria do not resolve arbitrary multi-prime supports. Preserve verified Lean source and 72 count.
