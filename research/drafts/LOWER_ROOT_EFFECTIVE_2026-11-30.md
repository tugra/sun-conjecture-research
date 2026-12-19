> AI-assisted historical research draft. Not independently audited or Lean-verified. Some operational lines omitted. Conditional claims require checking their dependencies.

# Effective bounded-minimum-root three-prime collisions and arbitrary-support increment bounds — 2026-11-30


## 1. Definitions and known obstruction

For a changed prime p, let A=min(v_p(n),v_p(m))+1>=1 and r=|v_p(n)-v_p(m)|>=1. Its lower root is P=p^A, lower effective base X=P^k.
Write
  rho(k,p,A,r)=(1-p^(-k(A+r)))/(1-p^(-kA))
               =1+(1-p^(-kr))/(p^(kA)-1),
  L(k,p,A)=p^(kA)/(p^(kA)-1).
As r grows, rho strictly increases to L and is always less than L.
For any two distinct primes p,q the two limits are different, by unique factorization and strict monotonicity of X/(X-1).

## 2. Computable positive gap for two fixed lower roots

Fix k>=2, distinct p,q, positive A,B. There is an effectively computable rational g>0 such that whenever
  rho(k,p,A,r)>rho(k,q,B,s),
the difference is at least g, simultaneously for all r,s>=1. If no such pair can occur, the algorithm may return an empty branch.

Proof. Write U=L(p,A), V=L(q,B), T_r=rho(p,A,r), W_s=rho(q,B,s), suppress k.
The admissible W_s must satisfy W_s<U, because T_r<U. If V<U, their common upper bound W=V<U. If V>U, W_s increases to V and reaches/exceeds U after finitely many steps; if there are eligible terms, take W to be the last term strictly below U. Otherwise no eligible pair. Equality V=U is impossible for distinct primes.
Put g0=(U-W)/2>0. Choose r0 such that T_r>=U-g0 for all r>=r0; this is effective because T_r increases to U. Then T_r-W_s>=g0 for all eligible pairs with r>=r0.
For the finitely many r<r0, compare T_r with V. Equality is impossible by section 1. If V<T_r, the difference is at least T_r-V. If V>T_r, enumerate W_s until the first W_s>=T_r; the last strictly smaller one, if any, gives a positive minimum gap. If no smaller one, that r has no eligible pair. Take the minimum of g0 and these finitely many positive rational gaps.
All operations exact; no lower bound on a general logarithmic form needed. It is essential to exclude equality with a limit; positivity alone does not give uniform positive separation between sequences. This does not claim there are no finite exact equalities of the two sequences.

## 3. Remove the fixed singleton increment in all three-change collisions

Orient the three changed primes as
  rho(k,p,A,r)=rho(k,q,B,s)rho(k,z,C,t),
with distinct p,q,z. Fix only k,p,A. All remaining parameters q,B,z,C and the three increments r,s,t (seven integer variables in total) are unrestricted.

Let T0=rho(k,p,A,1)>1, U=L(k,p,A).
Relabel the opposing factors so rho(q,B,s)>=sqrt(T0), possible because their product is >=T0. Thus L(q,B)>sqrt(T0), and
  q^(kB)<1+1/(sqrt(T0)-1)<1+(T0+1)/(T0-1).
The upper rational bound yields finitely many (q,B).
For each use section 2 to obtain g>0 for the positive difference. In a collision this difference is strictly positive, and
  rho(z,C,t)-1 = [rho(p,A,r)-rho(q,B,s)]/rho(q,B,s)
                  > g/U.
Since rho(z,C,t)-1<1/(z^(kC)-1), obtain
  z^(kC)<1+U/g.
This yields finitely many (z,C), independently of r,s,t.

Now use the p-adic valuation of the exact ratio equation. Each rho(k,q,B,s) has p-valuation
  v_p(q^(k(B+s))-1)-v_p(q^(kB)-1) for q!=p.
Since v_p(rho(k,p,A,r))=-kr, we have
  kr = v_p(q^(kB)-1)+v_p(z^(kC)-1)
       -v_p(q^(k(B+s))-1)-v_p(z^(k(C+t))-1)
     <= v_p(q^(kB)-1)+v_p(z^(kC)-1).
Therefore r has an explicit finite cap, depending only on fixed lower bases. For each r, fix target T=rho(k,p,A,r). If L(q,B)L(z,C)<=T, impossible. Otherwise choose h with rho(q,B,h)rho(z,C,h)>T by monotone convergence. Any collision has s<h or t<h; enumerate each of the two finite branches. Given one exponent, uniquely invert the other using
  z^(-kt)=1-(T/rho(q,B,s)-1)(z^(kC)-1),
checking that the positive rational on the right is a reciprocal pure z-power with positive exponent divisible by k. Exact check, no missed solutions. This proves an effective enumeration of all three-change collisions for each fixed singleton lower root, without fixing its increment. It strictly strengthens EXCEPTIONAL_LIFTS_AND_THREE_PRIME_2026-11-30.md. No claim of uniform bound on the free singleton lower root itself.

## 4. Effective finite certificate for bounded minimum changed lower root, ALL k

Define
  dmin(n,m)=min { p^(min(v_p(n),v_p(m))+1) : v_p(n)!=v_p(m) }.
For exactly three changed primes, orient singleton p as in section 3. If p^A<=D, then p^(kA)<=D^k. Otherwise one opposing root, say q^B, is <=D. Since its increment satisfies s>=1 and q>=2,
  rho(q,B,s)-1 >= (1-2^(-k))/(D^k-1).
The singleton increment exceeds it and is strictly less than 1/(p^(kA)-1). Thus
  p^(kA)<1+(D^k-1)/(1-2^(-k)).
The same strict bound covers p^A<=D. Consequently all singleton lower roots are effectively bounded for each k=2,...,D. Further skip roots p^A<k by the same verified divisor lemma. Apply section 3 to every remaining singleton and retain only solutions with dmin<=D. This exhausts ALL three-change candidates, including shared prime powers, with no bounds on the other primes or any of the three increments; equal common prime-power factors cancel by multiplicativity. The number of reduced collisions is finite and effectively determined for every finite D.

### Actual computation
Assistant container Python standard library, exact integer/Fraction only:
  D 250 singleton lower cases, base pair branches, positive p-adic cap, tested r: 6877 264155 16227 6888
  hits 0 []
  elapsed 5.206
  CERTIFICATE PASSED: three changed primes, min changed lower root <= D, all k>=2

Result: every hypothetical Sun collision with exactly three changed primes satisfies dmin>250 for all k>=2. No assertion for four or more changes, or unrestricted dmin. (For <=2 changed primes, the earlier separate results apply.)

## 5. General effective increment bound for ANY finite changed support when all lower roots fixed

Let S be the nonempty changed-prime set, |S|=d, and fix every lower length A_p>=1, with k>=2. The sign sets I,J are disjoint; equality of products of local ratios is necessary and sufficient.
For p in I, take v_p:
  kr_p = sum_{q in I, q!=p} [v_p(q^(k(A_q+r_q))-1)-v_p(q^(kA_q)-1)]
          -sum_{q in J} [v_p(q^(k(A_q+r_q))-1)-v_p(q^(kA_q)-1)].
For p in J exchange I,J. Discard negative terms; for each other q retain at most one valuation v_p(q^L-1), with L=k(A_q+r_q) on same sign or L=kA_q on opposite sign.
Define c(p,q)=v_p(q^(p-1)-1) for p odd and c(2,q)=v_2(q^2-1) for p=2. Standard multiplicative order/LTE yields v_p(q^L-1)<=c(p,q)+v_p(L) for every L>=1, including odd L at p=2. No normal-lift assumption.
Let H=max_p r_p, A*=max A_p, and choose a prime p attaining H. Since p^v_p(L)<=L<=k(A*+H),
  2^(kH) <= p^(kH)
           <= (product_{q!=p} p^c(p,q)) [k(A*+H)]^(d-1).
Set C=max_{p in S} product_{q!=p} p^c(p,q), a positive computable integer. Then
  2^(kH) <= C [k(A*+H)]^(d-1).                  (*)
For H>=2(d-1), ratio 2^(kH)/(A*+H)^(d-1) strictly increases: for successive integer H, the quotient of ratios is
  2^k(1-1/(A*+H+1))^(d-1)
    >=2^k(1-(d-1)/(A*+H+1))>1
by Bernoulli and k>=2 (d=1 also trivial).

## 6. Next research and user workflow



## 7. Combined corollary: at most three changed primes, minimum root <=250
