> Archived AI-generated research draft. Not independently reviewed or Lean-verified. Claims are provisional and may depend on unverified earlier reductions. Operational/provenance lines were omitted; this is not a certified proof.

# Exact finite-valuation CRT feasibility and local approximation obstruction — 2026-11-30


## 1. Transfer and exact valuation notation

Fix distinct primes S, k even, positive increments r_q, signs epsilon_q in {-1,1}, and free positive lower lengths A_q. The two exponents at q are A_q-1,A_q+r_q-1, ordered by epsilon_q. Define
  rho_q=(q^(k(A_q+r_q))-1)/(q^(kr_q)(q^(k A_q)-1)),
  R(A)=prod_q rho_q^epsilon_q=F_k(n)/F_k(m).
Equal unchanged prime powers can be ignored. For receiving prime ell!=q let t=ord_ell(q^k) if ell odd, t=1 at ell=2 (then q is odd), c=v_ell(q^(kt)-1). LTE gives
  v_ell(q^(k L)-1) = 0 if t does not divide L,
                     c+v_ell(L) if t divides L.
At 2 this is the even-k LTE formula, since q^k=1 mod 8. In particular t coprime to ell. For ell=q, v_q(rho_q)=-kr_q and unit part (q^(k(A+r))-1)/(q^(kA)-1) tends q-adically to 1 with A. All additive c values retained (including exceptional lifts); for the valuation difference at 2, the c constant cancels.

## 2. Exact finite-prime valuation feasibility algorithm, arbitrary d

Fix any finite receiver set T containing S, and k,r,epsilon as above. For each donor q let
  M_q=lcm_{ell in T, ell!=q}(t_{ell,q}, ell^(v_ell(r_q)+1)).
An empty lcm equals 1. Enumerate residues A modulo M_q; lengths themselves remain unbounded.

For a receiver ell!=q, put e=v_ell(M_q)>v_ell(r_q). The residue fixes whether t divides each length A,A+r. If a length is nonzero modulo ell^e its ell-valuation is fixed; if zero it can be ANY integer >=e. At most one length has the latter property since ell^e does not divide r_q. Thus the difference of binomial valuations on each residue class is exactly a closed integer interval, possibly a singleton or unbounded on one side. Order misses simply contribute zero; no assumed ordinary-lift restriction. The intervals for distinct receivers are independent: for any chosen finite tail valuation w>=e, impose A or A+r congruent to ell^w mod ell^(w+1) as appropriate; this is compatible with the original residue mod M_q and with other receivers by generalized CRT. Choose A large and positive. This proves that the full vector of differences for each donor is exactly a finite union of Cartesian products of integer intervals (boxes).

For ell=q use zero contribution in the box; transfer equation target is k epsilon_ell r_ell for ell in S, 0 otherwise. Multiply boxes by donor sign. Across donors choose one box per donor. Coordinatewise interval addition is exact, since all variables are independent except for constraints already included by residue selection. A target integer vector is achievable if and only if it lies in at least one Minkowski sum of selected boxes. Finite enumeration (including potentially large M_q) proves decidability of all selected valuation equations with *unbounded* lower lengths, not full rational equality. Duplicate boxes can be collapsed; if filtering extra length restrictions the filter must be applied before deduplication. Optional code regular=True excludes lengths divisible by other primes in S, not a restriction on c; not used in reported experiments. No proof that this approach is fast for arbitrary T. For d=1 or any signs it still decides finite equations, which may be inconsistent.

Code experiments/valuation_crt.py, commit 1e462744fe7efb6a191b60e1c944f82820c4ba4f; local git hash-object and fetched identical blob 0d02fb9d397d763523b392f0052fcc3a3a96eeb7; SHA256 94b9ed3a146ddad064962dea8c149e818b638ad49eb0e944913512a06b13e5c9. Actual Python 3.13.5 stdlib runs: all 35 odd-prime triples from (3,5,7,11,13,17,19), k=2, r=(1,1,1), all 3 singleton sign orientations. T=S union {2,3}: 105/105 feasible, 0 excluded, 683 DFS nodes, 1.101s. T=S union {2,3,5,7}: 105/105 feasible, 0 excluded, 1074 DFS nodes, cumulative 16.223s. Finite p-adic feasibility, NOT 105 rational collisions. No arbitrary exponent limit. This is a negative result about effectiveness of these specific finite valuation tests; it does not imply all triples pass all possible T. Feasibility follows from exact CRT box proof, not a guessed finite sample. Full adjacent-three-prime case remains unresolved.

## 3. Local approximation theorem for >=4 changed primes

Theorem. Let S be any fixed set of d>=4 distinct primes, k even>=2, fixed positive r_q and any fixed signs epsilon_q. For any finite receiving prime set T (need not contain S), any positive rational target Z and any positive precision integers s_ell for ell in T, there exist independent arithmetic progressions of positive lower lengths A_q, each arbitrarily far out, such that ALL choices in these progressions satisfy
  v_ell(R(A)/Z - 1) >= s_ell  for every ell in T.
When R/Z=1 the valuation is conventionally +infinity. Equivalently R(A) and Z have equal ell-valuations and equal normalized unit residues modulo ell^s. No ordinary-lift or length-divisibility assumptions. In fact each ell can have a different nonzero rational local target, by using its own valuation and unit below; the tested program uses a common positive target. For Z=1, if both signs occur, there exist noncolliding pairs on either real side of R=1 satisfying all the local tests, with all lengths as large as desired. The construction below proves the stated result, not merely existence of a local limit.

### 3a. Balance all finite valuations
Assign auxiliary signs tau_q, at least two + and two - (possible d>=4). For each q choose a designated length L_q: upper A_q+r_q if epsilon_q=tau_q, otherwise lower A_q. The other length is L'_q=L_q +/- r_q. Let D_q=lcm of all t_{ell,q} for ell in T, ell!=q. Require L_q a multiple of D_q. For each such receiver choose w_{ell,q}=v_ell(L_q) at least
  max(v_ell(D_q), v_ell(r_q)+s_ell).
These lower bounds are finite and ensure w>v_ell(r). Then v_ell(L'_q)=v_ell(r_q), and t divides L'_q iff t divides r_q. By LTE set
  v0_{ell,q} = c_{ell,q}+v_ell(r_q) if t divides r_q, else 0.
The contribution to v_ell(R) from this q!=ell is exactly
  tau_q (c_{ell,q}+w_{ell,q}-v0_{ell,q}).
The self contribution if ell in S is -k epsilon_ell r_ell. At every receiving ell, even after excluding the self donor, there is at least one tau=+ and one tau=- donor. Start all w at their lower bounds. If the total valuation is too small increase one positive donor's w by the deficit; if too large increase a negative donor's w by the excess. Thus v_ell(R)=v_ell(Z) exactly. These choices are independent by receiver. No restriction on magnitude of prescribed valuations, including negative targets. This already proves all finite valuation tests alone are incapable of excluding an entire fixed transfer pattern when d>=4.

### 3b. Independently tune normalized units
Fix q!=ell and write t,c,w,s for the chosen order, lift, valuation and precision. Require L_q multiple of D_q and
  L_q = ell^w u mod ell^(w+s), u a unit mod ell^s.
Every unit u is possible by generalized CRT because w>=v_ell(D_q). For two such L1,L2, both multiples of t, LTE yields
  v_ell( (q^(k L1)-1)/ell^(c+w) - (q^(k L2)-1)/ell^(c+w) )
     = v_ell(L1-L2)-w,
when distinct L1,L2 (negative difference harmless by swapping). Hence the normalized high binomial unit modulo ell^s is a well-defined injective function of u modulo ell^s. It maps units to units and domain/codomain have the same cardinality, hence is bijective.

The other binomial satisfies
  q^(k L'_q)-1 = q^(+/-k r_q) q^(k L_q)-1
             = q^(+/-k r_q)-1 mod ell^(c+w)
in ell-adic units; if the exponent sign is negative, the constant rational has denominator a unit (q!=ell). Its valuation is exactly v0 above. Since c+w>=v0+s, the normalized unit of the other binomial modulo ell^s is FIXED, independently of u. The remaining q^(-kr_q) factor is a fixed unit. Thus the signed local ratio's normalized unit varies bijectively over all units mod ell^s as u varies (multiplication by a fixed unit and possibly inversion). This is valid also for ell=2 because k is even and LTE for the even q-power base applies. At ell=q the unit part tends to 1 and equals 1 mod ell^s for A large enough.

At each receiver ell, set arbitrary unit parameters u=1 for all but one q!=ell; choose the last one's u to make the product unit exactly the normalized unit of Z. This is possible by the bijection and independently for each receiver. There are at least three nonself donors, so a tunable donor exists. No effect on the already fixed valuations.

### 3c. Assemble the exponents and ensure noncollision
For every donor q solve
  L_q = 0 mod D_q,
  L_q = ell^w_(ell,q) u_(ell,q) mod ell^(w_(ell,q)+s_ell)
       for all ell!=q in T.
Generalized CRT is applicable: distinct prime powers are coprime, and each congruence is compatible with the part of D_q at that prime because w>=v_ell(D_q). This yields one progression L_q modulo a positive integer. Translate to A_q by subtracting r_q for upper-designation, or keeping L_q for lower. Choose positive representatives large enough that each A_q>=max(s_ell) and all lengths positive. Every later term in each independent progression keeps the valuation and unit constraints; no coupling between donors remains. Then R/Z is an ell-unit congruent to 1 mod ell^s at every selected ell.

For Z=1 choose any q0 with epsilon=+. Hold its lower length fixed at a sufficiently large progression value, let other lengths independently grow along their progressions. For fixed r, rho_q>1 and rho_q->1 in the real absolute value as A_q->infinity. Thus R tends to rho_q0>1; finite sufficiently large choices give R>1. Likewise fix a negative donor to get R<1. The minimum of all lengths can be made arbitrarily large before this selection. This proves existence of genuine noncollisions on either side, not only candidates possibly equal to 1. All-positive or all-negative signs are automatically noncolliding by strict positivity/monotonicity.

Consequence: even arbitrarily high precision at any **fixed finite** set of primes cannot by itself refute all candidate pairs on a fixed transfer pattern with d>=4. This is NOT a claim that any finite modular proof strategy is impossible. Moduli depending on A, global denominator/numerator bounds, adaptive tests, and exact equality remain available. The obstruction also does not cover d=2,3 because deleting one receiver may leave only one sign of unbounded valuation contribution. It gives a precise methodological reason why expanding a fixed list of congruences is not sufficient for full Sun. This is an elementary CRT construction, analogous in spirit to weak approximation but with all rational values constrained to this specific transfer family. Preliminary public search (general abundancy and p-adic weak approximation terms) did not identify the exact theorem; not a comprehensive novelty audit.

## 4. Constructive code and actual results

experiments/local_approximation.py, commit 9d49e46eaf4ff96ff8ed465e3e4b9f9347ee4043, fetched blob equals local git hash-object 1be143cc87014298113b5d64d9b10c17857c793f; SHA256 fa3f02f1100bc80dfc6d607cf27542150e097efa0db433221539a2d1d36378c8. Uses exact generalized CRT and modular exponentiation. Unit bijection is used by finite enumeration of u, not efficient Hensel lifting. The independent verification function computes actual binomial valuations via successive modular powers, not the asserted LTE formula, and unit residues by modular powers modulo ell^(valuation+s). No need to expand astronomically large integers.

Actual stdout: R={2:3,3:2,5:2,7:2,11:1,13:1} (prime:precision). Example S=(2,3,5,7), k=2, r=(1,1,1,1), signs=(+,+,-,-):
 A=(445046794141949,249003128774399,464896702334904839,56279062124999)
 periods=(402665374361250,188536508160000,235278432128900160,41409225000000).
81 additional constructions on S=(2,3,5,7),(3,5,7,11),(2,5,7,11,13), k=2,4,6; r=(1,2,3,4[,5]); three sign patterns, target 1,17/6,45/77; minimum length>=1000. Total 82 construction cases, each verifies all six selected primes twice (original exponents and A+3*periods): 984 independent exact modular checks, all passed. No claimed rational equality.


## 5. Research decision

