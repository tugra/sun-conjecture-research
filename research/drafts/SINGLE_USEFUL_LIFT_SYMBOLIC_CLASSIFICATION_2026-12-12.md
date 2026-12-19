> Archived AI-generated research draft. Not independently reviewed or Lean-verified. Claims are provisional and may depend on unverified earlier reductions. Operational/provenance lines were omitted; this is not a certified proof.

# Single useful high edge: symbolic classification and complete exclusion when 2 is in S


## Statement
In the inherited fixed three changed prime support S, even K,N<=10 globally high-high, above H_core(S) we have K=2, total cost<=6 and each donor pair cost<=4. Suppose exactly one useful high edge q->t exists, with lambda=v_t(q^(t-1)-1)>=2 (t odd). Name the third base z. Then a remaining large-height candidate requires ALL of:
- 2 not in S.
- D_q=D_z=2 and D_t=lambda or lambda-1, positive and divisible by4. Thus lambda>=4 and lambda=0 or1 mod4.
- Signs (+,-,-) in order (q,t,z) up to reversal.
- At q the lower endpoint has v2=2,u=z and upper is neutral; at z lower v2=2,u=q and upper neutral; both t endpoints neutral.
- ord_z(q)=ord_q(z)=4. The useful order ord_t(q) is one of 4,z,2z,4z.
Consequently every fixed S containing 2 with at most one useful high edge has effective exponent height, without a bound on Q or lambda. Every fixed all-odd S with a sole useful edge violating any listed necessary condition also has effective height. Effective height is not collision exclusion below the inherited cap.

## Symbolic enumeration
The eight cost<=4 types are (v,a,c)=(1,0,0),(2,0,2),(3,0,2),(4,0,3),(5,0,4),(1,1,2),(2,1,3),(1,2,4), where u=1 or r^a. For a donor pair label its odd core prime by either actual odd receiver or by one of two arbitrary dummy primes. Two dummies suffice because each of the two endpoints contains at most one odd active prime. A dummy can also represent the donor base if present among active order factors. Do not impose numerical relations on dummy primes or between labels of different donors. This relaxes the true profiles.

For each odd receiver use a COMMON order on both endpoints. Possible orders hitting some endpoint are 1,2,4,8,16,32; r,2r,4r,r^2,2r^2, where r is a core label distinct from the receiver; other orders hit neither. For the special q->t edge we require unequal hit flags; if both flags agree, replacing the high lambda by1 preserves differences and the inherited ordinary-lift obstruction applies. Other high but non-useful edges have unchanged differences under that replacement. For every other odd edge normalize lift to1 for differences (including order<=2). Exact difference for q->t is (h_U-h_L)*lambda + h_U*v_t(u_U)-h_L*v_t(u_L), with h the hit flags. At receiver2 use v_U-v_L. For order1 and2 the hit flags are both true and the additive constant cancels. For other edges use the same formula with lambda=1. Orders that never hit yield zero.

Enumerate pairs preserving (cost, outgoing affine vector, dyadic modulus/residue, both endpoint structures); union all common order possibilities giving the same fields. No odd-core congruence or other cross-receiver order compatibility assumed. Exact necessary D congruence is 0 mod 2^(v+1) when v_L=v_U=v, or 2^min(v_L,v_U) mod 2^(min(v_L,v_U)+1) otherwise.

For each sign vector and pair triple of total cost<=6, rows at q,z are constant integers. Require positive D and respective dyadic congruences. The t row is A*lambda+B with A in {-1,+1}; for A=+1 all congruence classes have arbitrarily large positive representatives, for A=-1 positivity imposes a finite range 2<=lambda<B. Check exactly that range. No finite lambda cutoff in positive branch. No integer overflow in Python.

Actual source experiments/single_useful_lift.py commit 44a01f9406c8a5b32bfccd7960621605e95ecc56, blob a75da134c1c5764962f30bdb3e8fafa1456fc25b, matches local executed git hash-object. Actual counts:
- all odd: donor lists 200,403,403; 2 surviving pair triples, 2 grouped classes.
- q=2: lists 200,118,118; 14 survivors, 4 grouped classes.
- z=2: lists 52,118,403; 14 survivors, 4 grouped classes.
All survivors satisfy signs (+,-,-), D_q=D_z=2, A=1, B in {-1,0}, modulus4 residue0 at t. Assertions check every stored common-order tuple for the claimed all-odd structural/order restrictions and the following small-base restrictions. Thirty survivors are relaxed profiles, NOT actual collisions; grouped counts are not additional profiles.

## Eliminating all supports containing 2
If q=2 and its lower odd core is trivial, every surviving useful order is 4 or8. Hence t divides 2^8-1=3*5*17, all factors simple. Since actual order divides t-1, LTE gives lambda=v_t(2^d-1), so no high lift. In the nontrivial-core branch q lower has v2=2,u=z and ord_z(2)=4, forcing z=5 (odd divisor of 2^2+1). The useful order divides20 and exceeds2, and t!=5. Factor 2^20-1=3*5^2*11*31*41; every eligible t is simple. Again no useful high lift.

If z=2, every surviving ord_q(2) is 4 or8 (checked for all stored common order choices), so q=5 or17. The high order ord_t(q) is 4 or8. Factor q^8-1; for q=5 it is 2^5*3*13*313, for q=17 it is 2^7*3^2*5*29*41761. Every odd factor of order>2 has exponent1 (the only repeated odd factor is 3, whose order divides2). Hence no useful high lift. All factorizations and relevant modular order filters independently executed in the script using trial division, stdout ALL CHECKS PASSED. The factorizations are finite exact checks, not extrapolation to large primes.

All-odd case retains reciprocal order4 constraints q|z^2+1 and z|q^2+1. In particular q,z=1 mod4, q^2+z^2+1 is a multiple of qz. This is not a contradiction (5,13 are a mutual-order-four example). Useful high edge order 4 or z,2z,4z remains; no actual realization is claimed.

## Open
