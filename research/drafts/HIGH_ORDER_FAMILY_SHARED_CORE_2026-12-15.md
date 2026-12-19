> Archived AI-generated research draft. Not independently reviewed or Lean-verified. Claims are provisional and may depend on unverified earlier reductions. Operational/provenance lines were omitted; this is not a certified proof.

# High-order family obstruction and base-two shared odd core


## 1. New order-family results

Use contributing high edge in the prior precise sense: odd receiver t, lambda=v_t(q^(t-1)-1)>=2, common order hits exactly one endpoint at donor q. Thus all actual candidates must have at least two different odd receivers of contributing high edges. Call a contributing order dyadic if its odd part is 1, otherwise odd-core. The feasible dyadic contributing orders are 4,8,16, because (5,1) is excluded. The odd-core family consists of r,2r,4r,r^2,2r^2 for an odd prime r.

NEW:
- If 2 belongs to S, a large-height candidate must have at least one odd-core contributing high order. A purely dyadic contributing high graph is impossible.
- If 2 belongs to S and ALL contributing orders are odd-core, the only possible contributing graph is both edges from base 2 to the other two bases. If base 2 has no contributing high edge, both odd-core and dyadic orders are therefore necessary.
- If all three bases are odd and all contributing orders are odd-core, at least three contributing edges are required. In particular an exactly two-edge high graph must contain a dyadic order.
- If all three bases are odd and all contributing orders equal 4, the only remaining masks on the increasingly ordered support are 136,192,200 (bit q*3+t means q->t). These are the three downward graphs reaching two receivers. No additional arithmetic exclusion claimed for this last branch.

No prime-magnitude or lambda cutoff is made. These are effective-height obstructions for fixed support subclasses, not collision absence below any cap.

## 2. Exact symbolic certificate

Reproduce the mode1 filter of the previous graph report, preserving the seven endpoint types, donor/global resource budgets, per-donor capacity and at-most-one saturated endpoint. Use one common order per donor and odd receiver. Odd factor r must be smaller than the receiver if r is a named support prime; two independent dummy labels cover other active odd primes at each donor. Merge order exponents 0 and 1 on the dyadic part because all endpoint lengths are even. Include never-hit sentinel. For a directed edge, h=hit_U-hit_L and b=hit_U*v_t(u_U)-hit_L*v_t(u_L); normal affine triple (0,b+h,0) covers ordinary and noncontributing high edges; contributing branch (h,b,M) uses independent integer lambda in [2,M], with -1 representing no upper bound. If q<t and pure dyadic order 2^a, M=2^(a-1)-1. Base2 cannot have a pure dyadic contributing high edge, because 2^16-1=3*5*17*257 is squarefree (checked exactly). The family restriction is applied ONLY to the contributing branch, never to ordinary or noncontributing edges. Test the signed valuation row intervals against positive dyadic difference congruences. All interval arithmetic exact; Infinity only denotes an unbounded endpoint. Compression preserves exactly the fields used by the filter. Ignore odd-core congruences and actual prime/order relations beyond those stated, a deliberate over-relaxation.

Modes: 0 unrestricted, 1 all contributing orders 4, 2 all contributing orders odd-core, 3 all contributing orders dyadic. After raw tests remove masks reaching fewer than two receivers using the prior graph obstruction. Mode0's remaining support2 mask set matches the prior stronger mode2 after concentration removal. No reliance on previous joint base2 factorization table for the new exclusions.

Actual executed source experiments/multi_lift_order_family_filter.js, commit 99f87b3d34102b12f1f20d0a919d8c626cbec49d, fetched blob 8fa9e0160038d6935b27fb34c9a8cf3b0a2edea3, 4023 chars. Results (tests, raw survivor tests, remaining survivor tests, remaining masks count):
mode0 all-odd: 248214,2949,2949,47; with2: 48942,63,56,9.
mode1 all-odd: 56478,50,50,3; with2: 21786,4,0,0.
mode2 all-odd: 101874,729,729,27; with2: 35976,14,12,1 (mask6).
mode3 all-odd: 114378,637,637,42; with2: 25218,4,0,0.
All assertions passed, including restricted-mask subsets of mode0, order4 masks, no all-odd odd-core two-edge masks, base2 factorization and primality. Mode3 support2 raw mask128 is singleton, excluded by inherited concentration theorem. Mode2 support2 raw mask4 is singleton, likewise excluded. Counts overlap across modes, not independent groups or actual collisions.

## 3. Stronger common-core structure in the support2 all-odd-core branch

Let S=(2,p,t), 2<p<t. By section1, both contributing high edges originate at 2. Keep actual endpoint types, core labels, and order triples in the compression rather than only affine differences. Demand the two base2 edges contributing with odd factor and all other edges normalized. Use the same row tests and global budgets. The exact necessary profiles force:
- signs (+,-,-) in order (2,p,t), up to reversal;
- lower endpoint at base2 has active odd core r (exponent exactly one) for a single prime r outside S, upper active odd core 1;
- both contributing orders have odd part r, hit the lower endpoint only, and have no receiver valuation offset; ord_p(2), ord_t(2) divide 2^v*r where v=v2(L_2) is 1 or 2, and both orders are multiples of r. In particular r<p<t, p and t are 1 mod r, and (p*t)^2 divides 2^(2^v*r)-1 by LTE;
- every odd donor is either neutral-neutral or has lower (v,T)=(3,1) and upper neutral. Write v,w for dyadic exponents of lower and upper endpoints at base2. Only four grouped possibilities remain:
(v,w,D_2,number of odd donors with (3,1) lower):
(1,1,4,2), (1,2,2,1), (1,3,2,1), (2,1,2,1).
For each odd receiver j, since the other odd donor's normalized difference is 0 or -1, D_j is lambda(2,j) or lambda(2,j)-1. If j is neutral-neutral then D_j=0 mod4; if its lower type is (3,1), D_j=2 mod4. These congruences are necessary, not sufficient. Odd-core congruences at receiver j not imposed, though its core here is trivial.

Actual executed order-preserving script experiments/base_two_shared_odd_core.js, commit a2414c2345f9afa639a7e2d76044797d4b5ab15d, fetched blob beee0273e86c9995dbcde67099a3cdbb4a0be359, 2869 chars. Donor lists 64,340,340. 207528 profile/sign tests, 650 relaxed surviving tests, all assertions passed for common external core, exponent1, both hits lower, signs and odd donor shapes. Four groups above with counts 50,100,100,400. Dummies duplicate abstract structures, so counts are not actual support counts. Positive relaxed profiles remain.

## 4. Exploratory failures and limits

A preliminary count-only pure-component occupancy matching filter kept all 58 tested unordered donor-type multisets; no stronger exclusion claimed. An exploratory dyadic order compatibility/Legendre-symbol filter using quadratic reciprocity did not eliminate any of its row-feasible profiles. Neither unsuccessful experiment is a certificate or used in the new deductions. The committed certificates are the two scripts above, executed in JS tool runtime with actual function bodies serialized for reproducibility. No new Lean run, independent review, materialized numerical cap, external prime-range scan, or novelty claim. Inherited reductions were not re-audited. Preserve existing 87 Lean declarations and six drafts. Q2000 certificate unchanged, Q5000 incomplete.

