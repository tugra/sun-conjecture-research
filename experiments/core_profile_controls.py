"""Finite exact controls for core compression; not a Sun search."""
from itertools import combinations, product
from collections import Counter
from core_profiles import primes, factors, order, lift, vp, cost, types, pairs, solve, valid


def exact(q,t,e):
    a=t;v=0
    while pow(q,e,a)==1:v+=1;a*=t
    return v


def main():
    val=cong=brute=0
    for S in combinations(primes(19),3):
        large=[p for p in primes(47) if p>max(S)][:2]
        for q in S:
            ts=types(q,S,9)
            lengths=[]
            for v,u,c,w in ts:
                for s in large:
                    e=2**v*u*s
                    for i,t in enumerate(S):
                        if t==q:continue
                        assert exact(q,t,e)==w[i]+(lift(q,t) if t==2 else 0)
                        val+=1
                    lengths.append((e,v,u,c,w))
            for a,b in product(lengths,repeat=2):
                if a[0]>=b[0] or a[3]+b[3]>9:continue
                dif=tuple(y-x for x,y in zip(a[4],b[4]))
                assert valid((a[3]+b[3],dif,a[1],a[2],b[1],b[2]),b[0]-a[0])
                cong+=1
        raw=[pairs(q,S,6) for q in S]
        expected=False
        for sig in ((1,1,-1),(1,-1,1),(1,-1,-1)):
            for x,y in product(raw[0],raw[1]):
                if x[0]+y[0]>6:continue
                D2=sig[2]*(sig[0]*x[1][2]+sig[1]*y[1][2])
                if D2<=0 or D2%2:continue
                for z in raw[2]:
                    if x[0]+y[0]+z[0]>6:break
                    ds=(sig[0]*(sig[1]*y[1][0]+sig[2]*z[1][0]),sig[1]*(sig[0]*x[1][1]+sig[2]*z[1][1]),D2)
                    if all(valid(p,d) for p,d in zip((x,y,z),ds)):expected=True
        assert bool(solve(S,6,Counter()))==expected
        brute+=1
    # A relaxed N=11 positive control; no collision is asserted.
    rs=solve((2,5,11),9,Counter())
    assert rs
    print('valuation controls',val,'increment congruences',cong,'brute solver equivalence',brute)
    print('budget-nine positive profile control',len(rs),rs[0])
    print('ALL CHECKS PASSED')
if __name__=='__main__':main()
