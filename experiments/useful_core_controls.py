"""Exact necessary-filter controls; no actual Sun collision search."""
from collections import Counter
from itertools import combinations
from math import prod
from core_profiles import primes, order, lift, cost, factors, vp, types, solve as old
from useful_core_profiles import solve, useful_pairs


def main():
    P=primes(47)
    H={(q,t) for q,t,_,_ in useful_pairs(P)}
    counts=Counter()
    for S in combinations(P,3):
        assert bool(old(S,6,Counter()))==bool(solve(S,Counter()))
        counts['solver comparisons']+=1
        for q in S:
            ts=types(q,S,4)
            for i,t in enumerate(S):
                if q==t or t==2:continue
                d=order(q,t);lam=lift(q,t)
                baseline=lam if d<=2 else 0
                ordinary_baseline=1 if d<=2 else 0
                for v,u,c,w in ts:
                    T=prod(a+1 for r,a in Counter(factors(u)).items())
                    assert c==cost(v,T)
                    hit=(2**v*u)%d==0
                    if hit:
                        dt=prod(a+1 for r,a in Counter(factors(d)).items() if r!=2)
                        assert c>=cost(max(1,vp(d,2)),dt)
                    if (q,t) not in H:
                        ordinary=(1+vp(u,t)) if hit else 0
                        assert w[i]-baseline==ordinary-ordinary_baseline
                        counts['irrelevant lift deviations']+=1
                    counts['order-cost controls']+=1
    # Real high lift at order >2; the useful filter must not drop it.
    assert (2,1093) in {(q,t) for q,t,_,_ in useful_pairs(primes(1093))} or cost(max(1,vp(order(2,1093),2)),prod(a+1 for r,a in Counter(factors(order(2,1093))).items() if r!=2))>4
    print(dict(counts))
    print('ALL CHECKS PASSED')
if __name__=='__main__':main()
