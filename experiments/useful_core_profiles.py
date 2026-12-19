"""Necessary-profile certificate for even K, N<=10; no collision search."""
from itertools import combinations, product
from collections import Counter
from math import comb, prod
import argparse
from core_profiles import primes, factors, order, lift, vp, cost, pairs, valid


def useful_pairs(P):
    result=[]
    for t in P:
        if t==2:continue
        for q in P:
            if q==t or pow(q,t-1,t*t)!=1:continue
            d=order(q,t)
            if d<=2:continue
            T=prod(a+1 for r,a in Counter(factors(d)).items() if r!=2)
            if cost(max(1,vp(d,2)),T)<=4:
                result.append((q,t,d,lift(q,t)))
    return result


def solve(S,stats):
    # At least two donors have nonzero outgoing differences. Hence each
    # donor pair costs at most four in a six-resource candidate.
    raw=[pairs(q,S,4) for q in S]
    caps=[sum(max(abs(p[1][i]) for p in raw[j]) for j in range(3) if j!=i) for i in range(3)]
    ps=[]
    for i in range(3):
        by={}
        for p in raw[i]:
            ds=frozenset(d for d in range(2,caps[i]+1,2) if valid(p,d))
            if not ds:continue
            key=(p[1],ds)
            if key not in by or p[0]<by[key][0]:by[key]=p
        ps.append(sorted(((p[0],p[1],ds,p) for (_,ds),p in by.items()),key=lambda x:x[0]))
    # Group by receiving value at Q for the final donor, and prefilter
    # the two first donors by their known possible D sets.
    byD={}
    for z in ps[2]:
        for D in z[2]:byD.setdefault(D,[]).append(z)
    sol=[]
    for sig in ((1,1,-1),(1,-1,1),(1,-1,-1)):
        for x,y in product(ps[0],ps[1]):
            cc=x[0]+y[0]
            if cc>6:continue
            D2=sig[2]*(sig[0]*x[1][2]+sig[1]*y[1][2])
            for z in byD.get(D2,()):
                if cc+z[0]>6:break
                D0=sig[0]*(sig[1]*y[1][0]+sig[2]*z[1][0])
                if D0 not in x[2]:continue
                D1=sig[1]*(sig[0]*x[1][1]+sig[2]*z[1][1]);stats['last']+=1
                if D1 in y[2]:sol.append((sig,(x[3],y[3],z[3]),(D0,D1,D2)))
    return sol


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--limit',type=int,default=1000);ap.add_argument('--low',type=int,default=0);args=ap.parse_args()
    P=primes(args.limit);H=useful_pairs(P)
    S=sorted({tuple(sorted((q,t,z))) for q,t,_,_ in H for z in P if z not in (q,t) and max(q,t,z)>args.low})
    total=comb(len(P),3)-comb(len(primes(args.low)),3)
    print('range',args.low,args.limit,'total supports',total,'useful directed pairs',len(H),'explicit supports',len(S),flush=True)
    stats=Counter()
    for i,s in enumerate(S,1):
        rs=solve(s,stats)
        if rs:stats['surviving_supports']+=1;stats['profiles']+=len(rs);print('SURVIVOR',s,len(rs),rs[0],flush=True)
        if i%5000==0:print('progress',i,dict(stats),flush=True)
    print('finished',len(S),dict(stats),flush=True)
if __name__=='__main__':main()
