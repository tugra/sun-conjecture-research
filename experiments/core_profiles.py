from itertools import combinations,product
from functools import lru_cache
from math import comb
from collections import Counter
import argparse

@lru_cache(None)
def factors(n):
    d=2;out=[]
    while d*d<=n:
        while n%d==0:out.append(d);n//=d
        d=3 if d==2 else d+2
    if n>1:out.append(n)
    return tuple(out)
def primes(n):return [p for p in range(2,n+1) if factors(p)==(p,)]
@lru_cache(None)
def order(q,t):
    d=t-1
    for r in factors(d):
        while d%r==0 and pow(q,d//r,t)==1:d//=r
    return d
@lru_cache(None)
def lift(q,t):
    v=0;m=t
    while pow(q,t-1 if t!=2 else 2,m)==1:v+=1;m*=t
    return v

def vp(n,p):
    v=0
    while n%p==0:n//=p;v+=1
    return v

def cost(v,T):
    if T==1:return 0 if v==1 else max(2,v-1)
    return 2*(T-1) if v==1 else (v+1)*T-3

def types(q,S,B):
    # Include all small odd factors of receiver orders and receivers themselves.
    active=sorted({r for t in S if t not in (q,2) for r in (t,*factors(order(q,t))) if r!=2})
    cores=[(1,1)]
    for r in active:
        cores=[(u*r**a,T*(a+1)) for u,T in cores for a in range(B//2+1) if 2*(T*(a+1)-1)<=B]
    out=[]
    for u,T in cores:
        for v in range(1,B+2):
            c=cost(v,T)
            if c>B:continue
            f=2**v*u
            w=tuple(0 if t==q else v-1 if t==2 else (lift(q,t)+vp(u,t) if f%order(q,t)==0 else 0) for t in S)
            # neutral valuations can be removed from all records without affecting differences
            out.append((v,u,c,w))
    return out

def pairs(q,S,B):
    ts=types(q,S,B);out=[]
    for a,b in product(ts,repeat=2):
        if a[2]+b[2]>B:continue
        # Length difference D=2*(n_upper-n_lower). Moduli use only known cores.
        v,u=a[:2];w,z=b[:2];c=a[2]+b[2]
        dif=tuple(y-x for x,y in zip(a[3],b[3]))
        if not any(dif):
            # Can still be a receiver, retain parity / gcd conditions.
            pass
        out.append((c,dif,v,u,w,z))
    return sorted(out,key=lambda p:p[0])

def valid(p,D):
    if D<=0 or D%2:return False
    _,_,v,u,w,z=p
    R=D//2
    # exact valuation of n_upper-n_lower when endpoint 2-adic valuations differ
    if v!=w:
        if vp(R,2)!=min(v,w)-1:return False
    elif R%2**v:return False # both divided by 2^(v-1) odd
    for r in set(factors(u)+factors(z)):
        a,b=vp(u,r),vp(z,r)
        if a!=b and vp(R,r)!=min(a,b):return False
        if a==b and R%r**a:return False
    return True

def solve(S,B,stats):
    raw=[pairs(q,S,B) for q in S];sol=[]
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
    for sig in ((1,1,-1),(1,-1,1),(1,-1,-1)):
        for x,y in product(ps[0],ps[1]):
            cc=x[0]+y[0]
            if cc>B:continue
            D2=sig[2]*(sig[0]*x[1][2]+sig[1]*y[1][2])
            if D2<=0 or D2%2:continue
            for z in ps[2]:
                if cc+z[0]>B:break
                if D2 not in z[2]:continue
                D0=sig[0]*(sig[1]*y[1][0]+sig[2]*z[1][0])
                if D0 not in x[2]:continue
                D1=sig[1]*(sig[0]*x[1][1]+sig[2]*z[1][1]);stats['last']+=1
                if D1 in y[2]:sol.append((sig,(x[3],y[3],z[3]),(D0,D1,D2)))
    return sol

def main():
    a=argparse.ArgumentParser();a.add_argument('--limit',type=int,default=47);a.add_argument('--budget',type=int,default=6);a.add_argument('--ordinary',action='store_true');a.add_argument('--high-only',action='store_true');args=a.parse_args()
    stats=Counter()
    P=primes(args.limit)
    supports=combinations(P,3)
    if args.high_only:
        assert args.budget==6 and not args.ordinary
        high={(q,t) for q,t in product(P,repeat=2) if q!=t and t!=2 and lift(q,t)>1}
        supports=sorted({tuple(sorted((q,t,z))) for q,t in high for z in P if z not in (q,t)})
        print("all supports",comb(len(P),3),"directed high pairs",len(high),"explicit supports",len(supports),flush=True)
    for S in supports:
        if args.ordinary and any(lift(q,t)!=1 for q,t in product(S,repeat=2) if q!=t and t!=2):continue
        stats['supports']+=1
        rs=solve(S,args.budget,stats)
        if rs:stats['surviving_supports']+=1;stats['profiles']+=len(rs);print('SURVIVOR',S,len(rs),rs[0],flush=True)
    print(dict(stats))
if __name__=='__main__':main()
