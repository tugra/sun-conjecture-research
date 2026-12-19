from fractions import Fraction as F
from math import gcd, isqrt
from itertools import combinations
from functools import lru_cache
M=10**20; CUT=300; D=10**100; N=120
PRIMES=[p for p in range(2,314) if all(p%d for d in range(2,isqrt(p)+1))]
def cd(a,b): return -(-a//b)
def add(a,b): return a[0]+b[0],a[1]+b[1]
def sub(a,b): return a[0]-b[1],a[1]-b[0]
def scale(a,k): return (a[0]*k,a[1]*k) if k>=0 else (a[1]*k,a[0]*k)
def div(a,b):
    assert b[0]>0
    z=[F(x*D,y) for x in a for y in b]
    return min(z).__floor__(),max(z).__ceil__()
def mul(a,b):
    assert a[0]>=0 and b[0]>=0
    return a[0]*b[0]//D,cd(a[1]*b[1],D)
# log(z)=2*sum t^(2j+1)/(2j+1), t=(z-1)/(z+1)<=1/3.
# tail < (9/4)*3^(-2N-1) < 1/D.
assert 9*D<4*3**(2*N+1)
def core(n,d):
    assert d<=n<=2*d
    u,v=n-d,n+d;t=(D*u//v,cd(D*u,v));t2=mul(t,t);pw=t;lo=hi=0
    for j in range(N):
        lo+=2*pw[0]//(2*j+1);hi+=cd(2*pw[1],2*j+1);pw=mul(pw,t2)
    return lo,hi+1
LN2=core(2,1)
@lru_cache(None)
def lograt(n,d=1):
    assert n>0 and d>0
    if n<d: return scale(lograt(d,n),-1)
    j=n.bit_length()-d.bit_length()
    if n<d<<j:j-=1
    assert j>=0
    return add(core(n,d<<j),scale(LN2,j))
def vp(n,p):
    assert n>0
    v=0
    while n%p==0:n//=p;v+=1
    return v
def cp(p,q):return vp(q**(2 if p==2 else p-1)-1,p)
def cap(p,c,H):
    v=p**c*H;r=0
    while v>=p:v//=p;r+=1
    return r
def ma(a):return max(abs(a[0]),abs(a[1]))
def dist(a):
    if a[0]//D!=a[1]//D:return 0
    j=a[0]//D;return min(a[0]-j*D,(j+1)*D-a[1])
def convs(tau):
    n,d=(tau[0]+tau[1])//2,D;u0,u1,v0,v1=0,1,1,0;out=[]
    while d:
        a,n,d=n//d,d,n%d;u0,u1=u1,a*u1+u0;v0,v1=v1,a*v1+v0
        if v1>=10**60:break
        if v1>2*M:
            err=ma(sub(scale(tau,v1),(u1*D,u1*D)))
            if 100*M*err<D:
                assert gcd(u1,v1)==1;out.append((u1,v1,err))
    assert out
    return out
def strip(n,p):
    e=vp(n,p);return n//p**e,e
def sunit(a,p,q):
    n,i=strip(a.numerator,p);n,j=strip(n,q);d,k=strip(a.denominator,p);d,l=strip(d,q)
    return (i-k,j-l) if n==d==1 else None
def check(p,q):
    c,d=cp(p,q),cp(q,p);rmax,smax=cap(p,c,M),cap(q,d,M);lp,lq=lograt(p),lograt(q);cs=convs(div(lq,lp));covered=hom=0;fail=[]
    # all R,S>=2 (even those with gcd=1) are tested.
    for R in range(2,rmax+1):
        P=p**R;ap=lograt(P-1,P)
        for S in range(2,smax+1):
            Q=q**S;alpha=F((P-1)*Q,P*(Q-1));assert alpha!=1
            su=sunit(alpha,p,q)
            if su is not None:
                i,j=su
                if any(M+abs(j)<T and (M+abs(j))*err+cd(4*T*D,2**CUT)<D for _,T,err in cs):
                    hom+=1;continue
            mu=div(sub(ap,lograt(Q-1,Q)),lp)
            if any(dist(scale(mu,T))>M*err+cd(4*T*D,2**CUT) for _,T,err in cs):covered+=1;continue
            fail.append((R,S))
    if fail:return p,q,rmax,smax,covered,hom,fail,None
    local={}
    for U in range(2,CUT):
        X=p**U
        for R in range(2,cap(p,c,CUT-1)+1):
            P=p**R;local.setdefault(F(P-1,P*(X-1)),[]).append((U,R))
    hits=[]
    for V in range(2,CUT):
        Y=q**V
        for S in range(2,cap(q,d,CUT-1)+1):
            Q=q**S
            for U,R in local.get(F(Q-1,Q*(Y-1)),[]):hits.append((U,V,R,S,gcd(gcd(U,V),gcd(R,S))))
    return p,q,rmax,smax,covered,hom,fail,hits
if __name__=='__main__':
    total=hom=0;fail=[];coll=[]
    for p,q in combinations(PRIMES,2):
        res=check(p,q);print(res,flush=True);total+=res[4];hom+=res[5]
        if res[6]:fail.append(res)
        if res[7]:coll.append(res)
    print('pairs',len(list(combinations(PRIMES,2))),'inhomogeneous',total,'homogeneous',hom,'uncovered',len(fail),'exact-match pairs',len(coll))
    assert not fail,fail
    assert not any(h[4]>=2 for res in coll for h in res[7]),coll
    print('CERTIFICATE PASSED (published theorem + human derivation + exact computation; not Lean)')
