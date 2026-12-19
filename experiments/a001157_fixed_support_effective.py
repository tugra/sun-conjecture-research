"""Effective finite enumeration for fixed-support transfer products.

Pure integer/Fraction arithmetic. Proof and scope in FIXED_SUPPORT_EFFECTIVE.
No assumption of injectivity or of ordinary p-adic lifts.
"""
from fractions import Fraction as F
from itertools import combinations, product
from functools import lru_cache
from math import isqrt


def prime(p):
    return p >= 2 and all(p % j for j in range(2, isqrt(p)+1))


def vp(n,p):
    assert n>0
    v=0
    while n%p==0:
        n//=p;v+=1
    return v


def lift(p,q):
    # exact modular test, never build q**(p-1) as a full integer
    e=2 if p==2 else p-1
    m=p; c=0
    while pow(q,e,m)==1:
        c+=1;m*=p
    return c


def rho(k,p,A,r):
    X=p**(k*A);Z=p**(k*r)
    return F(X*Z-1,Z*(X-1))


def cap_from(C,d,b,D=0,w=1):
    """If Z_i <= C E^(d-1) X_i^(w-1), return strict E cutoff.

    D is a bound on the minimum *root*, used for target=1 only.
    w=1 for fixed support; larger w for uniform lift restriction.
    """
    assert C>=1 and d>=1 and b>=1 and D>=0 and w>=1
    K=max(2, D**D if D else 1, b*d*2**d*C**d)
    f=(w+1)**(d-1)*w
    ell=C.bit_length()+f*K.bit_length()
    m=d-1+d*(d-1)*f
    H=max(2,2*m,ell+1)
    while H<ell+m*H.bit_length():
        H*=2
    # for every E>=H, 2**E > C*K**f*E**m by the proof
    return H,K,m,ell


def constants(S,T):
    return {p:p**(abs(vp(T.numerator,p)-vp(T.denominator,p))+
                    sum(lift(p,q) for q in S if q!=p)) for p in S}


def uniform_cap(d,T,c,D=0):
    """For k>=2 and all ordered pair lift(p,q)<=c, primes not fixed."""
    assert c>=0
    w=1+(c*(d-1)+1)//2
    return cap_from(max(T.numerator,T.denominator),d,T.denominator,D,w)


def inverse(k,p,T):
    # all local parameters, for a fixed p
    if T<=1:return None
    e=vp(T.denominator,p)-vp(T.numerator,p)
    if e<=0 or e%k:return None
    Z=p**e
    X=1+(1-F(1,Z))/(T-1)
    if X.denominator!=1 or X<=1:return None
    v=vp(X.numerator,p)
    if not v or v%k or p**v!=X:return None
    return v//k,e//k


def classify(S,k,T=F(1),signs=None,D=0):
    """Enumerate fixed-support signed products with no proper prefix equal T.

    For T=1, D>=2 is required and k<=D is justified by the existing
    leading-divisor theorem. All primitive collisions are included;
    decomposable collisions can be ignored (and some may still be returned).
    For T!=1, D=0; all-positive representations are included.
    """
    S=tuple(sorted(S));T=F(T);d=len(S)
    assert d>=1 and len(set(S))==d and all(prime(p) for p in S)
    assert k>=1 and T>0
    assert (T==1 and D>=2 and k<=D) or (T!=1 and D==0)
    sig=dict(zip(S,signs if signs is not None else (1,)*d))
    assert len(sig)==d and set(sig.values())<={-1,1}
    cp=constants(S,T)
    E,K,_,_=cap_from(max(cp.values()),d,T.denominator,D)
    # E is a strict cap on k(A+r) for each prime.
    R={p:0 for p in S}
    for p in S:
        Z=p**k; W=cp[p]*E**(d-1)
        while Z<=W:
            R[p]+=1;Z*=p**k
    hits=set(); nodes=0

    def feasible(U,rem,X):
        if U==1:return False
        want=1 if U>1 else -1
        target=U if want==1 else 1/U
        L=F(1)
        for p in rem:
            if sig[p]!=want:continue
            Y=p**k
            while Y<=X:Y*=p**k
            L*=F(Y,Y-1)
        return target<L # strict, since finite ratios less than limits

    def dfs(U,rem,lo,chosen):
        nonlocal nodes
        nodes+=1
        if not rem:
            if U==1:hits.add(tuple(sorted(chosen)))
            return
        if U==1 and chosen:return
        if len(rem)==1:
            p=rem[0]
            par=inverse(k,p,U if sig[p]==1 else 1/U)
            if par is not None:
                A,r=par; X=p**(k*A)
                if X>lo and k*(A+r)<E and r<=R[p] and (chosen or not D or p**A<=D):
                    assert rho(k,p,A,r)**sig[p]==U
                    hits.add(tuple(sorted(chosen+((p,A,r),))))
            return
        if U==1: # first step of homogeneous target
            bound=D**k
        else:
            target=U if U>1 else 1/U
            want=1 if U>1 else -1
            t=sum(sig[p]==want for p in rem)
            if not t:return
            # upper bound on min remaining effective root
            bound=1+F(t*2**(t-1),target-1)
        for p in rem:
            if not R[p]:continue
            rest=tuple(q for q in rem if q!=p)
            A=1;X=p**k
            while X<=lo:A+=1;X*=p**k
            while X<=bound and k*(A+1)<E:
                if not D or p**A>=k: # exclusive divisor criterion for T=1
                    # Prune if all remaining factors on the needed sign could not reach U.
                    for r in range(1,min(R[p],(E-1)//k-A)+1):
                        V=U/(rho(k,p,A,r)**sig[p])
                        if feasible(V,rest,X):dfs(V,rest,X,chosen+((p,A,r),))
                A+=1;X*=p**k
    dfs(T,S,0,())
    for sol in hits:
        P=F(1)
        for p,A,r in sol:P*=rho(k,p,A,r)**sig[p]
        assert P==T
    return E,nodes,hits


def certify(S,D):
    """No primitive collision on exactly S, k>=2, min lower root<=D."""
    n=0;hits=[];maxcap=0
    for k in range(2,D+1):
        for rest in product((-1,1),repeat=len(S)-1):
            signs=(1,)+rest
            if all(x==1 for x in signs):continue
            E,nodes,out=classify(S,k,signs=signs,D=D)
            n+=nodes;maxcap=max(maxcap,E)
            hits.extend((k,signs,x) for x in out)
    return n,maxcap,hits


if __name__=='__main__':
    # Positive controls: complete target representations with all positive signs.
    controls=0
    for S in ((2,3),(2,3,5),(2,3,5,7)):
        for k in (2,3):
            for As,rs in (([1]*len(S),[1]*len(S)),([2]*len(S),[2]*len(S))):
                T=F(1);expected=[]
                for p,A,r in zip(S,As,rs):
                    T*=rho(k,p,A,r);expected.append((p,A,r))
                E,nodes,hits=classify(S,k,T)
                assert tuple(expected) in hits
                c=max(lift(p,q) for p in S for q in S if p!=q)
                H,*_=uniform_cap(len(S),T,c)
                assert max(k*(A+r) for _,A,r in expected)<H
                controls+=1
    # k=1 classical 6/28 collision (2 positive at 28, 3 negative, 7 positive).
    E,nodes,hits=classify((2,3,7),1,signs=(1,-1,1),D=3)
    assert ((2,2,1),(3,1,1),(7,1,1)) in hits
    print('positive controls',controls,'classical collision control passed',flush=True)
    import sys,time
    D=int(sys.argv[1]) if len(sys.argv)>1 else 7
    S=tuple(map(int,sys.argv[2:])) or (2,3,5,7)
    start=time.monotonic(); nodes,E,hits=certify(S,D)
    print('S',S,'D',D,'nodes',nodes,'maximum strict exponent cap',E,'hits',len(hits),flush=True)
    print('elapsed',round(time.monotonic()-start,3),'seconds')
    assert not hits,hits
    print('CERTIFICATE PASSED (primitive collisions, fixed support, bounded minimum root; not Lean)')
