"""Exact enumeration of three-change collisions with fixed singleton lower root.

Completeness uses Bennett (2001), Corollary 1.2(b), and elementary valuation
and monotonicity arguments. No upper bound on transfer exponents or opposing
primes is supplied by the caller. Python standard library only.
"""
from fractions import Fraction as F
from math import isqrt
from functools import lru_cache
from itertools import product


def rho(k,p,A,r):
    X=p**(k*A); Z=p**(k*r)
    return 1+F(Z-1,Z*(X-1))


def lim(k,p,A):
    X=p**(k*A)
    return F(X,X-1)


def vp(n,p):
    assert n>0
    j=0
    while n%p==0:
        n//=p; j+=1
    return j


@lru_cache(None)
def isprime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))


def bases(k,bound,exclude=()):
    """Yield (prime,length) with prime**(k*length) < bound."""
    p=2
    while p**k<bound:
        if p not in exclude and isprime(p):
            A=1
            while p**(k*A)<bound:
                yield p,A
                A+=1
        p=3 if p==2 else p+2


def below(k,q,B,U):
    """Upper bound on local ratios strictly below U, or None if no such ratio.

    U must differ from the limit L. A finite ratio equal to U is not eligible.
    """
    L=lim(k,q,B)
    if L<U:
        return L
    assert L>U, 'limit equality needs separate treatment'
    if rho(k,q,B,1)>=U:
        return None
    s=1
    while rho(k,q,B,s+1)<U:
        s+=1
    return rho(k,q,B,s)


def gap(k,p,A,q,B):
    """Positive lower bound on rho(p,A,r)-rho(q,B,s) whenever positive."""
    U=lim(k,p,A)
    W=below(k,q,B,U) # different primes => distinct limit values
    if W is None:
        return None
    g=(U-W)/2
    r=1
    while rho(k,p,A,r)<U-g:
        r+=1
    # Bennett excludes equality of any finite local ratio with any limit.
    G=g
    for j in range(1,r):
        T=rho(k,p,A,j)
        W0=below(k,q,B,T)
        if W0 is not None:
            G=min(G,T-W0)
    assert G>0
    return G


def inverse(k,q,B,T):
    z=1-(T-1)*(q**(k*B)-1)
    if not 0<z<1 or z.numerator!=1:
        return None
    e=vp(z.denominator,q)
    if not e or e%k or q**e!=z.denominator:
        return None
    return e//k


def fixed_pair(k,T,q,B,z,C):
    if lim(k,q,B)*lim(k,z,C)<=T:
        return set()
    h=1
    while rho(k,q,B,h)*rho(k,z,C,h)<=T:
        h+=1
    out=set()
    for j in range(1,h):
        t=inverse(k,z,C,T/rho(k,q,B,j))
        if t is not None:
            out.add((j,t))
        s=inverse(k,q,B,T/rho(k,z,C,j))
        if s is not None:
            out.add((s,j))
    return out


def classify(k,p,A):
    assert k>=2 and isprime(p) and A>=1
    T0=rho(k,p,A,1); U=lim(k,p,A)
    pairs=0; active=0; tested=0; hits=set()
    for q,B in bases(k,1+(T0+1)/(T0-1),exclude=(p,)):
        G=gap(k,p,A,q,B)
        if G is None:
            continue
        Y=q**(k*B)
        for z,C in bases(k,1+U/G,exclude=(p,q)):
            pairs+=1
            Z=z**(k*C)
            cap=(vp(Y-1,p)+vp(Z-1,p))//k
            if cap==0:continue
            active+=1
            for r in range(1,cap+1):
                T=rho(k,p,A,r)
                if rho(k,q,B,1)*rho(k,z,C,1)>T:continue
                tested+=1
                for s,t in fixed_pair(k,T,q,B,z,C):
                    assert T==rho(k,q,B,s)*rho(k,z,C,t)
                    hits.add(((p,A,r),tuple(sorted(((q,B,s),(z,C,t))))))
    return pairs,active,tested,hits


def certify(D):
    """All k>=2 and all three-change pairs with minimum lower root <=D.

    Uses previously Lean-verified collision_agree_below_exponent for k<=D.
    """
    assert D>=2
    counts=[0,0,0,0]; hits=set()
    for k in range(2,D+1):
        bound=1+F(D**k-1,1-F(1,2**k))
        for p,A in bases(k,bound):
            # If the singleton is the minimum, its base <=D**k, also below bound.
            P=p**A
            if P<k:continue # changed divisor P forces k<=P
            a,b,c,hh=classify(k,p,A)
            counts[0]+=1;counts[1]+=a;counts[2]+=b;counts[3]+=c
            for h in hh:
                if min(x**L for x,L,r in (h[0],*h[1]))<=D:
                    hits.add((k,h))
    return counts,hits


if __name__=='__main__':
    import sys,time
    D=int(sys.argv[1]) if len(sys.argv)>1 else 20
    start=time.monotonic()
    counts,hits=certify(D)
    print('D',D,'singleton lower cases, base pair branches, positive p-adic cap, tested r:',*counts)
    print('hits',len(hits),sorted(hits))
    print('elapsed',round(time.monotonic()-start,3))
    assert not hits
    print('CERTIFICATE PASSED: three changed primes, min changed lower root <= D, all k>=2')
