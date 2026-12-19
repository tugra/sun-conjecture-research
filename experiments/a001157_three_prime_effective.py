"""Effective representation of a fixed rational by two local transfer ratios.

No imposed bounds on either prime or its two exponents.
Uses Bennett (2001), Corollary 1.2(b), to exclude the limit equality.
The finite algorithm below uses exact fractions and trial division, no extra dependencies.
"""
from fractions import Fraction as F
from itertools import product, combinations
from math import isqrt
from functools import lru_cache


def rho(k,p,A,r):
    x=p**(k*A); z=p**(k*r)
    return 1+F(z-1,z*(x-1))


def limit(k,p,A):
    x=p**(k*A)
    return F(x,x-1)


@lru_cache(None)
def factors(n):
    assert n>=1
    out=[]; d=2
    while d*d<=n:
        if n%d==0:
            e=0
            while n%d==0: n//=d; e+=1
            out.append((d,e))
        d=3 if d==2 else d+2
    if n>1: out.append((n,1))
    return tuple(out)


def exponent(n,q):
    if n<1:return None
    j=0
    while n%q==0: n//=q; j+=1
    return j if n==1 else None


def single(k,T,exclude=()):
    """All (q,A,r) giving a single local ratio T, A=a+1."""
    if T<=1:return []
    out=[]
    for q,e in factors(T.denominator):
        if q in exclude or e%k:continue
        r=e//k
        x=1+F(1-F(1,q**e),T-1)
        if x.denominator!=1:continue
        j=exponent(x.numerator,q)
        if j is None or j==0 or j%k:continue
        A=j//k
        assert rho(k,q,A,r)==T
        out.append((q,A,r))
    return out


def bases(k,bound,exclude=()):
    """All (q,A) with q prime and q^(kA) strictly below bound."""
    q=2
    while q**k<bound:
        if q not in exclude and all(q%d for d in range(2,isqrt(q)+1)):
            A=1; x=q**k
            while x<bound:
                yield q,A
                A+=1;x*=q**k
        q=3 if q==2 else q+2


def solve_r(k,q,A,T):
    """Unique possible r, using direct reciprocal-power test."""
    z=1-(T-1)*(q**(k*A)-1)
    if not 0<z<1 or z.numerator!=1:return None
    e=exponent(z.denominator,q)
    if e is None or e==0 or e%k:return None
    r=e//k
    assert rho(k,q,A,r)==T
    return r


def classify_target(k,T,exclude=()):
    assert k>=2 and T>1
    exclude=tuple(exclude); out=set(); pairs=0; fixed=0
    def add(Q,Z):
        assert Q[0]!=Z[0] and Q[0] not in exclude and Z[0] not in exclude
        assert rho(k,*Q)*rho(k,*Z)==T
        out.add(tuple(sorted((Q,Z))))
    # One of two factors is >=sqrt(T); its limit is strictly larger.
    for q,B in bases(k,1+(T+1)/(T-1),exclude=exclude):
        L=limit(k,q,B)
        if L==T:
            # T/rho(q,B,s) = limit(q,B+s); no local ratio has kth-power
            # reduced numerator (Bennett Cor. 1.2(b); length two is elementary).
            continue
        if L>T:
            s=1
            while rho(k,q,B,s)<T:
                fixed+=1
                for Z in single(k,T/rho(k,q,B,s),exclude=exclude+(q,)):
                    add((q,B,s),Z)
                s+=1
        else:
            # Other factor exceeds T/L>1; its own limit also exceeds this.
            for z,C in bases(k,1+1/(T/L-1),exclude=exclude+(q,)):
                pairs+=1
                L2=limit(k,z,C)
                if L*L2<=T:continue
                h=1
                while rho(k,q,B,h)*rho(k,z,C,h)<=T:h+=1
                # Both exponents >=h are impossible; solve the other exactly.
                for j in range(1,h):
                    fixed+=2
                    w=solve_r(k,z,C,T/rho(k,q,B,j))
                    if w is not None:add((q,B,j),(z,C,w))
                    s=solve_r(k,q,B,T/rho(k,z,C,j))
                    if s is not None:add((q,B,s),(z,C,j))
    return pairs,fixed,sorted(out)


def classify(k,p,A,r):
    assert k>=2 and A>=1 and r>=1
    assert factors(p)==((p,1),)
    return classify_target(k,rho(k,p,A,r),exclude=(p,))


if __name__=='__main__':
    count={k:[0,0,0,0] for k in range(2,5)}
    for k,p,A,r in product(range(2,5),(2,3,5,7,11,13),range(1,4),range(1,4)):
        if (rho(k,p,A,r)-1).denominator>10000:continue
        pairs,fixed,hits=classify(k,p,A,r)
        count[k][0]+=1;count[k][1]+=pairs;count[k][2]+=fixed;count[k][3]+=len(hits)
        for h in hits: print('hit',k,p,A,r,h)
    for k,c in count.items():print('k, singletons, bounded base pairs, fixed exponent branches, hits:',k,*c)
    assert all(c[-1]==0 for c in count.values())
    positive=0
    for k,(q,z),B,C,s,w in product(range(2,4),combinations((2,3,5),2),range(1,3),range(1,3),range(1,3),range(1,3)):
        T=rho(k,q,B,s)*rho(k,z,C,w)
        _,_,hits=classify_target(k,T)
        assert ((q,B,s),(z,C,w)) in hits
        positive+=1
    for k,q,B in product(range(2,5),(2,3,5),range(1,3)):
        classify_target(k,limit(k,q,B))
    print('positive controls',positive,'limit boundary controls',18)
    print('SANITY SUITE PASSED; each tested singleton has unrestricted opposing primes and exponents')
