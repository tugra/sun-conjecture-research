"""Exact ingredient and relaxed ordinary-lift profile controls, not Sun searches."""
from itertools import product
from math import isqrt


def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))


def divisors(n):
    ds={1}; p=2
    while p*p<=n:
        while n%p==0:
            ds|={p*d for d in ds};n//=p
        p=3 if p==2 else p+2
    if n>1:ds|={n*d for d in ds}
    return ds


def counts(e):
    ds=[d for d in divisors(e) if (8*d)**3>=e]
    return sum(e//2%d==0 for d in ds),sum(e//2%d!=0 for d in ds)


def main():
    fixtures=identities=0
    s=1000000007
    for r,v,a in product((3,5,7,11),(1,2,3,4,5,8,11),(1,2,3,4)):
        e=2**v*r**a*s
        m,p=counts(e)
        assert m>=min(v*(a+1),11) and p>=a+1
        fixtures+=1
    for p,r,s,a,v in product((2,3,5,7),(3,5,7),(13,17,19,23),(1,2,3),(0,1,2,4)):
        h=r**(a-1)*2**max(0,v-1)
        sign=1 if v==0 else -1
        def poly(x):return sum(sign**i*x**(h*i) for i in range(r))
        C=poly(p); F=poly(p**s)
        assert F%C==0 and C>0
        j=s%3; x=p**(s//3)
        assert poly(p**j*x**3)==F
        d=(r-1)*h*(s-1)
        assert 4*(F//C)>p**d
        identities+=1
    # Abstract endpoint types: (v2>1, max odd-receiver change, cost).
    # Every type is a relaxation; repeated >=3 cost6 and max11.
    types=((0,0,0),(0,1,2),(1,1,2),(0,2,4),(1,2,4),(0,11,6),(1,11,6))
    profiles=rows=0
    for ts in product(types,repeat=6):
        if sum(t[2] for t in ts)>6:continue
        for has2 in (False,True):
            for eps in ((1,1,-1),(1,-1,1),(1,-1,-1)):
                profiles+=1; ok=True
                for i in range(3):
                    lo,hi=ts[2*i:2*i+2]
                    vals={0}
                    for j in range(3):
                        if j==i:continue
                        a,b=ts[2*j:2*j+2]
                        if has2 and i==0:
                            av=range(1,12) if a[0] else (0,)
                            bv=range(1,12) if b[0] else (0,)
                        else:
                            av=range(a[1]+1);bv=range(b[1]+1)
                        vals={x+eps[i]*eps[j]*(v-u) for x,u,v in product(vals,av,bv)}
                    rows+=1
                    if not any(d>0 and d%4==2*(lo[0]!=hi[0]) for d in vals):
                        ok=False;break
                assert not ok, (ts,has2,eps)
    print('large-cofactor fixtures',fixtures,'cyclotomic identities',identities)
    print('abstract profiles',profiles,'row controls',rows,'survivors 0')
    print('ALL CHECKS PASSED')

if __name__=='__main__':main()
