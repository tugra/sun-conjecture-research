"""Exact coefficient tests for rational exponent reduction and certified real crossings.
Radical independence and infinitude are analytic, not inferred from tests.
"""
from collections import Counter
from fractions import Fraction as F
from math import gcd, isqrt, prod
from random import Random


def local_coeff(p,e,a,b):
    v=[F(0)]*b
    for j in range(e+1):
        v[j%b]+=F(1,p**(a*(j//b)))
    return v


def coeffs(ps,es,a,b):
    # Basis elements product p^(-a*j/b), 0<=j<b, independent for gcd(a,b)=1.
    d={():F(1)}
    for p,e in zip(ps,es):
        v=local_coeff(p,e,a,b)
        d={z+(j,):c*w for z,c in d.items() for j,w in enumerate(v) if w}
    return d


def integer_F(ps,es,a):
    return prod(sum((F(1,p**(a*j)) for j in range(e+1)),F(0)) for p,e in zip(ps,es))


def reduced_condition(ps,es,fs,a,b):
    cs=[];ds=[];qs=[]
    for p,e,f in zip(ps,es,fs):
        if e==f:continue
        if (e+1)%b or (f+1)%b:return False
        qs.append(p);cs.append((e+1)//b-1);ds.append((f+1)//b-1)
    return integer_F(qs,cs,a)==integer_F(qs,ds,a)


def ratio_signature(p,e,a,b):
    v=local_coeff(p,e,a,b)
    return tuple(x/v[0] for x in v)


def isprime(n):return n>=2 and all(n%d for d in range(2,isqrt(n)+1))


def nextprime(n):
    while not isprime(n):n+=1
    return n


def squarefree_F(ps,k):return prod(1+F(1,p**k) for p in ps)


def bracket_power(p,a,b,bits):
    """Exact dyadic enclosure of p^(-a/b) by integer nth-root bisection."""
    M=1<<bits;N=M**b//p**a;lo=0;hi=M+1
    while hi-lo>1:
        m=(lo+hi)//2
        if m**b<=N:lo=m
        else:hi=m
    assert lo**b*p**a<=M**b<(lo+1)**b*p**a
    return F(lo,M),F(lo+1,M)


def rational_sign(ps,qs,k):
    a,b=k.numerator,k.denominator
    bits=max(p.bit_length() for p in ps+qs)*((a+b-1)//b)+96
    def bound(xs):
        v=[bracket_power(p,a,b,bits) for p in xs]
        return prod(1+l for l,h in v),prod(1+h for l,h in v)
    l,h=bound(ps);u,v=bound(qs)
    return -1 if h<u else 1 if l>v else 0


def main():
    rng=Random(20261208);cnt=Counter()
    # Complete local signatures for exponents 0..30 and several numerators/denominators.
    for p in (2,3,5,7,11):
        for a in range(1,6):
            for b in range(2,8):
                if gcd(a,b)!=1:continue
                sig=[ratio_signature(p,e,a,b) for e in range(31)]
                for e in range(31):
                    for f in range(e+1,31):
                        assert (sig[e]==sig[f])==((e+1)%b==(f+1)%b==0)
                        cnt['local_signature_pairs']+=1
    # Tensor coefficient comparison against reduced condition (no radical floating arithmetic).
    for i in range(1200):
        ps=rng.sample([2,3,5,7,11],rng.randrange(1,5));b=rng.randrange(2,6);a=rng.choice([x for x in range(1,9) if gcd(x,b)==1]);es=[rng.randrange(0,13) for p in ps];fs=[rng.randrange(0,13) for p in ps]
        if i%3==0:fs=es.copy()
        if i%3==1:es=[b*rng.randrange(1,4)-1 for p in ps];fs=[b*rng.randrange(1,4)-1 for p in ps]
        match=coeffs(ps,es,a,b)==coeffs(ps,fs,a,b)
        assert match==reduced_condition(ps,es,fs,a,b)
        cnt['tensor_comparisons']+=1;cnt['tensor_equal']+=int(match)
    # Lift genuine integer k=1 collisions to rational exponents 1/b; append unchanged prime.
    for ps,es,fs in [([2,3,7],[1,1,0],[2,0,1]),([2,5],[4,1],[3,2])]:
        assert integer_F(ps,es,1)==integer_F(ps,fs,1)
        for b in range(2,10):
            e=[b*(x+1)-1 for x in es]+[3];f=[b*(x+1)-1 for x in fs]+[3];p=ps+[11]
            assert coeffs(p,e,1,b)==coeffs(p,f,1,b)
            assert reduced_condition(p,e,f,1,b)
            cnt['lifted_positive']+=1
    # Explicit squarefree root in (2,3) and exact rational sign bracket around it.
    ps=[11,31];qs=[13,17]
    assert squarefree_F(ps,2)/squarefree_F(qs,2)==F(84296693,84303725)
    assert squarefree_F(ps,3)/squarefree_F(qs,3)==F(18678361312,18676007691)
    lo,hi=F(2),F(3)
    for _ in range(16):
        mid=(lo+hi)/2
        # Denominator up to 65536 makes exact power enclosure expensive.
        # Limit this demonstration to a short, exact rational bracket.
        if mid.denominator>64:break
        s=rational_sign(ps,qs,mid)
        assert s
        if s<0:lo=mid
        else:hi=mid
    assert rational_sign(ps,qs,lo)==-1 and rational_sign(ps,qs,hi)==1
    print('EXPLICIT REAL ROOT BRACKET',lo,hi)
    cnt['explicit_real_crossing']+=1
    # Candidate construction via floating approximations ONLY; final rational endpoint signs exact.
    # All four prime roots approximate 1,y,z,w; target k* strictly inside chosen interval.
    for L,H in [(F(1,2),F(3,4)),(F(3,2),F(7,4)),(F(199,100),F(201,100)),(F(299,100),F(301,100)),(F(49,10),F(51,10)),(F(99,10),F(101,10))]:
        k=float((L+H)/2);y=1+0.10/max(1,k);z=1+0.20/max(1,k);w=(y**(-k)+z**(-k)-1)**(-1/k)
        found=0
        for scale in (100000,1000000,10000000,100000000):
            p,q,r,s=[nextprime(round(scale*x)) for x in (1,y,z,w)]
            assert p<q<r<s and p*s>q*r
            l=rational_sign([p,s],[q,r],L);h=rational_sign([p,s],[q,r],H)
            if (l,h)!=(-1,1):
                cnt['candidate_misses']+=1;continue
            cnt['certified_interval_crossings']+=1
            print('INTERVAL',str(L),str(H),'PRIMES',p,q,r,s)
            found+=1
            if found==2:break
        assert found==2
    print('RATIONAL AND REAL CONTROLS',dict(cnt));print('ALL CONTROLS PASSED')

if __name__=='__main__':main()
