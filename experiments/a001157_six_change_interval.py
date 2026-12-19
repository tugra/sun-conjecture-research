"""Exact adaptive opposite-sign endpoint search for the six-change residual.
A guard or interrupted run is not a certificate. See research note.
"""
from fractions import Fraction as F
from math import isqrt, prod
from collections import Counter
from functools import lru_cache
from itertools import permutations
from bisect import bisect_right
from time import monotonic
import sys


def vp(n,p):
    if p==2:return (n&-n).bit_length()-1
    a=0
    while n%p==0:n//=p;a+=1
    return a


def L(x):return F(x*x,x*x-1)


@lru_cache(maxsize=100000)
def cap(roles,caps,ell):
    def value(d,h):
        a=3*h//d
        return vp_bound(a,ell)
    return max(sum(value(d,h) for d,h in zip(roles,hs)) for hs in permutations(caps)) if roles else 0


def vp_bound(a,p):
    if p==2:return max(0,a.bit_length()-1)
    v=0
    while a>=p:a//=p;v+=1
    return v


def prime_powers(N):
    sieve=bytearray(b'\1')*(N+1);sieve[:2]=b'\0\0'
    for p in range(2,isqrt(N)+1):
        if sieve[p]:sieve[p*p::p]=b'\0'*((N-p*p)//p+1)
    out=[]
    for p in range(7,N+1):
        if sieve[p]:
            x,a=p,1
            while x<=N:
                if x>9:out.append((x,p,a))
                x*=p;a+=1
    return sorted(out)


def solve(b,root_guard=1000000,node_guard=3000000):
    X=2**b;choices=prime_powers(root_guard);keys=[r[0] for r in choices]
    stats=Counter();pending=[];hits=[];start=monotonic()
    groups={}
    for x,p,a in choices:
        d=max(8,3*(p.bit_length()-1))
        groups.setdefault((a,d),[]).append((x,p,a))
    groups={ad:(rr,[r[0] for r in rr]) for ad,rr in groups.items()}
    # rows: (prime, lower length or 0, upper length or 0, sign of lower)
    def visit(c,rows,P,pos,neg):
        stats['nodes']+=1
        if stats['nodes']>node_guard:raise RuntimeError('node guard')
        remain=8-pos-neg
        if remain==0:
            if P==1:
                assert c>=2 and len(rows)==3 and all(z>a>0 for p,a,z,e in rows)
                assert L(X)*L(5**c)*prod((L(p**a)/L(p**z))**e for p,a,z,e in rows)==1
                hits.append((b,c,rows))
            return
        if P==1:stats['unity']+=1;return
        sign=-1 if P>1 else 1
        n=3-neg if sign==-1 else 5-pos
        if n==0:stats['sign']+=1;return
        R=max(P,1/P)
        bound=isqrt(int(n*(1+1/(R-1))))
        if bound<10:stats['range']+=1;return
        h=bound.bit_length();H=(max(P.numerator,P.denominator).bit_length()+1)//2+h
        future=[h]
        for _ in range(remain-1):
            h=2+H;future.append(h);H+=h
        m2=vp(c,2) if c else 0
        m3=-2-vp(b,3)-(vp(c,3) if c else 0)
        roles2=[8]*(3-len(rows));roles3=roles2.copy()
        for p,a,z,e in rows:
            d=max(8,3*(p.bit_length()-1))
            for length,sgn in ((a,e),(z,-e)):
                if length:
                    m2+=sgn*vp(length,2);m3-=sgn*vp(length,3)
                elif sgn==1:roles2.append(d)
                else:roles3.append(d)
        if not c:roles2.append(6)
        def capacity(roles,ell):
            if not roles:return 0
            hs=future[-len(roles):]
            if (ell==2 and sign==1) or (ell==3 and sign==-1):
                hs=[future[0]]+hs[1:]
            return cap(tuple(sorted(roles)),tuple(hs),ell)
        if m2+capacity(roles2,2)<2*b-3:stats['v2']+=1;return
        if m3+capacity(roles3,3)<0:stats['v3']+=1;return
        lo=10
        if remain==1:
            v=R/(R-1)
            if v.denominator!=1:return
            w=isqrt(v.numerator)
            if w*w!=v or not lo<=w<=bound:return
            lo=bound=w
        def advance(cc,rr,x):visit(cc,rr,P*L(x)**sign,pos+(sign==1),neg+(sign==-1))
        if not c and sign==1:
            x,j=25,2
            while x<=bound:
                if x>=lo:advance(j,rows,x)
                x*=5;j+=1
        for i,(p,a,z,e) in enumerate(rows):
            if a and z:continue
            sg=e if not a else -e
            if sg!=sign:continue
            # unknown upper >a or unknown lower <z
            j=a+1 if a else 1;x=p**j
            while x<=bound and (not z or j<z):
                if x>=lo:
                    rr=list(rows);rr[i]=(p,a or j,z or j,e);advance(c,tuple(rr),x)
                x*=p;j+=1
        if len(rows)<3:
            if bound>root_guard:
                pending.append((c,rows,bound));stats['root guard']+=1;return
            used={r[0] for r in rows}
            # Interval pruning for candidates of identical exponent and base-log class.
            # P'=P*L(x)^sign is monotone; bound every child using max height
            # and the endpoint closest to unity, if interval avoids unity.
            K=max(P.numerator,P.denominator)
            childpos=pos+(sign==1);childneg=neg+(sign==-1)
            for (aa,d),(rr,xx) in groups.items():
                i0=bisect_right(xx,lo-1);i1=bisect_right(xx,bound)
                if i0==i1:continue
                m2new=m2+sign*vp(aa,2);m3new=m3-sign*vp(aa,3)
                r2=roles2.copy();r3=roles3.copy()
                r2.remove(8);r3.remove(8)
                if sign==1:r3.append(d)
                else:r2.append(d)
                r2=tuple(sorted(r2));r3=tuple(sorted(r3))
                def possible(i,j):
                    left,right=rr[i][0],rr[j-1][0]
                    pleft=P*L(left)**sign;pright=P*L(right)**sign
                    pmin,pmax=min(pleft,pright),max(pleft,pright)
                    if pmin<=1<=pmax:return True
                    sg=-1 if pmin>1 else 1
                    nnext=3-childneg if sg==-1 else 5-childpos
                    if not nnext:return False
                    Rmin=pmin if sg==-1 else 1/pmax
                    V=isqrt(int(nnext*(1+1/(Rmin-1))))
                    if V<10:return False
                    h=V.bit_length();H=((K*right**2).bit_length()+1)//2+h
                    ff=[h]
                    for _ in range(remain-2):
                        h=H+2;ff.append(h);H+=h
                    def cc(roles,ell):
                        if not roles:return 0
                        hs=ff[-len(roles):]
                        if (ell==2 and sg==1) or (ell==3 and sg==-1):
                            hs=[ff[0]]+hs[1:]
                        return cap(roles,tuple(hs),ell)
                    return m2new+cc(r2,2)>=2*b-3 and m3new+cc(r3,3)>=0
                def scan(i,j):
                    if not possible(i,j):stats['interval skipped']+=j-i;return
                    if j-i>8:
                        m=(i+j)//2;scan(i,m);scan(m,j);return
                    for x,p,a in rr[i:j]:
                        if p in used:continue
                        advance(c,rows+((p,a,0,sign),),x)
                        if a>=2 and x//p>9:advance(c,rows+((p,0,a,-sign),),x)
                scan(i0,i1)
    try:visit(0,(),L(X),1,0)
    except RuntimeError as ex:pending.append(('incomplete',str(ex)))
    print('b',b,'stats',dict(stats),'hits',len(hits),'pending',len(pending),'sec',round(monotonic()-start,3),flush=True)
    if pending:print('pending sample',pending[:2],flush=True)
    if hits:print('hits',hits[:2],flush=True)
    return stats,hits,pending


if __name__=='__main__':
    for b in map(int,sys.argv[1:] or ['8']):solve(b)
