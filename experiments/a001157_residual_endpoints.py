"""Exact six-endpoint search for L(4^b)L(25^c)=rho_q^s rho_z^t.
See RESIDUAL_NO_UNITY note for proof. Guards retain unresolved nodes.
"""
from fractions import Fraction as F
from math import isqrt, prod
from bisect import bisect_right
from collections import Counter
from time import monotonic


def L(x): return F(x*x,x*x-1)


def prime_powers(N):
    sieve=bytearray(b'\1')*(N+1)
    sieve[:2]=b'\0\0'
    for p in range(2,isqrt(N)+1):
        if sieve[p]: sieve[p*p::p]=b'\0'*((N-p*p)//p+1)
    out=[]
    for p in range(7,N+1):
        if sieve[p]:
            x,a=p,1
            while x<=N:
                if x>9:out.append((x,p,a))
                x*=p;a+=1
    return sorted(out)


def powers(p,a,last,cap):
    x=p**a
    while x<=last:x*=p;a+=1
    while x<=cap:
        yield x,a
        x*=p;a+=1


def solve(D,root_guard=300000,node_guard=2000000):
    # sign convention: product of 2 pure L and 2 signed ratios = 1
    choices=prime_powers(root_guard)
    keys=[r[0] for r in choices]
    stats=Counter(); pending=[];hits=[];start=monotonic()
    def visit(singles,rows,P,last,pos,neg):
        stats['nodes']+=1
        if stats['nodes']>node_guard: raise RuntimeError('node guard')
        remain=6-pos-neg
        if remain==0:
            if P==1:
                assert len(singles)==2 and len(rows)==2 and all(b>a for p,a,e,b in rows)
                assert prod(L(p**a) for p,a in singles)*prod((L(p**a)/L(p**b))**e for p,a,e,b in rows)==1
                hits.append((singles,rows))
            return
        if P==1:
            # No proper unity prefix can extend to a solution (proof in note).
            stats['unity']+=1;return
        s=(2-neg) if P>1 else (4-pos)
        if s==0:stats['sign']+=1;return
        R=max(P,1/P)
        bound=isqrt(int(s*(1+1/(R-1))))
        if bound<=last:stats['range']+=1;return
        # Invert the single remaining endpoint exactly.
        if remain==1:
            X=R/(R-1)
            if X.denominator!=1:return
            w=isqrt(X.numerator)
            if w*w!=X or not last<w<=bound:return
            bound=w
            last=w-1
        if len(singles)<2 and pos<4:
            used={p for p,a in singles}
            for p,a in ((2,4),(5,2)):
                if p in used:continue
                for x,b in powers(p,a,last,bound):
                    visit(singles+((p,b),),rows,P*L(x),x,pos+1,neg)
        for i,(p,a,e,b) in enumerate(rows):
            if b or (e==1 and neg==2) or (e==-1 and pos==4):continue
            for x,j in powers(p,a+1,last,bound):
                rr=list(rows);rr[i]=(p,a,e,j)
                visit(singles,tuple(rr),P*L(x)**(-e),x,pos+(e==-1),neg+(e==1))
        if len(rows)<2:
            if bound>root_guard:
                pending.append((singles,rows,str(P),last,bound,pos,neg));stats['root_guard']+=1
                return
            used={p for p,a,e,b in rows}
            for x,p,a in choices[bisect_right(keys,last):bisect_right(keys,bound)]:
                if p in used:continue
                for e in (-1,1):
                    if (e==1 and pos==4) or (e==-1 and neg==2):continue
                    # each lower sign implies a future opposite upper sign
                    if e==1 and neg==2 or e==-1 and pos==4:continue
                    visit(singles,rows+((p,a,e,0),),P*L(x)**e,x,pos+(e==1),neg+(e==-1))
    try:
        for p,a in ((2,4),(5,2)):
            for x,b in powers(p,a,0,D):visit(((p,b),),(),L(x),x,1,0)
        for x,p,a in choices[:bisect_right(keys,D)]:
            for e in (-1,1):visit((),((p,a,e,0),),L(x)**e,x,int(e==1),int(e==-1))
        if D>root_guard:pending.append(('initial root guard',D))
    except RuntimeError as ex:pending.append(('incomplete',str(ex)))
    print('D',D,'stats',dict(stats),'hits',len(hits),'pending',len(pending),'time',round(monotonic()-start,3),flush=True)
    if pending:print('sample',pending[:3],flush=True)
    if hits:print('hits',hits[:3],flush=True)
    return stats,hits,pending

if __name__=='__main__':
    stats,hits,pending=solve(2048)
    assert not hits and not pending
    print('FULL RESIDUAL CERTIFICATE PASSED')
