"""Pure-limit anchoring, exact arithmetic; not a general Sun certificate."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import isqrt, prod
from random import Random


def limit(x):
    return F(x,x-1)


def ratio(x,u):
    assert u>x>1
    return limit(x)*F(u-1,u)


def prime_powers(k, bound):
    # Enumerate p^(k*a) <= bound exactly, without floating roots.
    lo,hi=1,2
    while hi**k<=bound: hi*=2
    while lo+1<hi:
        mid=(lo+hi)//2
        if mid**k<=bound: lo=mid
        else: hi=mid
    for p in range(2,lo+1):
        if any(p%j==0 for j in range(2,isqrt(p)+1)): continue
        v=p**k; x=v; a=1
        while x<=bound:
            yield x,p,a
            x*=v; a+=1


def cap(P, signs, j):
    assert P!=1
    # P^{-1}=product of signed remaining rhos and signed prefix corrections.
    # If P>1, invert it and count only factors >1 after inversion.
    if P>1:
        s=sum(e==1 for e in signs[:j])+sum(e==-1 for e in signs[j:])
    else:
        s=sum(e==-1 for e in signs[:j])+sum(e==1 for e in signs[j:])
    delta=max(P,1/P)-1
    return int(s*(1+1/delta))


def anchor(k,d,D,node_limit=2000000):
    """All roots arbitrary, d fixed, min unscaled lower root <=D.
    Finite recursion over pure prefixes; returns upper-root cap, not collision enumeration.
    A work limit is explicitly reported as pending, never an exclusion.
    """
    roots=sorted(prime_powers(k,D**k)); nodes=0; best=0; witness=None; anchors=set()
    @lru_cache(maxsize=128)
    def choices(bound):
        return sorted(prime_powers(k,bound))
    def visit(path,P,signs):
        nonlocal nodes,best,witness
        nodes+=1
        if nodes>node_limit:raise RuntimeError('pending: node limit')
        j=len(path); b=cap(P,signs,j)
        if b>best:best=b;witness=(tuple(path),signs)
        # If min upper <= b, one of these exact local transfers is an anchor.
        used={r[1] for r in path}
        for x,p,a in path:
            u=x*p**k; r=1
            while u<=b:
                anchors.add((p,a,r)); u*=p**k; r+=1
        if j==d:return
        for x,p,a in choices(b):
            if x<=path[-1][0] or p in used:continue
            u=x*p**k; r=1
            while u<=b:
                anchors.add((p,a,r)); u*=p**k; r+=1
        for row in choices(b):
            if row[0]<=path[-1][0] or row[1] in used:continue
            visit(path+[row],P*limit(row[0])**signs[j],signs)
    for signs in ((1,)+s for s in product((-1,1), repeat=d-1) if -1 in s):
        for row in roots:visit([row],limit(row[0]),signs)
    assert best<=(2*d*D**k)**(2**(d-1))
    return best,nodes,witness,anchors


def check():
    rng=Random(157); cases=0; local=0
    ps=[2,3,5,7,11,13,17,19,23,29]
    for _ in range(5000):
        k=rng.randint(1,5); d=rng.randint(2,8)
        rows=[]
        for p in rng.sample(ps,d):
            a=rng.randint(1,4);r=rng.randint(1,4)
            rows.append((p**(k*a),p**(k*(a+r)),rng.choice((-1,1))))
        rows.sort(); signs=tuple(e for x,u,e in rows)
        P=F(1); R=prod(ratio(x,u)**e for x,u,e in rows)
        U=min(u for x,u,e in rows)
        for j,(x,u,e) in enumerate(rows,1):
            P*=limit(x)**e; assert P!=1
            y=min(U,rows[j][0]) if j<d else U
            Q=R/P
            # Q is product of j upper corrections and d-j actual transfers.
            pos=sum(e==-1 for e in signs[:j])+sum(e==1 for e in signs[j:])
            neg=d-pos
            assert limit(y)**(-neg)<=Q<=limit(y)**pos
            if R==1: assert y<=cap(P,signs,j)
            local+=1
        cases+=1
    # All known positive controls used here are classical k=1 collisions.
    for n,m in ((6,28),(80,200),(42,544635)):
        rows=[]; p=2
        while n>1 or m>1:
            a=b=0
            while n%p==0:n//=p;a+=1
            while m%p==0:m//=p;b+=1
            if a!=b:rows.append((p**(min(a,b)+1),p**(max(a,b)+1),1 if a>b else -1))
            p+=1
        rows.sort(); signs=tuple(e for x,u,e in rows)
        R=prod(ratio(x,u)**e for x,u,e in rows);assert R==1
        U=min(u for x,u,e in rows); P=F(1)
        for j,(x,u,e) in enumerate(rows,1):
            P*=limit(x)**e
            y=min(U,rows[j][0]) if j<len(rows) else U
            assert y<=cap(P,signs,j)
    print('random configurations',cases,'exact prefix checks',local,'classical collision controls 3')
    # Exact mixed boundary: only one finite ratio; all others can tend to limits.
    assert ratio(9,81)==limit(16)*limit(25)==F(10,9)
    print('mixed-limit obstruction control passed')
    # Verify the full recursive anchor lists contain a genuine transfer in known collisions.
    for n,m,d,D in ((6,28,3,2),(80,200,2,16)):
        _,_,_,aa=anchor(1,d,D)
        hits=[]
        for p,a,r in aa:
            def val(z):
                e=0
                while z%p==0:z//=p;e+=1
                return e
            e,f=val(n),val(m)
            if a==min(e,f)+1 and r==abs(e-f):hits.append((p,a,r))
        assert hits,(n,m)
    print('full anchor-list positive controls 2')


if __name__=='__main__':
    check()
    for k,d,D in ((2,2,10),(2,3,5),(2,3,10),(2,4,3),(2,4,5),(3,3,5),(2,5,2),(2,5,3),(2,5,5),(2,6,3),(3,5,3),(3,5,5),(5,5,5),(3,6,3),(5,6,5),(7,5,7),(2,5,10)):
        try:
            b,n,w,aa=anchor(k,d,D);print('anchor',k,d,D,'cap',b,'nodes',n,'anchors',len(aa),'max actual upper',max((p**(k*(a+r)) for p,a,r in aa),default=0),'witness',w,flush=True)
        except RuntimeError as exc:print('anchor',k,d,D,str(exc),flush=True)
