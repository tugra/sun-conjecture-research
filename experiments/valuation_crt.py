"""Exact finite feasibility of selected prime valuations for fixed transfers.
All lower lengths unbounded; even k. None = infinite endpoint.
Proof: VALUATION_CRT note. A feasible result is not a collision.
"""
from itertools import combinations, product
from math import gcd,lcm,isqrt
from functools import lru_cache


def prime(p):
    return p>=2 and all(p%i for i in range(2,isqrt(p)+1))


def vp(n,p):
    assert n>0
    a=0
    while n%p==0:n//=p;a+=1
    return a


def order(x,p):
    assert x%p
    z=x%p; t=1
    while z!=1:z=z*x%p;t+=1
    return t


@lru_cache(None)
def local(q,p,k):
    if q==p:return (1,0)
    if p==2:return (1,0) # additive constant cancels for even k
    t=order(pow(q,k,p),p)
    c=0; mod=p
    while pow(q,k*t,mod)==1:c+=1;mod*=p
    return t,c


def interval(A,r,M,p,t,c):
    """Difference of upper/lower valuations over A mod M, for p!=q."""
    e=vp(M,p); modulus=p**e
    assert e>vp(r,p) and M%t==0
    def term(L):
        if L%t:return (0,0)
        z=L%modulus
        if not z:return (c+e,None)
        v=c+vp(z,p)
        return (v,v)
    a,b=term(A+r),term(A)
    return (None if b[1] is None else a[0]-b[1],None if a[1] is None else a[1]-b[0])


@lru_cache(None)
def boxes(q,k,r,receivers):
    M=1; parameters=[]
    for p in receivers:
        if q==p:parameters.append(None);continue
        t,c=local(q,p,k)
        M=lcm(M,t,p**(vp(r,p)+1))
        parameters.append((p,t,c))
    out={}
    for A in range(M):
        v=tuple((0,0) if par is None else interval(A,r,M,*par) for par in parameters)
        out.setdefault(v,A)
    return M,out


def add(a,b):
    return tuple((None if x[0] is None or y[0] is None else x[0]+y[0],None if x[1] is None or y[1] is None else x[1]+y[1]) for x,y in zip(a,b))


def negate(b):return tuple((None if y is None else -y,None if x is None else -x) for x,y in b)


def contains(b,target):
    return all((x is None or x<=t) and (y is None or t<=y) for (x,y),t in zip(b,target))


def hull(bs):
    return tuple((None if any(x is None for x,y in v) else min(x for x,y in v),None if any(y is None for x,y in v) else max(y for x,y in v)) for v in zip(*bs))


def decide(S,k,rs,signs,receivers,regular=False):
    """Feasibility of equality of valuations at receivers. If regular,
    additionally require p not dividing either other length for p in S.
    Returns feasibility and statistics, not a full rational collision.
    """
    S=tuple(S); receivers=tuple(sorted(set(receivers)|set(S)))
    assert len(set(S))==len(S)==len(rs)==len(signs) and all(prime(p) for p in receivers)
    assert k>=2 and k%2==0 and all(r>=1 for r in rs) and set(signs)<={-1,1}
    target=tuple(k*signs[S.index(p)]*rs[S.index(p)] if p in S else 0 for p in receivers)
    lists=[];mods=[]
    for q,r,s in zip(S,rs,signs):
        M,bb=boxes(q,k,r,receivers)
        if regular:
            # Can't filter a single representative of a deduplicated box: some
            # residues yield the same box but differ in divisibility. Re-enumerate.
            parameters=[None if q==p else (p,*local(q,p,k)) for p in receivers]
            bb={tuple((0,0) if par is None else interval(A,r,M,*par) for par in parameters):A for A in range(M) if all(A%p and (A+r)%p for p in S if p!=q)}
        lists.append([(b if s==1 else negate(b),A) for b,A in bb.items()]);mods.append(M)
    sizes=tuple(map(len,lists))
    if not all(sizes):return False,(tuple(mods),sizes,0),None
    order_=sorted(range(len(S)),key=lambda i:sizes[i])
    zero=((0,0),)*len(receivers); suffix=[zero]*(len(S)+1)
    for j in range(len(S)-1,-1,-1):suffix[j]=add(suffix[j+1],hull([b for b,A in lists[order_[j]]]))
    visited=0
    def dfs(j,b,chosen):
        nonlocal visited
        visited+=1
        if not contains(add(b,suffix[j]),target):return None
        if j==len(S):return chosen
        i=order_[j]
        for z,A in lists[i]:
            h=dfs(j+1,add(b,z),chosen+((S[i],A,mods[i],z),))
            if h is not None:return h
        return None
    w=dfs(0,zero,())
    return w is not None,(tuple(mods),sizes,visited),w


if __name__=='__main__':
    from time import monotonic
    start=monotonic()
    allowed=(3,5,7,11,13,17,19)
    # fixed increments 1, all 3 signs up to simultaneous reversal;
    # all lengths unbounded, no restriction on lifts or length divisibility.
    for R in ((2,3),(2,3,5,7)):
        cases=hits=nodes=0;excluded=[]
        for S in combinations(allowed,3):
            for i in range(3):
                sig=tuple(1 if j==i else -1 for j in range(3))
                hit,stats,w=decide(S,2,(1,1,1),sig,R)
                cases+=1;hits+=hit;nodes+=stats[-1]
                if not hit:excluded.append((S,S[i]))
        print('receivers',R,'cases',cases,'feasible',hits,'excluded',cases-hits,'nodes',nodes,'elapsed',round(monotonic()-start,3),flush=True)
        print('excluded examples',excluded[:20],flush=True)
