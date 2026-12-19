"""Exact sorted-endpoint branching, with explicit unresolved branches.
Uses only Python stdlib and the previous pure-limit anchor helper.
See SORTED_ENDPOINT_REDUCTION_2026-12-02.md for pruning proofs.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from collections import Counter
from a001157_pure_limit_anchor import prime_powers,limit
import time

# endpoint root unscaled. state: tuple (p,A,sign,B=0 for open), prefix product L(root^k)^sign
# each remaining sign count equals d - already used

def run(k,d,D,guard=2000000,root_guard=200000):
    stats=Counter(); pending=[]; hits=[]; t=time.monotonic(); seen=set()
    @lru_cache(maxsize=256)
    def choices(bound):
        return tuple(sorted((p**a,p,a) for _,p,a in prime_powers(k,bound**k)))
    def visit(rows,P,last,plus,minus):
        stats['nodes']+=1
        if stats['nodes']>guard: raise RuntimeError('node limit')
        left=2*d-plus-minus
        if not left:
            if P==1:hits.append(rows)
            return
        used={p for p,a,e,b in rows}; free=d-len(rows)
        if P==1:
            if free==0 or plus==d or minus==d:stats['zero-prune']+=1;return
            opened=[(p,e) for p,a,e,b in rows if b==0]
            if k==2 and free==1 and opened and len({e for p,e in opened})==1 and {2,3}<=used:
                support={p for p,e in opened}
                if support<={7,13} or support<={3,13} or support=={2,5}:
                    stats['smooth-unity-prune']+=1;return
            # record equality prefixes; no false exclusion
            pending.append((rows,last,plus,minus,'unity'));stats['unity']+=1;return
        s=d-(minus if P>1 else plus)
        if s==0:stats['sign-prune']+=1;return
        R=max(P,1/P); delta=R-1
        b=int(s*(1+1/delta))
        if b<=(last**k):stats['range-prune']+=1;return
        # bound kth root exact
        lo,hi=last,1
        while hi**k<=b:hi*=2
        while lo+1<hi:
            mid=(lo+hi)//2
            if mid**k<=b:lo=mid
            else:hi=mid
        cap=lo
        if left==1:
            # unique exact endpoint
            v=R/(R-1)
            if v.denominator!=1:return
            if v.numerator>cap**k or v.numerator<=last**k:return
            for i,(p,a,e,z) in enumerate(rows):
                if z:continue
                x=p**(a+1);j=a+1
                while x**k<v:x*=p;j+=1
                if x**k==v and (-e==1)==(P<1):
                    rr=list(rows);rr[i]=(p,a,e,j);hits.append(tuple(rr))
            return
        if free and cap>root_guard:
            pending.append((rows,last,plus,minus,'root cap '+str(cap)));stats['root-guard']+=1;return
        # choose upper endpoints of open base, sign forced
        for i,(p,a,e,z) in enumerate(rows):
            if z:continue
            if (e==1 and minus==d) or (e==-1 and plus==d):continue
            x=p**(a+1); j=a+1
            while x<=last:x*=p;j+=1
            while x<=cap:
                rr=list(rows);rr[i]=(p,a,e,j)
                visit(tuple(rr),P*limit(x**k)**(-e),x,plus+(e==-1),minus+(e==1))
                x*=p;j+=1
        if free:
            for x,p,a in choices(cap):
                if x<=last or p in used:continue
                for e in (1,-1):
                    if (e==1 and plus==d) or (e==-1 and minus==d):continue
                    visit(rows+((p,a,e,0),),P*limit(x**k)**e,x,plus+(e==1),minus+(e==-1))
    try:
        for x,p,a in choices(D):
            visit(((p,a,1,0),),limit(x**k),x,1,0)
    except RuntimeError as ex:
        pending.append(('INCOMPLETE SEARCH',str(ex)));print('GUARD',ex)
    for rows in hits:
        assert len(rows)==d and all(b>a for p,a,e,b in rows)
        assert __import__('math').prod((limit(p**(k*a))/limit(p**(k*b)))**e for p,a,e,b in rows)==1
    print('domain',k,d,D,'stats',stats,'hits',len(hits),'pending',len(pending),'sec',time.monotonic()-t,flush=True)
    print('pending sample',pending[:8], 'hits',hits[:3],flush=True)
    return stats,pending,hits
if __name__=='__main__':
    for d,D in [(3,5),(4,5),(4,10),(5,2),(5,3),(5,5),(5,10),(6,3)]:
        run(2,d,D)
    _,pending,hits=run(1,2,16)
    assert ((2,4,1,5),(5,2,-1,3)) in hits and not pending
    _,pending,hits=run(1,3,2)
    assert any(row[0]==((2,1,1,2),(3,1,-1,0)) for row in pending)
    print('classical positive controls: one reconstructed, one retained as unresolved')
