from itertools import product
from collections import defaultdict,Counter

TYPES=[(1,0,0),(2,0,2),(3,0,2),(4,0,3),(5,0,4),(1,1,2),(2,1,3),(1,2,4)] # v, odd exponent, cost
SIGNS=[(1,1,-1),(1,-1,1),(1,-1,-1)]
# q=0, t=1, z=2. 3,4 denote arbitrary distinct nonreceiver odd primes.
def endpoints(q,even):
    return [(v,a,c,r) for v,a,c in TYPES for r in ([-1] if not a else [i for i in range(5) if i not in (q,even)])]

def edge_options(q,t,x,y,even,high):
    if q==t:return [(0,0,'diagonal')]
    if t==even:return [(0,y[0]-x[0],'2')]
    # All hit orders with cost <=4, plus never. Orders 1/2 equivalent.
    labels={e[3] for e in (x,y) if e[1] and e[3]!=t}
    orders=[(1,-1,0),(2,-1,0),(3,-1,0),(4,-1,0),(5,-1,0)]
    orders += [(v,r,a) for r in labels for v,a in [(0,1),(1,1),(2,1),(0,2),(1,2)]]
    if not high:orders += [(0,-1,0),(99,-1,0)] # always or never
    out=[]
    for v,r,a in orders:
        hx=x[0]>=v and (a==0 or (x[3]==r and x[1]>=a))
        hy=y[0]>=v and (a==0 or (y[3]==r and y[1]>=a))
        if high and hx==hy:continue # unique useful edge MUST affect row (else ordinary theorem)
        ax=x[1] if x[3]==t else 0;ay=y[1] if y[3]==t else 0
        # lambda coefficient and constant; neutral order cancels automatically
        A=int(hy)-int(hx); B=ay*hy-ax*hx
        if not high:B+=A;A=0
        out.append((A,B,(v,r,a)))
    return out

def makepairs(q,even):
    out=defaultdict(set)
    for x,y in product(endpoints(q,even),repeat=2):
        c=x[2]+y[2]
        if c>4:continue
        v,w=x[0],y[0];m=2**(min(v,w)+1);r=0 if v==w else m//2
        # preserve endpoint structure; no odd difference constraints yet
        for es in product(*(edge_options(q,t,x,y,even,(q,t)==(0,1)) for t in range(3))):
            d=tuple((e[0],e[1]) for e in es)
            out[(c,d,m,r,x,y)].add(tuple(e[2] for e in es))
    return [(c,d,m,r,x,y,es) for (c,d,m,r,x,y),es in out.items()]

def solve(even):
    P=[makepairs(q,even) for q in range(3)]
    print('pairs',even,[len(p) for p in P],flush=True)
    found=[];counts=Counter()
    for s in SIGNS:
        for p,z in product(P[0],P[2]):
            if p[0]+z[0]>6:continue
            # row1 affine lambda
            A=s[1]*s[0]*p[1][1][0];B=s[1]*(s[0]*p[1][1][1]+s[2]*z[1][1][1])
            assert A in [-1,1]
            for y in P[1]:
                if p[0]+y[0]+z[0]>6:continue
                D0=s[0]*(s[1]*y[1][0][1]+s[2]*z[1][0][1]);D2=s[2]*(s[0]*p[1][2][1]+s[1]*y[1][2][1])
                if D0<=0 or D0%p[2]!=p[3] or D2<=0 or D2%z[2]!=z[3]:continue
                # if A=-1, then lambda<=B-2; otherwise any residue >=2 and D1>0
                if A<0 and not any((A*l+B)>0 and (A*l+B)%y[2]==y[3] for l in range(2,max(2,B))):continue
                if A>0: L=(y[3]-B)%y[2]
                else:L=(B-y[3])%y[2]
                found.append((s,p,y,z,D0,D2,A,B,L));counts[(s,p[0],y[0],z[0],D0,D2,A,B,y[2],L)]+=1
    print('survivors',len(found),'compressed',len(counts),flush=True)
    for k,v in sorted(counts.items()):print(k,v)
    return found
def audit(even,found):
    for s,p,y,z,D0,D2,A,B,L in found:
        assert (s,D0,D2,A,y[2],y[3])==((1,-1,-1),2,2,1,4,0)
        assert B in (-1,0) and L==-B
        for op,oy,oz in product(p[6],y[6],z[6]):
            if even==-1:
                assert p[4:6]==((2,1,3,2),(1,0,0,-1))
                assert z[4:6]==((2,1,3,0),(1,0,0,-1))
                assert op[2]==oz[0]==(2,-1,0)
            elif even==0:
                if p[4][1]:
                    assert p[4]==(2,1,3,2) and op[2]==(2,-1,0)
                    assert op[1] in [(2,-1,0),(0,2,1),(1,2,1),(2,2,1)]
                else:assert op[1] in [(2,-1,0),(3,-1,0)]
            else:
                assert op[1] in [(2,-1,0),(3,-1,0)]
                assert oz[0] in [(2,-1,0),(3,-1,0)]

def factor(n):
    out={};d=2
    while d*d<=n:
        while n%d==0:out[d]=out.get(d,0)+1;n//=d
        d+=1
    if n>1:out[n]=1
    return out

def verify_small_bases():
    for q,d,excluded in [(2,8,set()),(2,20,{5}),(5,8,set()),(17,8,set())]:
        f=factor(q**d-1)
        for t,a in f.items():
            if t==2 or t in excluded or pow(q,2,t)==1:continue
            assert a==1,(q,d,t,a)
        print(q,d,f)

if __name__=='__main__':
    for e,n in [(-1,2),(0,14),(2,14)]:
        found=solve(e);assert len(found)==n;audit(e,found)
    verify_small_bases();print('ALL CHECKS PASSED')
