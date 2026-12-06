"""Literal small refined projectors checked against the proposed mixed spectrum."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import reduce
from itertools import permutations,product
from math import comb,factorial,gcd,prod


def character(s,p):
    if len(s)<=1:return 1
    if s==(2,1):return sum(i==j for i,j in enumerate(p))-1
    assert max(s)==1
    return (-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:])


def projector(s,slots,n):
    result={}
    m=len(slots)
    f=character(s,tuple(range(m)))
    for p in permutations(range(m)):
        g=list(range(n))
        for i,j in enumerate(p):g[slots[i]]=slots[j]
        x=F(f*character(s,p),factorial(m))
        if x:result[tuple(g)]=x
    return result


def multiply(a,b):
    out=Counter()
    for p,x in a.items():
        for q,y in b.items():out[tuple(p[j] for j in q)]+=x*y
    return {g:v for g,v in out.items() if v}


def dimension(s,d):
    s=tuple(s)+(0,)*(d-len(s))
    return prod(F(s[i]-s[j]+j-i,j-i) for i in range(d) for j in range(i+1,d))


def predicted(a,mu,q,d):
    t=sum(a); k=t-sum(mu);B=a[0]
    J={j-i for i,h in enumerate(a,1) for j in range((mu+(0,)*len(a))[i-1]+1,h+1)}
    complement=tuple(B-x for x in reversed(a+(0,)*(d-len(a))))
    hist=Counter()
    for lower in product(*(range(x-y+1) for x,y in zip(complement,complement[1:]))):
        if sum(lower)>q:continue
        nu=tuple(x+y for x,y in zip(complement,(q-sum(lower),)+lower))
        X={B-d-(j-i) for i,(b,h) in enumerate(zip(complement,nu),1) for j in range(b+1,h+1)}
        w=prod(F(x+1-y,x-y) for x in J for y in X-J) if J<=X else 0
        eigenvalue=dimension(a,d)*w/(dimension(mu,d)*comb(q,k))
        hist[eigenvalue]+=dimension(nu,d)*character(mu,tuple(range(sum(mu))))
    hist[0]+=d**(t+q)-sum(hist.values())
    return hist


def check(a,mu,q,d):
    t=sum(a);k=t-sum(mu);n=t+q
    P=reduce(multiply,[projector(a,range(t),n),projector(mu,range(t-k),n),
                       projector((k,),range(t-k,t),n),projector((q,),range(t,n),n)])
    swap=list(range(n))
    for i in range(k):swap[t-k+i],swap[t+i]=swap[t+i],swap[t-k+i]
    operator=multiply(multiply(P,{tuple(swap):1}),P)
    den=reduce(lambda x,y:x*y//gcd(x,y),(v.denominator for v in operator.values()),1)
    coeffs=[(p,int(v*den)) for p,v in operator.items()]
    words=list(product(range(d),repeat=n))
    blocks=defaultdict(list)
    for w in words:blocks[tuple(w[:t].count(i)-w[t:].count(i) for i in range(d))].append(w)
    ids={w:(s,j) for s,ws in blocks.items() for j,w in enumerate(ws)}
    mats={s:[Counter() for w in ws] for s,ws in blocks.items()}
    for w in words:
        for p,x in coeffs:
            v=tuple(w[i] for i in p)
            s,i=ids[w[:t]+v[t:]];ss,j=ids[v[:t]+w[t:]]
            assert s==ss
            mats[s][i][j]+=x
    hist=predicted(a,mu,q,d)
    roots=sorted(v*den for v in hist)
    assert all(v.denominator==1 for v in roots if isinstance(v,F))
    roots=list(map(int,roots)); traces=[0]*len(roots)
    for m in mats.values():
        for j in range(len(m)):
            v=[int(i==j) for i in range(len(m))]
            for u,root in enumerate(roots):
                traces[u]+=v[j]
                v=[sum(w*v[col] for col,w in row.items())-root*v[i] for i,row in enumerate(m)]
            assert not any(v)
    for u,total in enumerate(traces):
        assert total==sum(weight*prod(v*den-x for x in roots[:u]) for v,weight in hist.items())
    print(a,mu,'short',q,'colors',d,'spectrum',sorted((str(s),int(m)) for s,m in hist.items() if m))


if __name__=='__main__':
    for d,q in [(2,2),(3,2),(2,3),(3,3)]:
        for mu in [(2,),(1,1),(1,)]:check((2,1),mu,q,d)
