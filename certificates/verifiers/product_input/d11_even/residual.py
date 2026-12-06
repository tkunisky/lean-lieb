"""Verify one-box residual signs by the two subset expansions of core_residual/."""
import json,sys
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations
from math import comb,prod,gcd
from pathlib import Path
from check import here,subs,hook,text
sys.path.insert(0,str(here.parent/'core_pieri'))
from table import factors,additions

q,r=12,10
p=q-1

@lru_cache(100000)
def vand(s):
    return prod(b-a for a,b in combinations(s,2))

@lru_cache(150000)
def weights(s):
    # Expand the determinant of core_residual/ by rows, before summing the target masses.
    i=len(s)
    denom=vand(s)*prod(range(p-i+1,p+1))
    out=[]
    for k in subs(s):
        a=set(k)
        shifted=tuple(c+(c in a) for c in s)
        n=vand(shifted)*prod(q+p-i+c if c in a else 1-q-c for c in s)
        if n:out.append((k,n))
    return out,denom

@lru_cache(6000)
def degree(a):
    s=tuple(x+len(a)-i for i,x in enumerate(a,1))
    from math import factorial
    return factorial(sum(a))*prod(x-y for x,y in combinations(s,2))//prod(factorial(x) for x in s)

def signed_cut(z,c,ix,S,shape):
    j=z.index(c)+1
    mu=tuple(x-(i==j-c) for i,x in enumerate(shape,1) if x-(i==j-c)>0)
    ind=comb(sum(mu)+p,p)*degree(mu)
    nus=list(additions(mu,p))
    assert len(ix)==len(set(ix)) and all(0<=j<len(nus) for j in ix)
    # Aggregate the probability-weighted products of f_nu at all required K.
    relevant=[tuple(x for x in s if x!=c) for s in S if c in s]
    labels=sorted(relevant,key=len)
    assert labels[0]==()
    ids={s:j for j,s in enumerate(labels)}
    parent=[ids[k[1:]] for k in labels[1:]]
    nodes=[k[0] for k in labels[1:]]
    old=tuple(x for x in z if x!=c)
    terms=[]
    den=1
    for j in ix:
        nu=nus[j]
        f=factors(mu,nu)
        pi=F(degree(nu),ind)
        d=pi.denominator*prod(f[x].denominator for x in old)
        den=den//gcd(den,d)*d
        terms.append((f,pi))
    total=[0]*len(labels)
    for f,pi in terms:
        a=[pi.numerator*(den//pi.denominator)]
        for par,x in zip(parent,nodes):
            a.append(a[par]*f[x].numerator//f[x].denominator)
        total=[x+y for x,y in zip(total,a)]
    sums=dict(zip(labels,total))
    result=[]
    for s in S:
        if c not in s:
            result.append(F(0))
            continue
        t=tuple(x for x in s if x!=c)
        co,d=weights(t)
        mass=F(sum(a*sums[k] for k,a in co),d*den)
        g=F(2*q-len(s)+c,q+c)*prod(F(c+1-x,c-x) for x in t)
        result.append(g*((q-1)+2*mass))
    return result

def verify(z,terms):
    S=list(subs(z))
    H=[hook['gap'](q,r,s) for s in S]
    shape=tuple(sum(j-x>=i for j,x in enumerate(z,1)) for i in range(1,2-z[0]))
    for c,ix,w in terms:
        w=F(w)
        assert w>0 and c in z and c+1 not in z
        col=signed_cut(z,c,ix,S,shape)
        H=[x-w*y for x,y in zip(H,col)]
    assert H[0]==0 and min(H[1:])>0,(z,min(H))
    return len(S),min(H[1:])

if __name__=='__main__':
    records=[(tuple(z),ts) for z,ts in map(json.loads,text('d11_product/d11_w12_parity.jsonl.gz').splitlines())]
    assert len(records)==len(dict(records))==802
    if len(sys.argv)>1:records=records[int(sys.argv[1]):int(sys.argv[2])]
    least=None;count=0
    for j,(z,terms) in enumerate(records,1):
        sectors,gap=verify(z,terms)
        least=min(least,gap) if least is not None else gap
        count+=sectors
        if j%100==0 or j==len(records):
            print('types',j,'sectors',count,'least nonempty gap',least,flush=True)
