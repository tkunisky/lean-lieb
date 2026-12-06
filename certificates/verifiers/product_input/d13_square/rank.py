"""Build and check a proposed linear combination of the marked rank columns of Theorem 5.7."""
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod
try:
    from gmpy2 import mpq as Q
except ImportError:
    from fractions import Fraction as Q

q, r = 13, 12

def masks(heights):
    runs=[]
    for j,h in enumerate(heights):
        if j==0 or heights[j-1]!=h:
            runs.append([])
        runs[-1].append(1<<j)
    suffixes=[[sum(run[k:]) for k in range(len(run),-1,-1)] for run in runs]
    return sorted(map(sum, product(*suffixes)))

def sector(contents,mask):
    return tuple(c for j,c in enumerate(contents) if mask & (1<<j))

@lru_cache(50000)
def high(s):
    return Q(prod(r+2*q-1+c for c in s),prod(range(r,r+len(s))))

@lru_cache(50000)
def gap(s):
    return high(s)-(-1)**len(s)*Q(prod(q-1+c for c in s),prod(range(q-len(s)+1,q+1)))

@lru_cache(150000)
def weight(j,s):
    rest=[c for c in s if c not in j]
    return Q(prod(c+1-x for c in j for x in rest),prod(c-x for c in j for x in rest))

def setup(heights):
    z=tuple(j-h for j,h in enumerate(heights,1))
    labels=masks(heights)
    parts={m:sector(z,m) for m in labels}
    bad=[m for m in labels if gap(parts[m])<0]
    assert all(len(parts[m])==q-1 for m in bad)
    return z,labels,parts,bad

def verify(heights,terms):
    z,labels,parts,bad=setup(heights)
    # Aggregate coefficients of the marked norms before evaluating them.
    costs={}
    for y,k,raw in terms:
        a=Q(raw)
        assert a>0 and y in bad and 0<k<q-1
        costs[y]=costs.get(y,0)-a
        f=a*Q(min(comb(q,k),comb(q,q-1-k)),comb(q-1,k))
        for m,j in parts.items():
            if len(j)==k and m&y==m:
                costs[m]=costs.get(m,0)+f*weight(j,parts[y])
    for m in costs:
        j=parts[m]
        costs[m]/=comb(q,len(j))*weight(j,z)*prod(len(z)-c for c in j)
    for mask in labels:
        s=parts[mask]
        paid=sum(w*weight(parts[m],s)*prod(2*q-len(s)+c for c in parts[m])
                 for m,w in costs.items() if m&mask==m)
        assert gap(s)>=paid,(heights,mask)
    return len(labels)

@lru_cache(80000)
def dim(shape):
    return prod(shape[i]-shape[j]+j-i for i,j in combinations(range(q),2))//prod(j-i for i,j in combinations(range(q),2))

def dimensions(heights,z,parts,bad):
    base=[sum(h>j for h in heights) for j in range(q)]
    def removed(mask):
        a=base.copy()
        for j,h in enumerate(heights):
            if mask>>j&1:a[h-1]-=1
        return a
    dmark={m:dim(tuple(removed(m))) for m in parts}
    dbad={}
    for y in bad:
        a=removed(y)
        a[-1]-=q-len(parts[y])
        dbad[y]=dim(tuple(a))
    return dmark,dbad

def verify_general(h,terms):
    import sys
    from pathlib import Path
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'core_signed'))
    from replay import signed
    z,labels,parts,bad=setup(h)
    dm,dy=dimensions(h,z,parts,bad)
    lower={}
    costs={}
    signs=[]
    def pay(j,v): costs[j]=costs.get(j,0)+v
    for key,wstr in terms:
        w=Q(wstr)
        assert w>0
        kind=key[0]
        if kind=='sign':
            j,minus=key[1:]
            assert j in parts and j
            signs.append((w,signed(q,z,parts[j],minus,[parts[s] for s in labels])))
            continue
        y,k=key[1:3]
        assert y in bad and 0<k<q-1
        js=[j for j in labels if j&y==j and len(parts[j])==k]
        if kind=='rank':
            pay(y,-w)
            f=w*Q(min(comb(q,k),comb(q,q-1-k)),comb(q-1,k))
            for j in js:pay(j,f*weight(parts[j],parts[y]))
        else:
            assert kind=='shared'
            ts=key[3]
            assert len(ts)==len(js) and all(isinstance(t,int) and t>=0 for t in ts) and sum(ts)>0
            lower[y]=lower.get(y,0)-w
            for j,t in zip(js,ts):
                g=marked(z,parts[j],parts[y])
                pay(j,w*Q(t*t*comb(q,k)*dy[y],sum(ts)**2*dm[j])/g)
    for j in costs:
        v=parts[j]
        costs[j]/=comb(q,len(v))*weight(v,z)*prod(len(z)-c for c in v)
    for i,s in enumerate(labels):
        a=parts[s]
        cost=lower.get(s,0)+sum(w*weight(parts[j],a)*prod(2*q-len(a)+c for c in parts[j]) for j,w in costs.items() if j&s==j)
        cost+=sum(w*Q(str(row[i])) for w,row in signs)
        assert gap(a)>=cost,(h,s,float(gap(a)-cost))
    return len(labels)

def marked(z,j,s):
    return weight(j,s)*Q(prod(2*q-len(s)+c for c in j),comb(q,len(j))*prod(len(z)-c for c in j))/weight(j,z)


def set_width(width):
    global q
    q=width
    high.cache_clear()
    gap.cache_clear()
    dim.cache_clear()
