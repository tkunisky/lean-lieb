"""Exact replay for signed tests on a marked strip of any size."""
from functools import lru_cache
from fractions import Fraction as Q
from math import comb, gcd, prod
from pathlib import Path
import json
import sys

wiki = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(wiki / 'd11_even'))
from residual import degree, factors, additions, hook, subs, vand

def shape_of(z):
    return tuple(sum(j-c >= i for j,c in enumerate(z,1)) for i in range(1,2-z[0]))

def remove(z, mark):
    shape = list(shape_of(z))
    for c in mark:
        shape[z.index(c)-c] -= 1
    return tuple(a for a in shape if a)

def contraction(q, mark, s):
    if not set(mark).issubset(s):
        return 0
    rest=tuple(y for y in s if y not in mark)
    numerator=prod(2*q-len(s)+x for x in mark)*prod(x+1-y for x in mark for y in rest)
    denominator=prod(q+x for x in mark)*prod(x-y for x in mark for y in rest)
    return Q(numerator,denominator)

@lru_cache(80000)
def expansion(q, p, s):
    co = []
    for k in subs(s):
        t = tuple(x+(x in k) for x in s)
        n = vand(t)*prod(q+p-len(s)+x if x in k else 1-q-x for x in s)
        if n:
            co.append((k,n))
    return co, vand(s)*prod(range(p-len(s)+1,p+1))

def signed(q, z, mark, minus, sectors):
    """The positive factor d(alpha)/(d(alpha-mark) C(q,k)) is suppressed."""
    p = q-len(mark)
    mu = remove(z,mark)
    nu = list(additions(mu,p))
    assert tuple(mark) in set(subs(z)) and mark
    assert len(set(minus)) == len(minus) and all(0<=i<len(nu) for i in minus)
    old = tuple(c for c in z if c not in mark)
    out = [(factors(mu,nu[i]),Q(degree(nu[i]),comb(sum(mu)+p,p)*degree(mu))) for i in minus]
    den = 1
    for f,pi in out:
        factor = pi.denominator*prod(f[c].denominator for c in old)
        den *= factor//gcd(den,factor)
    vals = {}
    if len(sectors) < len(z):
        needed = {()}
        for s in sectors:
            if set(mark).issubset(s):
                needed.update(subs(tuple(c for c in s if c not in mark)))
        labels = sorted(needed,key=len)
    else:
        labels = sorted(subs(old),key=len)
    for f,pi in out:
        part = {():pi.numerator*(den//pi.denominator)}
        for k in labels[1:]:
            c = k[0]
            part[k] = part[k[1:]]*f[c].numerator//f[c].denominator
        for k,v in part.items():
            vals[k] = vals.get(k,0)+v
    col = []
    for s in sectors:
        g = contraction(q,mark,s)
        if not g:
            col.append(0)
            continue
        t = tuple(c for c in s if c not in mark)
        co,d = expansion(q,p,t)
        total = sum(a*vals.get(k,0) for k,a in co)
        col.append(g*(comb(q,len(mark))-1+2*Q(total,den*d)))
    return col

def verify(q,r,z,terms):
    assert q==len(z) and len(set(z))==q
    sectors = tuple(subs(z))
    gap = [hook['gap'](q,r,s) for s in sectors]
    for mark,ix,w in terms:
        assert Q(w)>0
        col = signed(q,z,tuple(mark),ix,sectors)
        gap = [a-Q(w)*b for a,b in zip(gap,col)]
    assert gap[0]==0 and min(gap[1:])>0
    return len(sectors),min(gap[1:])

if __name__=='__main__':
    n = 0
    for line in Path(sys.argv[1]).read_text().splitlines():
        idx,z,terms = json.loads(line)
        size,_ = verify(12,11,tuple(z),terms)
        n += size
    print('verified sectors',n)
