"""Repair a negative near-full removal by its one-box rank bound."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb,prod
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'core_residual'))
from projectors import weight


def strips(heights):
    shape=tuple(sum(h>=i for h in heights) for i in range(1,1+max(heights)))
    for ls in product(*(range(a-b+1) for a,b in zip(shape,shape[1:]+(0,)))):
        yield tuple(sorted(j-i for i,(a,l) in enumerate(zip(shape,ls),1) for j in range(a-l+1,a+1)))


def data(heights,r):
    q=len(heights)
    S=list(strips(heights))
    Z=max(S,key=len)
    high=[Q(prod(r+2*q-1+c for c in s),prod(range(r,r+len(s)))) for s in S]
    gap=[v-(-1)**len(s)*Q(prod(q-1+c for c in s),prod(range(q-len(s)+1,q+1))) for v,s in zip(high,S)]
    @lru_cache(None)
    def g(j):
        den=comb(q,len(j))*weight(j,Z)
        return [weight(j,s)*prod(Q(2*q-len(s)+c,q-c) for c in j)/den if set(j)<=set(s) else Q(0) for s in S]
    def cut(y,k):
        j=len(y)
        terms=[(weight(z,y)*Q(min(comb(q,k),comb(q,j-k)),comb(j,k)),g(z))
               for z in S if len(z)==k and set(z)<=set(y)]
        return [sum(w*v[i] for w,v in terms)-b for i,b in enumerate(g(y))]
    return S,high,gap,cut


def solve(h,r):
    S,high,gap,cut=data(h,r)
    neg=[s for s,v in zip(S,gap) if v<0]
    assert neg
    cols=[(s,k,cut(s,k)) for s in neg for k in [1]]
    # Each bad strip is repaired at its own sector while all other repairs cost a little there.
    from scipy.optimize import linprog
    import numpy as np
    a=np.array([[float(v/scale) for v,scale in zip(col[1:],high[1:])] for s,k,col in cols])
    norm=np.max(abs(a),axis=1)
    lp=linprog([-1]+[0]*len(cols),A_ub=np.column_stack([np.ones(len(high)-1),(a.T/norm)]),
               b_ub=[float(v/scale) for v,scale in zip(gap[1:],high[1:])],bounds=[(None,None)]+[(0,None)]*len(cols),method='highs')
    if not lp.success or lp.x[0]<1e-9:
        return
    for den in (10**3,10**6,10**10,10**15):
        coeff=[Q(float(x/n)).limit_denominator(den) for x,n in zip(lp.x[1:],norm)]
        if all(v>=sum(c*col[i] for c,(_,_,col) in zip(coeff,cols)) for i,v in enumerate(gap)):
            return [(s,k,str(c)) for c,(s,k,col) in zip(coeff,cols) if c]


if __name__=='__main__':
    import json
    from enumerate_types import bad
    here=Path(__file__).resolve().parent
    with (here/'certificates.jsonl').open('w') as out:
        for q in [11,13]:
            count=miss=0
            for h in bad(q,10):
                terms=solve(h,10)
                if terms:
                    print(json.dumps([h,terms],separators=(',',':')),file=out,flush=True)
                    count+=1
                else:
                    miss+=1
                    print('unresolved',h,flush=True)
            print('width',q,'passed',count,'unresolved',miss,flush=True)
