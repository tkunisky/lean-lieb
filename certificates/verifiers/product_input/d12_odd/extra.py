"""Combine marked comparisons at several slot counts on the remaining types."""
from odd import *
import json


def data(q,h,ks):
    r=11;b=len(h);S=list(strips(h));top=max(S,key=len)
    high=[Q(prod(r+2*q-1+c for c in s),prod(range(r,r+len(s)))) for s in S]
    H=[v-(-1)**len(s)*Q(prod(q-1+c for c in s),prod(range(q-len(s)+1,q+1))) for s,v in zip(S,high)]
    @lru_cache(None)
    def g(j):
        den=comb(q,len(j))*weight(j,top)
        jset=set(j)
        return [weight(j,s)*prod(Q(2*q-len(s)+c,b-c) for c in j)/den if jset<=set(s) else 0 for s in S]
    cols={}
    for y,v in zip(S,H):
        if v>=0:continue
        for k in ks:
            tags=[(weight(j,y)*Q(min(comb(q,k),comb(q,len(y)-k)),comb(len(y),k)),g(j))
                    for j in S if len(j)==k and set(j)<=set(y)]
            cols[y,k]=[sum(w*gg[i] for w,gg in tags)-x for i,x in enumerate(g(y))]
    return S,high,H,cols


def solve(q,h):
    from scipy.optimize import linprog
    import numpy as np
    for ks in [(1,2),(1,2,3,q-2),tuple(range(1,q-1))]:
        S,hi,H,cs=data(q,h,ks)
        m=np.array([[float(x/v) for v,x in zip(hi[1:],col[1:])] for col in cs.values()]).T
        norms=np.max(abs(m),axis=0)
        lp=linprog([0]*len(cs)+[-1],A_ub=np.column_stack((m/norms,np.ones(len(m)))),
                b_ub=[float(x/v) for x,v in zip(H[1:],hi[1:])],bounds=[(0,None)]*len(cs)+[(None,None)],method='highs')
        if not lp.success or lp.x[-1]<1e-10:continue
        for den in [1000,10**6,10**10]:
            weights=[Q(float(x/n)).limit_denominator(den) for x,n in zip(lp.x[:-1],norms)]
            if all(v>=sum(w*col[i] for w,col in zip(weights,cs.values()) if w) for i,v in enumerate(H)):
                return [[s,k,str(w)] for (s,k),w in zip(cs,weights) if w]


if __name__=='__main__':
    import ast
    from concurrent.futures import ProcessPoolExecutor
    def job(l):
        _,q,h=l.split(maxsplit=2)
        q=int(q);h=ast.literal_eval(h)
        return [q,h,solve(q,h)]
    with ProcessPoolExecutor(max_workers=2) as pool:
        jobs=[l for l in Path(sys.argv[1]).read_text().splitlines() if l.startswith('unresolved')]
        for result in pool.map(job,jobs,chunksize=1):print(json.dumps(result),flush=True)
