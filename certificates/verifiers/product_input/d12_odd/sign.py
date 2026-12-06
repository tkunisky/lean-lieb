"""Signed one-box observables tuned to a negative near-full sector."""
from odd import *
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'d11_corner'))
from screen import dim,mixed_shape,removals,outputs,after,mixed,isqrt
import json


def setup(q,h):
    r=11
    shape=tuple(sum(a>=i for a in h) for i in range(1,max(h)+1))
    cells=list(removals(shape,q))
    S=[tuple(c for a,c in j) for j in cells]
    high=[Q(prod(r+2*q-1+c for c in s),prod(range(r,r+len(s)))) for s in S]
    H=[v-(-1)**len(s)*Q(prod(q-1+c for c in s),prod(range(q-len(s)+1,q+1))) for s,v in zip(S,high)]
    dims=[dim(q,mixed_shape(shape,q,q,j)) for j in cells]
    @lru_cache(None)
    def corner(c):
        j=cells[S.index((c,))]
        delta=after(shape,j)
        return list(outputs(delta,q-1)),dim(q,delta)*comb(2*q-2,q-1)
    @lru_cache(None)
    def masses(c,s):
        t=tuple(x for x in s if x!=c)
        return [mixed(q,q-1,t,pi,f) for nu,pi,f in corner(c)[0]]
    @lru_cache(None)
    def signs(c,y):
        return [j for j,m in enumerate(masses(c,y)) if m<0]
    def val(c,y,i,exact):
        s=S[i]
        if c not in s:return 0
        g=weight((c,),s)*Q(2*q-len(s)+c,q+c)
        if not g:return 0
        if exact:
            m=masses(c,s)
            return g*(q-1+2*sum(m[j] for j in signs(c,y)))
        b=1 if len(s)==1 else 1+isqrt(corner(c)[1]//dims[i])
        return g*(q+b)
    neg=[i for i,h in enumerate(H) if h<0]
    tags=[(j[0],S[i]) for j in S if len(j)==1 for i in neg if j[0] in S[i] and weight(j,S[i])]
    return S,high,H,tags,val


def solve(q,h):
    from scipy.optimize import linprog
    import numpy as np
    S,high,H,tags,val=setup(q,h)
    rows=[i for i in range(1,len(S))]
    accurate={i for i in rows if H[i]<0}
    a=np.array([[float(val(c,y,i,i in accurate)/high[i]) for c,y in tags] for i in rows])
    for _ in range(len(rows)+1):
        norms=np.max(abs(a),axis=0)
        lp=linprog([0]*len(tags)+[-1],A_ub=np.column_stack((a/norms,np.ones(len(rows)))),
                    b_ub=[float(H[i]/high[i]) for i in rows],bounds=[(0,None)]*len(tags)+[(None,None)],method='highs')
        if not lp.success:return
        if lp.x[-1]>1e-9:
            for den in [1000,10**6,10**10]:
                weights=[Q(float(x/n)).limit_denominator(den) for x,n in zip(lp.x[:-1],norms)]
                cert=[[c,y,str(w)] for (c,y),w in zip(tags,weights) if w]
                if replay(q,h,cert):return cert
        indices=[i for i,b in zip(rows,lp.ineqlin.marginals) if i not in accurate and b<-1e-12]
        if not indices:return
        for i in indices:
            accurate.add(i)
            a[i-1]=[float(val(c,y,i,True)/high[i]) for c,y in tags]


def replay(q,h,cert):
    S,high,H,tags,val=setup(q,h)
    assert all((c,tuple(y)) in tags and Q(w)>0 for c,y,w in cert)
    for i,v in enumerate(H):
        if sum(Q(w)*val(c,tuple(y),i,False) for c,y,w in cert)<=v:continue
        if sum(Q(w)*val(c,tuple(y),i,True) for c,y,w in cert)>v:return False
    return True


if __name__=='__main__':
    for line in Path(sys.argv[1]).read_text().splitlines():
        q,h,terms=json.loads(line)
        if terms is None:
            print(json.dumps([q,h,solve(q,h)]),flush=True)
