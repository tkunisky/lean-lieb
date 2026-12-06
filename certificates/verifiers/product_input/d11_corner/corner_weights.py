"""Mix signs at distinct corners, using exact entries only where needed."""
from screen import *
from fractions import Fraction as Q


def columns(q,z,r=10):
    h=[j-c for j,c in enumerate(z,1)]
    shape=tuple(sum(a>=i for a in h) for i in range(1,max(h)+1))
    top,rows=stripdata(q,r,shape)
    costs=[]
    infos=[]
    for j in removals(shape,1):
        if not j:continue
        c=j[0][1]
        residual=after(shape,j)
        dims=dim(q,residual)*comb(2*q-2,q-1)
        v=list(entries(shape,q,top,j))
        tr=sum(abs(a) for _,a,_,_ in v)
        if tr<=q:continue
        neg=[(pi,f) for nu,a,pi,f in v if a<0]
        gfull=weight((c,),z)*Q(q+c,q+c)
        H=next(v for s,v,dm in rows if len(s)==q)
        t=-H/(gfull*(tr-q))
        infos.append((c,t,neg))
        col=[]
        for s,H,dm in rows:
            if not H or c not in s or len(s)==q:
                col.append((0,0));continue
            g=weight((c,),s)*Q(2*q-len(s)+c,q+c)
            B=1 if len(s)==1 else 1+isqrt(dims//dm)
            col.append((t*g/H,q+B))
        costs.append(col)
    return rows,infos,costs


def solve(q,z):
    from scipy.optimize import linprog
    import numpy as np
    rows,infos,cs=columns(q,z)
    idx=[i for i in range(len(rows)) if any(col[i][0]*col[i][1]>1 for col in cs)]
    vals=[[g*b for i in idx for g,b in [col[i]]] for col in cs]
    if not vals:return
    def feasible():
        if not idx:return [str(int(i==0)) for i in range(len(vals))]
        a=np.array(vals,dtype=float).T
        lp=linprog([0]*len(vals)+[1],A_ub=np.column_stack([a,-np.ones(len(idx))]),b_ub=np.zeros(len(idx)),
                   A_eq=[[1]*len(vals)+[0]],b_eq=[1],bounds=[(0,None)]*len(vals)+[(None,None)],method='highs')
        if not lp.success or lp.fun>1.0000000001:return
        for den in [100,10000,1000000,10000000000]:
            w=[Q(float(x)).limit_denominator(den) for x in lp.x[:-1]]
            w=[x/sum(w) for x in w]
            if all(sum(x*v[j] for x,v in zip(w,vals))<=1 for j in range(len(idx))):
                return [str(x) for x in w]
    w=feasible()
    if w:return [(c,s) for (c,t,n),s in zip(infos,w) if Q(s)]
    for j,i in enumerate(idx):
        s=rows[i][0]
        for l,(c,t,neg) in enumerate(infos):
            g,b=cs[l][i]
            if not g:continue
            left=tuple(x for x in s if x!=c)
            vals[l][j]=g*(q-1+2*sum(mixed(q,q-1,left,pi,f) for pi,f in neg))
    w=feasible()
    if w:return [(c,s) for (c,t,n),s in zip(infos,w) if Q(s)]


if __name__=='__main__':
    import json,os
    from concurrent.futures import ProcessPoolExecutor
    def job(line):
        z=tuple(map(int,line.split('|')[0].split()))
        return [z,solve(12,z)]
    lines=[l for l in Path(sys.argv[1]).read_text().splitlines() if 'unresolved' in l]
    with ProcessPoolExecutor(max_workers=int(sys.argv[2])) as pool:
        for item in pool.map(job,lines,chunksize=1):print(json.dumps(item),flush=True)
