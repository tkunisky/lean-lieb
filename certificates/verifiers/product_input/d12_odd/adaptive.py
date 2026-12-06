"""Exact rational certificate from adaptive residual signs and marked rank bounds."""
from extra import data
from sign import *
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'core_residual'))
from marked import mass_table,column
from scipy.optimize import linprog
import numpy as np


def search(q,h):
    shape=tuple(sum(a>=i for a in h) for i in range(1,max(h)+1))
    cells=list(removals(shape,q))
    labels=[tuple(c for a,c in s) for s in cells]
    S,high,H,cs=data(q,h,(1,2,3))
    assert labels==S
    scales=high[1:]
    cuts={('rank',s,k):col[1:] for (s,k),col in cs.items()}
    tables={}
    for j in cells:
        if len(j)==1:
            norms,rows=mass_table(shape,q,cells[1:],j)
            a=np.array([[float(v/t) for v in row] for t,row in zip(scales,rows)])
            tables[j[0][1]]=norms,rows,a
    for _ in range(80):
        a=np.array([[float(x/y) for x,y in zip(col,scales)] for col in cuts.values()])
        norms=np.max(abs(a),axis=1)
        lp=linprog([float(x/y) for x,y in zip(H[1:],scales)],A_ub=-(a.T/norms).T,b_ub=np.zeros(len(a)),
                    A_eq=[np.ones(len(scales))],b_eq=[1],method='highs')
        if not lp.success:return
        if lp.fun>1e-9:
            for den in [10**3,10**6,10**10]:
                weights=[Q(float(-w/n)).limit_denominator(den) for w,n in zip(lp.ineqlin.marginals,norms)]
                if all(v>=sum(w*col[i] for w,col in zip(weights,cuts.values()) if w) for i,v in enumerate(H[1:])):
                    return [[*tag,str(w)] for tag,w in zip(cuts,weights) if w]
        old=len(cuts)
        for c,(ns,rs,m) in tables.items():
            v=lp.x@m
            ids=tuple(int(i) for i in np.where(v<0)[0])
            if sum(abs(v))>q*sum(v)+1e-14:
                cuts['sign',c,ids]=column(q,1,ns,rs,ids)
        if len(cuts)==old:return


if __name__=='__main__':
    for line in Path(sys.argv[1]).read_text().splitlines():
        q,h,terms=json.loads(line)
        if terms is None:
            print(json.dumps([q,h,search(q,h)]),flush=True)
