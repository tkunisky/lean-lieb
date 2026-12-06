"""Search shared-budget and residual-sign combinations and replay them exactly."""
from pathlib import Path
import itertools
import json
import sys
from fractions import Fraction as Q
from math import comb,prod
import numpy as np
from scipy.optimize import linprog
from prices import table as base_table, sectors
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'core_signed'))
from discover import table as sign_table

from recheck import verify, replay

def find(z,maxk):
    q=len(z)
    S=list(sectors(z))[1:]
    rhs,scale,A=base_table(z,True)
    hi=np.array(list(map(float,scale)))
    h=np.array(list(map(float,rhs)))/hi
    matrix=np.array(A,dtype=float)/hi[:,None]
    desc=[(i,()) for i in range(matrix.shape[1])]
    cols=list(matrix.T)
    tabs=[]
    def add(j,g,B,ix):
        d=(j,ix)
        if d in desc:return False
        desc.append(d)
        cols.append((comb(q,len(j))-1)*g+2*B[:,ix].sum(axis=1))
        return True
    def search(adapt):
        for _ in range(40):
            a=np.array(cols).T
            norm=np.maximum(np.max(abs(a),axis=0),1e-60)
            lp=linprog([0]*len(cols)+[-1],A_ub=np.column_stack((a/norm,np.ones(len(h)))),
                       b_ub=h,bounds=[(0,None)]*len(cols)+[(None,None)],method='highs')
            if not lp.success:return
            if lp.x[-1]>1e-8:
                terms=[[j,ix,str(Q(str(x/n)))] for (j,ix),x,n in zip(desc,lp.x[:-1],norm) if x>1e-10]
                if verify(z,terms)>=0:return terms
            if not adapt:return
            y=-lp.ineqlin.marginals
            more=False
            for j,g,B in tabs:
                v=y@B
                if (comb(q,len(j))-1)*(y@g)+2*v[v<0].sum() < -1e-12:
                    more|=add(j,g,B,tuple(map(int,np.where(v<0)[0])))
            if not more:return
    result=search(False)
    if result:return result
    for k in range(1,maxk+1):
        for j in S:
            if len(j)!=k:continue
            g,B=sign_table(q,z,j,S)
            g,B=g/hi,B/hi[:,None]
            tabs.append((j,g,B))
            add(j,g,B,tuple(map(int,np.where(B[-1]<0)[0])))
            result=search(False)
            if result:return result
        result=search(True)
        if result:return result

def min_order(z):
    return len(z)+132+sum(j-x for j,x in enumerate(z,1) if j>12)

if __name__=='__main__':
    src,dst=map(Path,sys.argv[1:3])
    q=int(sys.argv[3])
    known=set()
    if dst.exists():known={tuple(json.loads(l)[0]) for l in dst.read_text().splitlines()}
    if len(sys.argv)>4 and sys.argv[4]=='verify':
        replay(src,dst)
        sys.exit()
    zs=sorted({tuple(map(int,l.split())) for l in src.read_text().splitlines() if len(l.split())==q}-known,
              key=lambda z:(min_order(z),prod(len(list(g))+1 for k,g in itertools.groupby(enumerate(z),lambda p:p[1]-p[0]))))
    with dst.open('a') as out:
        for i,z in enumerate(zs,1):
            t=find(z,3)
            if t:
                print(json.dumps([z,t],separators=(',',':')),file=out,flush=True)
                known.add(z)
            else:print('open',min_order(z),z,flush=True)
            if i%20==0:print('new tests',i,'through minimum order',min_order(z),'certified total',len(known),flush=True)
    print('finished',len(zs),'tests; certified total',len(known),flush=True)
