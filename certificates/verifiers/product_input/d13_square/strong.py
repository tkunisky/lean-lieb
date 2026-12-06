"""Combine pair ranks, shared Schmidt budgets and signed residual trace bounds."""
import argparse
import ctypes as ct
import json
from math import comb
from pathlib import Path
import sys
import numpy as np
from scipy.optimize import linprog
import rank
from rank import q,gap,high,setup,Q,dimensions,verify_general

wiki=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(wiki/'core_signed'))
from discover import table as residual_table

def search(h,lib,maxk):
    z,labels,parts,bad=setup(h)
    idx={s:i for i,s in enumerate(labels)}
    n=len(labels)
    def ints(v):return (ct.c_int*len(v))(*v)
    def ptr(v):return v.ctypes.data_as(ct.POINTER(ct.c_double))
    hi=np.array([float(high(parts[s])) for s in labels])
    rhs=np.array([float(gap(parts[s]))/v for s,v in zip(labels,hi)])[1:]
    a=np.zeros((n,len(bad)*(q-2)))
    lib.rank_table(len(z),ints(z),n,ints(labels),len(bad),ints(bad),ptr(a))
    g=np.zeros((n,n))
    lib.norms_table(len(z),ints(z),n,ints(labels),ptr(g))
    dm,dy=dimensions(h,z,parts,bad)
    cols=[];keys=[];seen=set()
    def add(key,col):
        if key in seen:return False
        if col[1:].min()>=-1e-12:return False
        seen.add(key);keys.append(key);cols.append(col[1:])
        return True
    for j in range(a.shape[1]):add(('rank',bad[j//(q-2)],1+j%(q-2)),a[:,j])
    budget=[]
    for y in bad:
        i=idx[y]
        for k in range(1,q-1):
            js=[j for j in labels if j&y==j and len(parts[j])==k]
            ix=np.array([idx[j] for j in js])
            ratio=np.array([dm[j]/dy[y] for j in js])*g[i,ix]/comb(q,k)
            budget.append((y,k,i,ix,ratio))
    scaled=g/hi[:,None]
    def shared(b,ts):
        y,k,i,ix,ratio=b
        t=np.array(ts)/sum(ts)
        col=scaled[:,ix]@(t**2/ratio)
        col[i]-=1/hi[i]
        return add(('shared',y,k,tuple(ts)),col)
    def quantize(t):
        return tuple(int(v) for v in np.round(10000*t/max(t)))
    tabs=[]
    def signs(j,g0,tab,neg):
        return add(('sign',j,tuple(map(int,neg))),(comb(q,len(parts[j]))-1)*g0+2*tab[:,neg].sum(axis=1))
    def optimize():
        for iteration in range(36):
            m=np.array(cols).T
            norm=np.abs(m).max(axis=0)
            lp=linprog([0]*len(cols)+[-1],A_ub=np.column_stack((m/norm,np.ones(n-1))),b_ub=rhs,
                       bounds=[(0,None)]*len(cols)+[(None,1)],method='highs')
            if not lp.success:return
            if lp.x[-1]>1e-9:
                return [[key,str(Q(str(w/v)))] for key,w,v in zip(keys,lp.x[:-1],norm) if w>1e-12]
            state=np.r_[0,-lp.ineqlin.marginals]
            mval=state@scaled
            any_added=False
            for b in budget:
                y,k,i,ix,ratio=b
                if state[i]<1e-12:continue
                t=ratio/np.maximum(mval[ix],1e-150)
                if (state[i]/hi[i])*sum(t)>1+1e-8:
                    any_added|=shared(b,quantize(t))
            for j,g0,tab in tabs:
                vals=state@tab
                neg=np.flatnonzero(vals<0)
                if (comb(q,len(parts[j]))-1)*(state@g0)+2*vals[neg].sum() < -1e-13:
                    any_added|=signs(j,g0,tab,neg)
            if not any_added:return
    if not cols:return
    if maxk==0:
        return optimize()
    ss=[parts[s] for s in labels]
    for k in range(1,maxk+1):
        for j in labels:
            if len(parts[j])!=k:continue
            g0,tab=residual_table(q,z,parts[j],ss)
            g0/=hi;tab/=hi[:,None]
            for y in bad:signs(j,g0,tab,np.flatnonzero(tab[idx[y]]<0))
            tabs.append((j,g0,tab))
        t=optimize()
        if t:return t

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('lib');parser.add_argument('cases',type=Path);parser.add_argument('out',type=Path)
    parser.add_argument('--signs',type=int,default=0);parser.add_argument('--verify',action='store_true')
    parser.add_argument('--width',type=int,default=13)
    args=parser.parse_args()
    q=args.width
    rank.set_width(q)
    lib=ct.CDLL(args.lib)
    lib.set_width(q)
    passed=0
    with args.out.open('w') as f:
        for i,line in enumerate(args.cases.read_text().splitlines(),1):
            h=tuple(map(int,line.split()))
            t=search(h,lib,args.signs)
            if t:
                if args.verify:verify_general(h,t)
                passed+=1
            print(json.dumps([h,t],separators=(',',':')),file=f,flush=True)
            if i%10==0:print('tested',i,'proposed',passed,'open',i-passed,flush=True)
        print('finished',i,'proposed',passed,'open',i-passed,flush=True)
