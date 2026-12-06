"""Search for signed-observable certificates, then replay proposals exactly."""
from pathlib import Path
from fractions import Fraction as Q
from math import comb,prod
import argparse, ast, json
import numpy as np
from scipy.optimize import linprog
from replay import additions, contraction, degree, factors, remove, subs, verify

def table(q,z,mark,sectors):
    p = q-len(mark)
    mu = remove(z,mark)
    outputs = list(additions(mu,p))
    left = tuple(x for x in z if x not in mark)
    labels = sorted(subs(left),key=len)
    ix = {s:i for i,s in enumerate(labels)}
    fs = [factors(mu,o) for o in outputs]
    f = {x:np.array([float(v[x]) for v in fs]) for x in left}
    probs = np.array([degree(o)/(comb(sum(mu)+p,p)*degree(mu)) for o in outputs])
    symbols = np.empty((len(labels),len(outputs)))
    symbols[0] = probs
    for t in labels[1:]:
        symbols[ix[t]] = symbols[ix[t[1:]]]*f[t[0]]
    mixed = np.zeros((len(sectors),len(outputs)))
    norms = np.zeros(len(sectors))
    for i,s in enumerate(sectors):
        g = float(contraction(q,mark,s))
        norms[i] = g
        if not g:
            continue
        t = tuple(c for c in s if c not in mark)
        from replay import expansion
        co,d = expansion(q,p,t)
        rows = [ix[a] for a,v in co]
        weights = np.array([v/d for a,v in co])
        mixed[i] = (weights@symbols[rows])*g
    return norms,mixed

def find(q,r,z,maxk):
    sectors = list(subs(z))[1:]
    scale = np.array([prod((r+2*q-1+c)/(r+i) for i,c in enumerate(s)) for s in sectors])
    h = np.array([1-(-1)**len(s)*prod(q-1+c for c in s)/prod(range(q-len(s)+1,q+1))/v
                  for s,v in zip(sectors,scale)])
    cols, desc, tabs = [], [], []
    def add(mark,g,B,minus):
        key = (mark,minus)
        if key in desc:
            return False
        cut = (comb(q,len(mark))-1)*g+2*B[:,minus].sum(axis=1)
        cols.append(cut)
        desc.append(key)
        return True
    for k in range(1,maxk+1):
        for mark in sectors:
            if len(mark)!=k:
                continue
            G,B = table(q,z,mark,sectors)
            g,B = G/scale,B/scale[:,None]
            tabs.append((mark,g,B))
            add(mark,g,B,tuple(map(int,np.where(B[-1]<0)[0])))
        for _ in range(70):
            a = np.asarray(cols).T
            sc = np.maximum(np.max(abs(a),axis=0),1e-35)
            lp = linprog([0]*len(cols)+[-1],A_ub=np.column_stack((a/sc,np.ones(len(h)))),
                         b_ub=h,bounds=[(0,None)]*len(cols)+[(None,None)],method='highs')
            if not lp.success:
                break
            if lp.x[-1]>1e-8:
                terms = [[mark,minus,str(Q(str(x/s)))] for (mark,minus),x,s in zip(desc,lp.x[:-1],sc) if x>1e-10]
                verify(q,r,z,terms)
                return terms
            state = -lp.ineqlin.marginals
            added = False
            for mark,g,B in tabs:
                v = state@B
                if (comb(q,len(mark))-1)*(state@g)+2*v[v<0].sum() < -1e-12:
                    added |= add(mark,g,B,tuple(map(int,np.where(v<0)[0])))
            if not added:
                break

if __name__=='__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--max-k',type=int,default=4)
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    path = here/'certificates.jsonl'
    seen = {json.loads(row)[0] for row in path.read_text().splitlines()} if path.exists() else set()
    for line in (here/'square.log').read_text().splitlines():
        if not line.startswith('unresolved '):
            continue
        _,i,z = line.split(' ',2)
        i,z = int(i),ast.literal_eval(z)
        if i in seen:
            continue
        terms = find(12,11,z,args.max_k)
        if terms:
            with path.open('a') as f:
                print(json.dumps([i,z,terms],separators=(',',':')),file=f)
            print(i,'verified using',len(terms),'terms up to degree',max(len(j) for j,ix,w in terms),flush=True)
        else:
            print(i,'open to degree',args.max_k,flush=True)
