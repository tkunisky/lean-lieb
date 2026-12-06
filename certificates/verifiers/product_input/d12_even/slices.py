"""Replace the common chord by separate dyadic square-root bounds in each channel."""
from math import comb, isqrt, prod
from pathlib import Path
import sys
from shared import Q, budgets, gap, newton
from itertools import combinations

def by_run(z):
    runs=[]
    for c in z:
        if runs and runs[-1][-1]+1==c:
            runs[-1].append(c)
        else:
            runs.append([c])
    return runs

def slice_gains(z,grid=4096):
    q=len(z)
    v=Q(prod(q+c for c in z),prod(q-c for c in z))
    den=prod(b-a for a,b in combinations(z,2))
    runs=by_run(z)
    # A shifted Vandermonde factors by pairs of runs. Precompute their contributions
    # for each pair of chosen suffix lengths, and the factors within each run.
    node=[]
    pair={}
    for j,run in enumerate(runs):
        vals=[]
        for k in range(len(run)+1):
            sub=run[len(run)-k:]
            x=[c+(c in sub) for c in run]
            vals.append(prod(b-a for a,b in combinations(x,2))*prod(isqrt(grid**2*(q-c)) for c in sub))
            for l in range(j):
                other=runs[l]
                for t in range(len(other)+1):
                    y=[c+(a>=len(other)-t) for a,c in enumerate(other)]
                    pair[l,j,t,k]=prod(b-a for a in y for b in x)
        node.append(vals)
    scores=[0]*(q+1)
    def extend(t,ks,deg,n):
        if t==len(runs):
            scores[deg]+=n
            return
        for k,a in enumerate(node[t]):
            extend(t+1,ks+(k,),deg+k,n*a*prod(pair[l,t,b,k] for l,b in enumerate(ks)))
    extend(0,(),0,1)
    assert scores[0]==den
    return [v*Q(scores[k],den*grid**k)**2/comb(q,k) for k in range(1,q)]

def verify(z,r,price,grid=4096):
    costs=newton(len(z),z)
    gains=slice_gains(z,grid)
    return gap(len(z),r,z)+sum(p*max(0,g-c) for p,g,c in zip(price,gains,costs))>=0

if __name__=='__main__':
    for src in sys.argv[1:]:
        path=Path(src)
        zs=[tuple(map(int,s.split())) for s in path.read_text().splitlines()]
        if not zs:continue
        q=len(zs[0]);price=budgets(q,11)
        out=path.with_name(f'slices-{q}-open.txt')
        count=0
        with out.open('w') as f:
            for i,z in enumerate(zs,1):
                if not verify(z,11,price):
                    print(*z,file=f)
                    count+=1
                if i%5000==0:print(q,'tested',i,'open',count,flush=True)
        print(q,'tested',len(zs),'open',count,flush=True)
