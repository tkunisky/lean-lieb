"""Use the shared, marked and residual functionals of Theorem 5.7 at strip height thirteen."""
import argparse
from fractions import Fraction as F
from functools import lru_cache
import gzip
import json
from math import comb,prod
from pathlib import Path
import sys

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'d12_even'))
import mixed
import recheck
from prices import sectors, moments, newton, gap, slice_gains

@lru_cache(50000)
def row(q,s,marked):
    i=len(s)
    h=gap(q,12,s)
    scale=F(prod(12+2*q-1+c for c in s),prod(range(12,12+i)))
    a=(newton(q,s)+[0]*q)[:q-1]
    if marked:
        v=moments(q,q,s)
        a+= [comb(q,j)*v[j]-v[q] for j in range(1,q)]
    return h,scale,a

def table(z,marked):
    q=len(z)
    gains=slice_gains(z)
    rhs,scale,columns=[],[],[]
    for s in sectors(z):
        if not s:continue
        v,n,a=row(q,s,marked)
        if s==z:a=[x-y for x,y in zip(a,gains)]+a[q-1:]
        rhs.append(v)
        scale.append(n)
        columns.append(a)
    return rhs,scale,columns

# The tables are the only height-dependent input to these two routines.
mixed.base_table=recheck.base_table=table

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('input',type=Path)
    p.add_argument('archive',type=Path)
    p.add_argument('--signs',type=int,default=1)
    p.add_argument('--replay',action='store_true')
    a=p.parse_args()
    zs=[tuple(map(int,s.split())) for s in a.input.read_text().splitlines()]
    archived={}
    if a.archive.exists():
        stream=gzip.open(a.archive,'rt') if a.archive.suffix=='.gz' else a.archive.open()
        with stream as f:
            for line in f:
                z,t=json.loads(line)
                z=tuple(z)
                assert z not in archived
                archived[z]=t
    if a.replay:
        assert len(zs)==len(set(zs)) and set(zs)==archived.keys()
        for z,t in archived.items():assert t and recheck.verify(z,t)>=0
        print('verified',len(zs),'types',flush=True)
    else:
        assert a.archive.suffix!='.gz'
        with a.archive.open('a') as out:
            for i,z in enumerate(zs,1):
                if archived.get(z):continue
                t=mixed.find(z,a.signs)
                if t:
                    archived[z]=t
                    print(json.dumps([z,t],separators=(',',':')),file=out,flush=True)
                if i%25==0:print('tested',i,'certified',len(archived),flush=True)
        print('finished',len(zs),'certified',len(archived),flush=True)
