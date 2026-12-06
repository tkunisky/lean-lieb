"""Search and verify type-specific prices for the shared and full-marked comparisons."""
from functools import lru_cache
from fractions import Fraction as Q
from itertools import product
from math import comb,prod
from pathlib import Path
import sys
from slices import by_run,slice_gains
from shared import gap,newton
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'d10_marked'))
from fast import moments

def sectors(z):
    runs=by_run(z)
    for ns in product(*(range(len(s)+1) for s in runs)):
        yield tuple(c for n,s in zip(ns,runs) for c in s[len(s)-n:])

@lru_cache(30000)
def row(q,s,mark):
    k=len(s)
    h=gap(q,11,s)
    scale=Q(prod(11+2*q-1+c for c in s),prod(range(11,11+k)))
    a=newton(q,s) if k else []
    a=(a+[0]*q)[:q-1]
    if mark:
        v=moments(q,q,s)
        a += [comb(q,j)*v[j]-v[q] for j in range(1,q)]
    return h,scale,a

def table(z,mark):
    q=len(z);S=list(sectors(z))[1:]
    W=slice_gains(z)
    rhs=[];scales=[];A=[]
    for s in S:
        h,scale,a=row(q,s,mark)
        rhs.append(h)
        scales.append(scale)
        if s==z:
            a=[v-w for v,w in zip(a,W)]+a[q-1:]
        A.append(a)
    return rhs,scales,A
