"""Compute the entire weighted slice polynomial by one exact integer determinant."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial, isqrt, prod
from pathlib import Path
import argparse
from random import Random
from slices import slice_gains

def determinant(a):
    n=len(a)
    sign=1
    prev=1
    for i in range(n-1):
        if not a[i][i]:
            j=next((j for j in range(i+1,n) if a[j][i]),None)
            if j is None:return 0
            a[i],a[j]=a[j],a[i]
            sign=-sign
        pivot=a[i][i]
        for j in range(i+1,n):
            y=a[j][i]
            for k in range(i+1,n):
                a[j][k]=(pivot*a[j][k]-y*a[i][k])//prev
        prev=pivot
    return sign*a[-1][-1]

def slice_polynomial(z,weights):
    """Return the coefficients of sum_J w(J,Z) t^|J| product_{c in J} weights[c]."""
    q=len(z)
    assert all(isinstance(a,int) and a>=0 for a in weights) and len(weights)==q
    denominator=prod(b-a for a,b in combinations(z,2))//prod(map(factorial,range(q)))
    bits=(denominator*(1+max(weights))**q).bit_length()
    radix=1<<bits
    mat=[[comb(c-z[0],k)+(radix*w)*comb(c+1-z[0],k) for k in range(q)]
         for c,w in zip(z,weights)]
    value=determinant(mat)
    assert value>=0
    coefficients=[]
    for _ in range(q+1):
        coefficients.append(Q(value%(1<<bits),denominator))
        value>>=bits
    assert value==0 and coefficients[0]==1 and coefficients[-1]==prod(weights)
    return coefficients

def gains(z,grid):
    q=len(z)
    scores=slice_polynomial(z,[isqrt(grid*grid*(q-c)) for c in z])
    v=Q(prod(q+c for c in z),prod(q-c for c in z))
    return [v*(scores[k]/grid**k)**2/comb(q,k) for k in range(1,q)]

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('inputs',nargs='+',type=Path)
    parser.add_argument('--seed',type=int,default=319)
    parser.add_argument('--count',type=int,default=48)
    args=parser.parse_args()
    rng=Random(args.seed)
    for path in args.inputs:
        cases=[tuple(map(int,line.split())) for line in path.read_text().splitlines()]
        selected=rng.sample(cases,min(args.count,len(cases)))
        for z in selected:
            assert gains(z,4096)==slice_gains(z,4096)
        print(path.name,'compared',len(selected),'full coefficient lists',flush=True)
