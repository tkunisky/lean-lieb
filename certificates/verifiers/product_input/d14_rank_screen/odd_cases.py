"""Count one-box candidates by their least possible rank-fourteen core area."""
from collections import Counter
from math import comb, prod
from pathlib import Path
import sys

r=13

def inputs(q,b):
    k=q-1
    # Fill remaining columns at height one for the worst possible content product.
    lo=comb(r+k-1,k)*comb(q+b-2,k)
    hi=comb(q,k)*comb(r+2*q+b-2,k)
    heights=[0]*b
    def visit(i,last,lo,hi):
        if lo<=hi:return
        if i==b:
            yield tuple(heights)
            return
        upper=i
        for h in range(1,last+1):
            c=i+1-h
            if i>=b-k:
                num=lo*(q-1+c)*(r+2*q-1+upper)
                den=hi*(q-1+upper)*(r+2*q-1+c)
            else:
                num,den=lo,hi
            if num<=den:break
            heights[i]=h
            yield from visit(i+1,h,num,den)
    yield from visit(0,r,lo,hi)


if __name__=='__main__':
    for q in (15,17,19,21,23):
        for b in (q-1,q):
            counts=Counter(q+r*14+sum(h[14:]) for h in inputs(q,b))
            print(q,b,sum(counts.values()),sorted(counts.items())[:10],flush=True)
