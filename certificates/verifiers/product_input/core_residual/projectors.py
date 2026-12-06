"""Exact partially transposed ordinary Pieri projectors on mixed Pieri outputs."""
import sys
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'core_pieri'))
from table import additions, determinant, factors, removals, scalar, vandermonde


def falling(n,k):
    return prod(range(n-k+1,n+1))


@lru_cache(None)
def degree(shape):
    b=tuple(x+len(shape)-j-1 for j,x in enumerate(shape))
    return factorial(sum(shape))*prod(x-y for x,y in combinations(b,2))//prod(map(factorial,b))


def weight(sub,whole):
    return prod(Q(x+1-y,x-y) for x in sub for y in whole if y not in sub)


def outputs(shape,p):
    n=sum(shape)
    for nu in additions(shape,p):
        yield nu,Q(degree(nu),comb(n+p,p)*degree(shape)),factors(shape,nu)


def mixed(d,p,s,pi,f):
    i=len(s)
    mat=[[f[c].numerator*(d+p-i+c)*(c+1)**j
          -f[c].denominator*(d-1+c)*c**j for j in range(i)] for c in s]
    return pi*Q(determinant(mat),falling(p,i)*vandermonde(s)*prod(f[c].denominator for c in s))


def after(shape,j):
    return tuple(h for r,a in enumerate(shape,1)
                 if (h:=a-sum(col-c==r for col,c in j)))


def mixed_shape(shape,d,p,cells):
    lower=after(shape,cells)
    return lower+(0,)*(d-len(lower)-1)+(len(cells)-p,)


def dimension(shape):
    return prod(Q(x-y+j-i,j-i) for i,x in enumerate(shape)
                for j,y in enumerate(shape) if i<j)
