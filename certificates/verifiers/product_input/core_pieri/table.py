"""Exact scalars of a Pieri swap on a chosen horizontal removal, including k=0."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial, prod


def removals(base, q):
    """Enumerate each horizontal removal by its sorted (column,content) cells."""
    caps = [a-b for a,b in zip(base,base[1:]+(0,))]
    for lengths in product(*(range(cap+1) for cap in caps)):
        if sum(lengths) <= q:
            yield tuple(sorted((j,j-i)
                        for i,(a,k) in enumerate(zip(base,lengths),1)
                        for j in range(a-k+1,a+1)))


def additions(base,q):
    for cells in removals(base,q):
        lowered = [0]*len(base)
        for col,z in cells:
            lowered[col-z-1] += 1
        yield tuple(a+g for a,g in zip(base+(0,),(q-len(cells),)+tuple(lowered)) if a+g)


def factors(base,nu):
    """F for one marked old cell, with the horizontal-strip test made first."""
    old = {j:j-i for i,a in enumerate(base,1) for j in range(1,a+1)}
    new = {j:j-i for i,a in enumerate(nu,1)
           for j in range((base+(0,))[i-1]+1,a+1)}
    assert len(new) == sum(nu)-sum(base)
    ret = {}
    for j,z in old.items():
        if j in new:
            ret[z] = Fraction(0)
        else:
            ret[z] = Fraction(prod(x-z+1 for x in new.values()),
                              prod(x-z for x in new.values()))
    return ret


def vandermonde(z):
    return prod(b-a for a,b in combinations(z,2))


def determinant(matrix):
    """Fraction-free elimination, retaining the sign when a pivot is exchanged."""
    if not matrix:
        return 1
    a = [row[:] for row in matrix]
    sign = prev = 1
    for i in range(len(a)-1):
        if not a[i][i]:
            j = next((j for j in range(i+1,len(a)) if a[j][i]),None)
            if j is None:
                return 0
            a[i],a[j] = a[j],a[i]
            sign = -sign
        pivot = a[i][i]
        for j in range(i+1,len(a)):
            for l in range(i+1,len(a)):
                a[j][l] = (a[j][l]*pivot-a[i][l]*a[j][i])//prev
        prev = pivot
    return sign*a[-1][-1]


def scalar(z, f, q):
    """The literal matched-line trace on the chosen output."""
    k = len(z)
    active = [i for i in range(k) if f[z[i]]]
    if not active:
        return Fraction((-1)**k,comb(q,k))
    if len(active) <= 3:
        total = 0
        for size in range(len(active)+1):
            for subset in combinations(active,size):
                # Ratios of Vandermondes telescope on each consecutive run.
                weight = prod(f[z[i]] for i in subset)
                for i in subset:
                    for j in range(k):
                        if j not in subset:
                            weight *= Fraction(z[i]+1-z[j],z[i]-z[j])
                total += (-1)**(k-size)*weight
        return total/comb(q,k)
    mat = [[f[x].denominator*x**j - f[x].numerator*(x+1)**j for j in range(k)]
           for x in z]
    return Fraction((-1)**k*determinant(mat),
                    comb(q,k)*vandermonde(z)*prod(f[x].denominator for x in z))


def pure(base,source):
    q = sum(source)-sum(base)
    f = factors(base,source)
    for cells in removals(base,q):
        z = tuple(c for _,c in cells)
        if not z:
            continue
        target = Fraction(factorial(len(z)),prod(base[0]-x for x in z))
        if scalar(z,f,q)>target:
            return False
    return True
