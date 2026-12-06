"""Compute all full-strip marked crossing eigenvalues using integer differences."""
from math import comb, factorial, prod
from fractions import Fraction as F


def moments(q,b,s):
    """Eigenvalues of the normalized matchings V_k on the marked b-strip."""
    i=len(s)
    a=2*q-i
    values=[prod(a+x+c for c in s) for x in range(i+1)]
    coeff=[]
    for j in range(i+1):
        n,d=divmod(values[0],factorial(j))
        assert d==0
        coeff.append(n*prod(range(a+b,a+b+j)))
        values=[y-x for x,y in zip(values,values[1:])]
    coeff.reverse()
    den=prod(b-c for c in s)
    nums=[sum((-1)**(l-k)*comb(l,k)*coeff[l] for l in range(k,i+1)) for k in range(i+1)]
    assert nums[0]==den
    return [F(n,den*comb(q,k)*comb(b,k)) for k,n in enumerate(nums)]+[F(0)]*(b-i)


if __name__=='__main__':
    from itertools import combinations
    count=0
    for q in range(2,9):
        for b in range(1,q+1):
            for i in range(min(4,b)+1):
                for s in combinations(range(-1,b),i):
                    v=moments(q,b,s)
                    for k in range(i+1):
                        val=sum(prod(F(c+1-x,c-x) for c in j for x in s if x not in j)
                                *prod(F(2*q-i+c,b-c) for c in j) for j in combinations(s,k))
                        assert v[k]==F(val,comb(q,k)*comb(b,k))
                    count+=1
    print('sector tables checked against direct marked subset formula',count)
