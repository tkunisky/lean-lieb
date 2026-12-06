"""Independently enumerate the uncovered full strips using standard-library integers."""
import argparse
from functools import lru_cache
from math import comb, factorial, isqrt, gcd, prod
from pathlib import Path
from shared import budgets, newton, newton_weights, ratio

def leaves(q,r):
    assert [i for i in range(2,q+1,2) if ratio(q,r,i)>1]==[q]
    prices=budgets(q,r)
    common=1
    for e in prices:
        common=common//gcd(common,e.denominator)*e.denominator
    rates=[(k,int(common*e)) for k,e in enumerate(prices,1) if e]
    fact=factorial(q)
    rise=prod(range(r,r+q))
    @lru_cache(80000)
    def upper(z):
        B=prod(q-1+c for c in z)
        C=prod(q+c for c in z)
        high=prod(r+2*q-1+c for c in z)
        return B,C,fact*high-rise*B
    @lru_cache(80000)
    def lower(z):
        return prod(q-1+c for c in z),prod(q-c for c in z)
    @lru_cache(80000)
    def costs(z):
        return newton(q,z)
    @lru_cache(80000)
    def gains(z,a,b):
        coeff=newton_weights(z,q+a*b)
        return [coeff[k]**2//(comb(q,k)*(a+b)**(2*k)) for k in range(1,q)]
    def accept(z,h):
        j=len(z)
        hi=z+tuple(range(j,q))
        lo=z+tuple(range(j+1-h,q+1-h))
        B,C,H=upper(hi)
        if H>=0:return True
        B0,D=lower(lo)
        # Put the normalized deficit and each individual gain on a common scale.
        debt=(-H)*common*B0*D
        credit=fact*rise
        gainscale=C*B0
        costscale=B*D
        first=q*(2*q-1)+sum(hi)-comb(q,2)
        old=q*(q-lo[-1])
        if rates[0][0]==1 and credit*rates[0][1]*(gainscale*old-costscale*first)>=debt:
            return True
        a=isqrt(q-hi[-1])
        b=1+isqrt(q-lo[0]-1)
        G=gains(hi,a,b)
        A=costs(hi)
        for k,w in rates:
            old=comb(q,k)*prod(q-c for c in lo[-k:])
            score=gainscale*max(old,G[k-1])-costscale*A[k-1]
            if score>0:
                debt-=w*credit*score
                if debt<=0:return True
        return False
    def walk(z,h):
        if accept(z,h):return
        if len(z)==q:
            yield z
        else:
            for t in range(1,h+1):
                yield from walk(z+(len(z)+1-t,),t)
    yield from walk((),r)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('files',nargs='+',type=Path)
    for path in parser.parse_args().files:
        q=int(path.stem.split('-')[-1])
        existing={tuple(map(int,l.split())) for l in path.read_text().splitlines()}
        count=0
        for z in leaves(q,11):
            existing.remove(z)
            count+=1
        assert not existing
        print(q,'all',count,'leaves agree',flush=True)
