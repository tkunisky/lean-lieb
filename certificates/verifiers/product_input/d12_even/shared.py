"""Rational lower bounds for the shared reduction gain at a full strip."""
from math import comb,factorial,isqrt,prod
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import sys

root=Path(__file__).resolve().parents[1]
import runpy
hooks=runpy.run_path(str(root/'d10_hooks/check.py'))
budgets, failing_types, full_pass, gap, newton, ratio=(hooks[name] for name in ('budgets','failing_types','full_pass','gap','newton','ratio'))

def newton_weights(z,shift):
    values = [prod(shift-t-c for c in z) for t in range(len(z)+1)]
    coeff = []
    for j in range(len(z)+1):
        n,rem=divmod(values[0],factorial(j))
        assert not rem
        coeff.append(n)
        values=[x-y for x,y in zip(values,values[1:])]
    return coeff[::-1]

def interval_gains(q,z,prices):
    # Choose a chord of sqrt(x) below it on the whole content range.
    low,high=q-z[-1],q-z[0]
    a,b=isqrt(low),1+isqrt(high-1)
    g=newton_weights(z,q+a*b)
    d=prod(q+c for c in z)
    h=prod(q-c for c in z)
    return [Q(d*g[k]**2,h*comb(q,k)*(a+b)**(2*k)) for k in range(1,q)]

def check(q,r,z,prices):
    h=gap(q,r,z)
    ak=newton(q,z)
    gains=interval_gains(q,z,prices)
    top=prod(q+c for c in z)
    for k,price in enumerate(prices,1):
        if not price:
            continue
        old=Q(top*comb(q,k),prod(q-c for c in z[:q-k]))
        h+=price*max(0,max(old,gains[k-1])-ak[k-1])
        if h>=0:
            return True
    return False

if __name__=='__main__':
    for q in map(int,sys.argv[1:]):
        r=11
        prices=budgets(q,r)
        count=remaining=0
        out=Path(__file__).with_name(f'open-{q}.txt')
        with out.open('w') as f:
            for z in failing_types(q,r):
                if full_pass(q,r,z,prices):
                    continue
                count+=1
                if not check(q,r,z,prices):
                    remaining+=1
                    print(*z,file=f)
                if count%20000==0:
                    print(q,'tested',count,'remain',remaining,flush=True)
        print(q,'before',count,'after',remaining,flush=True)
