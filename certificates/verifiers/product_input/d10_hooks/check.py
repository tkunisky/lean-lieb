"""Check the hook corrections for Durfee ranks eight to ten with exact rational arithmetic."""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, prod
from pathlib import Path
import json


def ratio(q,r,i):
    return F(comb(r+i-1,i)*comb(2*q-2,i),comb(q,i)*comb(r+3*q-2,i))


def gap(q,r,z):
    i=len(z)
    return F(prod(r+2*q-1+c for c in z),prod(range(r,r+i)))-(-1)**i*F(prod(q-1+c for c in z),prod(range(q-i+1,q+1)))


def newton(q,z):
    i=len(z)
    values=[prod(2*q-i+t+c for c in z) for t in range(i+1)]
    out=[]
    for j in range(i+1):
        n,d=divmod(values[0],factorial(j))
        assert d==0
        out.append(n)
        values=[y-x for x,y in zip(values,values[1:])]
    assert out[-1]==1 and min(out)>=0
    return out[-2::-1]


def corners(lo,hi,i):
    for j in range(i+1):
        yield tuple(range(lo,lo+j))+tuple(range(hi-i+j+1,hi+1))


def budgets(q,r):
    table=[]
    for i in range(1,q):
        for z in corners(1-r,q-1,i):
            table.append([gap(q,r,z),newton(q,z)+[0]*(q-i)])
    out=[]
    for k in range(1,q):
        price=min(left/a[k-1] for left,a in table if a[k-1])
        assert price>=0
        for item in table:
            item[0]-=price*item[1][k-1]
        out.append(price)
    assert min(x for x,a in table)>=0
    return out


def failing_types(q,r):
    # Start all unassigned column heights at one, the largest possible ratio.
    def descend(z,last,R):
        if R<=1:return
        if len(z)==q:
            yield z
            return
        c=len(z)
        for h in range(1,last+1):
            a=c+1-h
            updated=R*F((q-1+a)*(r+2*q-1+c),(q-1+c)*(r+2*q-1+a))
            if updated<=1:break
            yield from descend(z+(a,),h,updated)
    yield from descend((),r,ratio(q,r,q))


def full_pass(q,r,z,eps):
    X=gap(q,r,z)
    assert X<0
    top=prod(q+c for c in z)
    first=sum(2*q-1+c for c in z)-comb(q,2)
    bound=F(prod(q-c for c in z[:-1]),q)
    X+=eps[0]*max(0,top/bound-first)
    if X>=0:return True
    all_coeff=newton(q,z)
    assert all_coeff[0]==first and all_coeff[-1]==top
    for k in range(2,q):
        if eps[k-1]:
            bound=F(prod(q-c for c in z[:q-k]),comb(q,k))
            X+=eps[k-1]*max(0,top/bound-all_coeff[k-1])
            if X>=0:return True
    return False


if __name__=='__main__':
    for r in [7,8,9]:
        for q in range(r+1,(15*r+1)//2):
            bad_sizes=[i for i in range(2,q+1,2) if ratio(q,r,i)>1]
            if not bad_sizes:continue
            assert bad_sizes==[q]
            eps=budgets(q,r)
            misses=[]
            count=0
            for z in failing_types(q,r):
                count+=1
                if not full_pass(q,r,z,eps):misses.append(z)
            expected=[(-3,-2,-1,0,1,2,3,4,5,9),(-3,-2,-1,0,1,2,3,4,6,9),(-3,-2,-1,0,1,2,3,5,6,9)] if (q,r)==(10,9) else []
            assert sorted(misses)==expected,(q,r,misses)
            print('height',r+1,'width',q,'bad types',count,'hook exclusions left',len(misses),flush=True)
