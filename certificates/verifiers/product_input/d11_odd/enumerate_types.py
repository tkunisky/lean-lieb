from fractions import Fraction as Q
from math import comb
def bad(q,r):
    R=Q(comb(r+q-2,q-1)*comb(2*q-2,q-1),q*comb(r+3*q-2,q-1))
    def visit(hs,last,ratio):
        if len(hs)==q:
            yield hs
            return
        j=len(hs)+1
        c=j-1
        for h in range(1,last+1):
            a=j-h
            v=ratio*(Q((q-1+a)*(r+2*q-1+c),(q-1+c)*(r+2*q-1+a)) if j>1 else 1)
            if v<=1:break
            yield from visit(hs+(h,),h,v)
    yield from visit((),r,R)
if __name__=='__main__':
    for q in [11,13]:
        from collections import Counter
        c=Counter(max(h) for h in bad(q,10))
        print(q,c,sum(c.values()))
