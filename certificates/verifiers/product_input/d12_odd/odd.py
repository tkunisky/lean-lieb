"""Enumerate negative strips of degree q-1 and apply marked one-box rank repairs."""
from pathlib import Path
import sys
from math import comb,prod
from fractions import Fraction as Q
from functools import lru_cache
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'d11_odd'))
from rank import strips,weight


def candidates(q,r,b,i):
    R=Q(comb(r+i-1,i)*comb(q+b-2,i),comb(q,i)*comb(r+2*q+b-2,i))
    def visit(hs,last,R):
        if R<=1:return
        if len(hs)==b:
            yield hs
            return
        j=len(hs)+1
        for h in range(1,last+1):
            a=j-h
            c=j-1
            v=R*Q((q-1+a)*(r+2*q-1+c),(q-1+c)*(r+2*q-1+a)) if j>b-i else R
            if v<=1:break
            yield from visit(hs+(h,),h,v)
    yield from visit((),r,R)


def check(q,r,h):
    b=len(h)
    S=list(strips(h))
    H=[Q(prod(r+2*q-1+c for c in s),prod(range(r,r+len(s))))-
       (-1)**len(s)*Q(prod(q-1+c for c in s),prod(range(q-len(s)+1,q+1))) for s in S]
    neg=[i for i,v in enumerate(H) if v<0]
    top=max(S,key=len)
    @lru_cache(None)
    def g(j):
        n=comb(q,len(j))*weight(j,top)
        return [weight(j,s)*prod(Q(2*q-len(s)+c,b-c) for c in j)/n if set(j)<=set(s) else 0 for s in S]
    corners=[s for s in S if len(s)==1]
    terms=[]
    for i in neg:
        y=S[i]
        assert len(y)==q-1
        l=[(Q(q,len(y))*weight(j,y),g(j)) for j in corners if j[0] in y]
        col=[sum(w*v[a] for w,v in l)-v0 for a,v0 in enumerate(g(y))]
        if col[i]>=0:return None,len(neg),len(S)
        terms.append((H[i]/col[i],col))
    lo=Q(0);hi=None
    for i,v in enumerate(H):
        u=sum(w*c[i] for w,c in terms)
        if not u and v<0:return None,len(neg),len(S)
        if u<0:lo=max(lo,v/u)
        if u>0:
            bound=v/u
            hi=bound if hi is None else min(hi,bound)
    return (lo,hi),len(neg),len(S)


if __name__=='__main__':
    r=11
    for q in [13,15,17]:
        for b in [q-1,q]:
            good=miss=sectors=0
            upper=None;lower=Q(0)
            for h in candidates(q,r,b,q-1):
                iv,n,m=check(q,r,h)
                sectors+=m
                if iv is None or iv[1]<iv[0]:
                    miss+=1
                    print('unresolved',q,h,flush=True)
                else:
                    good+=1
                    lower=max(lower,iv[0])
                    upper=iv[1] if upper is None else min(upper,iv[1])
            print('width',q,'long width',b,'passed',good,'unresolved',miss,'sectors',sectors,'common range',lower,upper,flush=True)
