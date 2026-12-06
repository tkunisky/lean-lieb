"""Check the uniform factor 3/2 on all odd-width candidate restricted types."""
from enumerate_types import bad
from rank import Q,comb,data

for q in [11,13]:
    r=10
    # Exclude all smaller widths and all even degrees other than q-1.
    def maxratio(b,i):
        return Q(comb(r+i-1,i)*comb(q+b-2,i),comb(q,i)*comb(r+2*q+b-2,i))
    assert all(maxratio(q-1,i)<=1 for i in range(2,q,2))
    assert [i for i in range(2,q+1,2) if maxratio(q,i)>1]==[q-1]
    count=total=double=0
    lo=Q(0)
    hi=None
    for heights in bad(q,r):
        S,high,H,cut=data(heights,r)
        neg=[i for i,v in enumerate(H) if v<0]
        assert all(len(S[i])==q-1 for i in neg)
        columns=[]
        for i in neg:
            c=cut(S[i],1)
            assert c[i]<0
            columns.append((H[i]/c[i],c))
        for i,v in enumerate(H):
            u=sum(x*c[i] for x,c in columns)
            assert v>=Q(3,2)*u
            if u<0:lo=max(lo,v/u)
            if u>0:hi=v/u if hi is None else min(hi,v/u)
        count+=1
        total+=len(S)
        double+=len(neg)==2
    print('width',q,'types',count,'sectors',total,'two negative sectors',double,'common factor interval',lo,hi)
