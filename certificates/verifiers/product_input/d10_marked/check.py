"""Replay the marked-strip corrections at Durfee ten using exact scalar products."""
from fractions import Fraction as F
from itertools import combinations,product
from math import comb,prod
from pathlib import Path
import json
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from archives import text


def marked(q,S,k):
    if k>len(S):return F(0)
    value=0
    for J in combinations(S,k):
        branching=prod(F(c+1-a,c-a) for c in J for a in S if a not in J)
        value+=branching*prod(F(2*q-len(S)+c,q-c) for c in J)
    return F(value,comb(q,k))


for shape,terms in json.loads(text('d08_10_product/d10_w10_types.json.gz')):
    q,r=10,9
    weights=[(k,F(w)) for k,w in terms]
    assert all(w>0 and 0<k<q for k,w in weights)
    caps=[x-y for x,y in zip(shape,shape[1:]+[0])]
    count=0; least=None
    for lengths in product(*(range(g+1) for g in caps)):
        S=[j-i for i,(a,k) in enumerate(zip(shape,lengths),1) for j in range(a-k+1,a+1)]
        i=len(S)
        high=F(prod(r+2*q-1+c for c in S),prod(range(r,r+i)))
        low=(-1)**i*F(prod(q-1+c for c in S),prod(range(q-i+1,q+1)))
        val=high-low-sum(w*(marked(q,S,k)-marked(q,S,q)) for k,w in weights)
        assert val>=0,(shape,S,val)
        if i:
            count+=1
            if val>0:least=min(least,val) if least is not None else val
    print(shape,'nonempty sectors',count,'least strictly positive repaired value',least)
