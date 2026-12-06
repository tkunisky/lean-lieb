"""Cover the entire height-twelve odd-width box, checking all rational repairs."""
from extra import data
from odd import *
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'core_residual'))
from marked import mass_table,column
from projectors import removals
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from archives import text
import json

here=Path(__file__).resolve().parent
simple={(q,tuple(h)):w for q,h,w in map(json.loads,text('d12_product/d12_odd_extra.jsonl.gz').splitlines())}
adaptive={(q,tuple(h)):w for q,h,w in map(json.loads,text('d12_product/d12_odd_adaptive.jsonl.gz').splitlines())}


def maxratio(q,b,i):
    return Q(comb(11+i-1,i)*comb(q+b-2,i),comb(q,i)*comb(11+2*q+b-2,i))


def extra_check(q,h):
    terms=simple.pop((q,h))
    if terms is not None:
        terms=[('rank',s,k,w) for s,k,w in terms]
    else:
        terms=adaptive.pop((q,h))
    ks={v for kind,s,v,w in terms if kind=='rank'}
    S,hi,H,cs=data(q,h,ks)
    shape=tuple(sum(x>=i for x in h) for i in range(1,max(h)+1))
    cells=list(removals(shape,q))
    assert S==[tuple(c for _,c in j) for j in cells]
    for kind,a,b,w in terms:
        assert Q(w)>0
        if kind=='rank':
            assert 0<b<len(a)
            col=cs[tuple(a),b]
        else:
            assert kind=='sign'
            j=cells[S.index((a,))]
            norms,rows=mass_table(shape,q,cells,j)
            assert len(set(b))==len(b) and all(0<=k<len(rows[0]) for k in b)
            col=column(q,1,norms,rows,b)
        H=[v-Q(w)*x for v,x in zip(H,col)]
    assert min(H)>=0


for q in range(13,83,2):
    sizes=[(b,i) for b in range(1,q+1) for i in range(2,b+1,2) if maxratio(q,b,i)>1]
    assert all(q in (13,15,17) and b>=q-1 and i==q-1 for b,i in sizes)
    if not sizes:continue
    count=extra=sectors=0
    for b,i in sizes:
        for h in candidates(q,11,b,i):
            iv,n,m=check(q,11,h)
            if iv is None or iv[1]<iv[0]:
                extra_check(q,h)
                extra+=1
            count+=1
            sectors+=m
    print('width',q,'restricted types',count,'sectors',sectors,'extra certificates',extra,flush=True)
assert not simple and not adaptive
print('all odd widths in the height-twelve box passed',flush=True)
