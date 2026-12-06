"""Replay the hook and exact full-strip rank corrections at height eleven."""
import json,runpy,sys
from fractions import Fraction as F
from pathlib import Path
from itertools import product
from math import comb,prod
from functools import lru_cache

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from archives import text
hook=runpy.run_path(str(here.parent/'d10_hooks/check.py'))
marked=runpy.run_path(str(here.parent/'d10_marked/fast.py'))['moments']

def subs(z):
    runs=[]
    for c in z:
        if runs and runs[-1][-1]+1==c:runs[-1].append(c)
        else:runs.append([c])
    for ks in product(*(range(len(run)+1) for run in runs)):
        yield tuple(c for run,k in zip(runs,ks) for c in run[len(run)-k:])

@lru_cache(150000)
def row(q,s):
    return hook['gap'](q,10,s),marked(q,q,s)

def verify(q):
    assert [i for i in range(2,q+1,2) if hook['ratio'](q,10,i)>1]==[q]
    cert={tuple(z):[(k,F(w)) for k,w in x] for z,x in map(json.loads,text(f'd11_product/d11_w{q}_marked.jsonl.gz').splitlines())}
    prices=hook['budgets'](q,10)
    count=0
    unresolved=[]
    for z in hook['failing_types'](q,10):
        count+=1
        if hook['full_pass'](q,10,z,prices):continue
        if z not in cert:
            unresolved.append(z)
            continue
        terms=cert.pop(z)
        assert all(0<k<q and w>0 for k,w in terms)
        for s in subs(z):
            h,v=row(q,s)
            assert h>=sum(w*(comb(q,k)*v[k]-v[q]) for k,w in terms)
    assert not cert
    expected={12:802,14:0}
    assert len(unresolved)==expected[q]
    if q==12:
        residual={tuple(z) for z,terms in map(json.loads,text('d11_product/d11_w12_parity.jsonl.gz').splitlines())}
        assert residual==set(unresolved)
    print('width',q,'negative full sectors',count,'after hook and marked bounds',len(unresolved),flush=True)
    return unresolved

if __name__=='__main__':
    for q in [12,14]:verify(q)
