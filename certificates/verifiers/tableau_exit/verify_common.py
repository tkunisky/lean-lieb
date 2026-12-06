"""Replay all columns independently and check the downward dependency on cores."""
import argparse
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction
import gzip
import json
from math import comb
from pathlib import Path
import sys
import time

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
import pieri_audit as pa
try:
    from gmpy2 import mpq as Q
except ImportError:
    Q=Fraction
pa.F=Q

@lru_cache(None)
def raw(a,b):
    return all(comb(12+k,k)*comb(a+w-2,k)<=comb(a,k)*comb(13+2*a+w-2,k)
               for w in range(2,b+1) for k in range(2,w+1,2))

def next_peel(s):
    p=s[-1]
    assert p<=len(s)-1
    return tuple(x+1 for x in s[:p])+s[p:-1]

def terminal(s):
    while len(s)>14 and s[13]>=14:
        s=next_peel(s)
    if len(s)<14 or s[13]<14 or raw(s[0],s[1]):
        return None
    return s

def check(path):
    start=time.monotonic()
    with gzip.open(path,'rt') as f:data=json.load(f)
    src=tuple(data['source'])
    assert pa.is_partition(src) and len(src)==14 and min(src)>=14 and sum(src)<225
    total=defaultdict(Q)
    for tag,w in data['terms']:
        w=Q(w)
        assert w>0
        if tag[0]=='peel':
            t=tuple(tag[1])
            assert pa.is_partition(t) and sum(t)==sum(src)
            u=next_peel(t)
            total[t]-=w
            total[u]+=w*Q(pa.flam(t),pa.flam(u))
        else:
            kind,p,b,flip,mark=tag
            b,mark=tuple(b),tuple(mark)
            assert kind=='swap' and 1<=p and sum(b)+p==sum(src) and pa.is_partition(b)
            assert type(flip) is bool and mark
            cut=pa.get_cut(p,b,flip)
            assert mark in cut.marks
            for s,v in cut.swap_column(mark).items():total[s]+=w*v
    assert total.pop(src)==-1
    out={s:v*Q(pa.flam(s),pa.flam(src)) for s,v in total.items() if v}
    assert min(out.values())>0 and sum(out.values())==1
    deps=set(filter(None,map(terminal,out)))
    assert all(t>src for t in deps)
    print(path.name,len(data['terms']),'terms',len(out),'outputs',len(deps),'larger cores',
          round(time.monotonic()-start,2),'seconds OK',flush=True)
    return src,deps

def enumerate_cores(n,cap=14,prefix=()):
    if len(prefix)==14:
        if n==0:yield prefix
        return
    for x in range(min(n,cap),-1,-1):
        if n-x<=x*(13-len(prefix)):
            yield from enumerate_cores(n-x,x,prefix+(14+x,))

def verify_order(n):
    done=set()
    counts=[0,0]
    for s in enumerate_cores(n-196,n-196):
        if raw(s[0],s[1]):
            done.add(s); counts[0]+=1
            continue
        name='-'.join(str(x-14) for x in s if x>14)
        src,deps=check(here/(name+'.json.gz'))
        assert src==s and deps<=done
        done.add(s); counts[1]+=1
    print(n,*counts,'raw and tableau cores; all covered',flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('items',nargs='+')
    for v in p.parse_args().items:
        if v.isdecimal():verify_order(int(v))
        else:check(Path(v))
