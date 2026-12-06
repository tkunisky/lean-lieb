"""Replay each mixed certificate exactly and compare its type with the sieve output."""
import gzip
import json
import sys
from fractions import Fraction as Q
from pathlib import Path
from prices import table as base_table, sectors
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'core_signed'))
from replay import signed

def verify(z,terms):
    q=len(z)
    needs_marked=any(isinstance(j,int) and j>=q-1 for j,ix,w in terms)
    rhs,_,base=base_table(z,needs_marked)
    S=list(sectors(z))[1:]
    for j,ix,w in terms:
        weight=Q(w)
        assert weight>0
        if isinstance(j,int):
            assert 0<=j<2*(q-1) and not ix
            col=[a[j] for a in base]
        else:
            col=signed(q,z,tuple(j),ix,S)
        rhs=[h-weight*a for h,a in zip(rhs,col)]
    return min(rhs)


def replay(src,cert):
    expected={tuple(map(int,l.split())) for l in src.read_text().splitlines()}
    seen=set()
    text=gzip.open(cert,'rt').read() if cert.suffix=='.gz' else cert.read_text()
    for line in text.splitlines():
        z,t=json.loads(line)
        z=tuple(z)
        assert z in expected and z not in seen
        assert verify(z,t)>=0,z
        seen.add(z)
    assert seen==expected,(len(seen),len(expected))
    print('verified all',len(seen),'types from',src.name,flush=True)

if __name__=='__main__':
    replay(*map(Path,sys.argv[1:]))
