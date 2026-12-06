"""Audit the integer-weight certificates, without Sage or an optimizer.

Expand the independent Theorem 5.7 determinant by multilinearity in its rows.
All calculations, including the bounds for the normalized weights, use integers.
"""
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import combinations,groupby,product
from math import comb,factorial,gcd,prod
from pathlib import Path
import argparse
import gzip
import json
import sys
import time
from verify_common import pa,next_peel,terminal
try:
    from gmpy2 import mpq as Q
except ImportError:
    Q=Fraction
here=Path(__file__).resolve().parent
BITS=52
UNIT=1<<BITS

def lcm(a,b):
    return a//gcd(a,b)*b

@lru_cache(20000)
def expansion(pattern):
    """Nonzero shifted Vandermonde determinants, indexed by marked content offsets."""
    runs=[list(v for _,v in gp) for _,gp in groupby(enumerate(pattern),key=lambda p:p[1]-p[0])]
    ans=[]
    for starts in product(*(range(len(r)+1) for r in runs)):
        J=tuple(v for r,start in zip(runs,starts) for v in r[start:])
        shifted=[v+(v in J) for v in pattern]
        det=prod(b-a for a,b in combinations(shifted,2))
        assert det>0
        ans.append((J,det*(-1)**(len(J)+len(pattern))))
    return ans

def linear_forms(marks):
    coeff=[]
    subs={()}
    for m in marks:
        shift=m[0]
        pattern=tuple(v-shift for v in m)
        row=[(tuple(c+shift for c in sub),w) for sub,w in expansion(pattern)]
        subs.update(sub for sub,w in row)
        coeff.append(row)
    return coeff,sorted(subs,key=len)

def ordinary_columns(p,b,flip,marks,absolute=False):
    outs=pa.h_additions(b,p)
    shapes=[pa.tr(v) if flip else v for v in outs]
    degrees=[pa.flam(s) for s in shapes]
    valid={tuple(sorted(pa.content(c) for c in cell)):cell for cell in pa.h_removals(b,p)}
    assert len(set(marks))==len(marks) and all(m and m in valid for m in marks)
    cells={pa.content(c):c[1] for m in marks for c in valid[m]}
    forms,subs=linear_forms(marks)
    # For each output, compute integer multiples of every product of row factors.
    array={sub:[] for sub in subs}
    scales=[]
    for s in outs:
        added=[(i,j) for i,row in enumerate(s)
               for j in range((b[i] if i<len(b) else 0),row)]
        used={j for i,j in added}
        X=[j-i for i,j in added]
        fs={}
        for z,col in cells.items():
            if col in used:fs[z]=Q(0)
            else:fs[z]=Q(prod(v-z+1 for v in X),prod(v-z for v in X))
        # Each old cell occurs at most once in every product.
        den=prod(int(v.denominator) for v in fs.values())
        scales.append(den)
        cache={():den}
        for sub in subs:
            if sub not in cache:
                # The suffix used for recursion need not itself be in the requested submenus.
                suffix=sub[1:]
                if suffix in cache:
                    q=fs[sub[0]]
                    cache[sub]=cache[suffix]*int(q.numerator)//int(q.denominator)
                else:
                    val=prod((fs[z] for z in sub),Q(den))
                    assert val.denominator==1
                    cache[sub]=int(val)
            array[sub].append(cache[sub])
    # Pack the simultaneous integer evaluations at all outputs into one integer.
    bound=max(sum(abs(w) for _,w in terms) for terms in forms)*max(max(v) for v in array.values())
    stride=max(1,(bound.bit_length()+8)//8)
    bias=1<<(8*stride-1)
    assert bound<bias
    biasvec=int.from_bytes(bias.to_bytes(stride,'big')*len(outs),'big')
    packed={j:int.from_bytes(b''.join(x.to_bytes(stride,'big') for x in xs),'big') for j,xs in array.items()}
    scale=1
    for d in scales:scale=lcm(scale,d)
    mult=[f*(scale//d) for f,d in zip(degrees,scales)]
    for m,terms in zip(marks,forms):
        num=biasvec+sum(w*packed[sub] for sub,w in terms)
        buf=num.to_bytes(stride*len(outs),'big')
        sign=-1 if flip and len(m)%2 else 1
        ns=[sign*v*(int.from_bytes(buf[i*stride:(i+1)*stride],'big')-bias) for i,v in enumerate(mult)]
        assert sum(ns)==0
        if absolute:
            yield shapes,ns,scale*comb(p,len(m))*prod(y-x for x,y in combinations(m,2))
        else:
            yield shapes,ns

def audit(path,record=False,cut_sum=None):
    start=time.monotonic()
    with gzip.open(path,'rt') as f:d=json.load(f)
    assert d['scheme']=='column-max'
    src=tuple(d['source']);n=sum(src)
    assert len(src)==14 and min(src)>=14 and n<225 and pa.is_partition(src)
    cuts=defaultdict(dict)
    lo=defaultdict(int); error=defaultdict(int);npeel=0
    for tag,w in d['terms']:
        assert type(w) is int and w>0
        if tag[0]=='peel':
            _,t,h=tag
            t=tuple(t);u=t
            assert pa.is_partition(t) and sum(t)==n and type(h) is int and h>=1
            for _ in range(h):u=next_peel(u)
            lo[t]-=w*UNIT;lo[u]+=w*UNIT;npeel+=1
        else:
            kind,p,b,flip,m=tag
            b,m=tuple(b),tuple(m)
            assert kind=='swap' and pa.is_partition(b) and p>0 and sum(b)+p==n and type(flip) is bool
            key=p,b,flip
            assert m not in cuts[key]
            cuts[key][m]=w
    for (p,b,flip),terms in cuts.items():
        if cut_sum is not None:
            sh,lows,errs=cut_sum(p,b,flip,terms)
            for t,l,e in zip(sh,lows,errs):
                lo[t]+=l;error[t]+=e
            continue
        for w,(sh,vs) in zip(terms.values(),ordinary_columns(p,b,flip,list(terms))):
            peak=max(map(abs,vs))
            assert peak>0
            for s,v in zip(sh,vs):
                if v:
                    q,r=divmod(v*UNIT,peak)
                    lo[s]+=w*q
                    if r:error[s]+=w
    neglo=-lo.pop(src)
    neghi=neglo-error.pop(src,0)
    assert neghi>0 and min(lo.values())>=0
    pos={s:l for s,l in lo.items() if l>0}
    safe=[s for s in pos if terminal(s) is None]
    larger=[s for s in pos if terminal(s) and terminal(s)>src]
    assert safe or larger
    print(path.name,len(cuts),'cuts',len(d['terms']),'terms',len(pos),'positive outputs',
          len(safe),'raw or lower-rank sinks',round(time.monotonic()-start,2),'seconds OK',flush=True)
    if record:
        folder=here/'outputs'
        folder.mkdir(exist_ok=True)
        out=folder/path.name.replace('.strict.gz','.json.gz')
        # Intervals in integer units of 10^-15, with outward rounding.
        vals=[[s,(v*10**15)//neglo,((v+error[s])*10**15+neghi-1)//neghi] for s,v in sorted(lo.items()) if v or error[s]]
        obj={'source':src,'archive':path.name,'method':'normalized marked columns and pure peeling',
             'cuts':len(cuts),'h_cuts':sum(not key[2] for key in cuts),'terms':len(d['terms']),
             'peels':npeel,'outputs':vals,'decimal_scale':15,'known_sinks':len(safe)}
        tmp=out.with_suffix('.tmp')
        with gzip.open(tmp,'wt') as f:json.dump(obj,f,separators=(',',':'))
        tmp.replace(out)
    return src,bool(safe),larger

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('paths',nargs='+',type=Path);a.add_argument('--record',action='store_true')
    args=a.parse_args()
    for f in args.paths:audit(f,args.record)
