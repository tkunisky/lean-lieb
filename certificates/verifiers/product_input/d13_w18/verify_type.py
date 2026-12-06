"""Replay specified packed masks with the independent exact formulas in Theorem 5.7 and Theorem 5.7."""
import argparse
from fractions import Fraction
import gzip
from math import prod
from pathlib import Path
import sys

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/"d13_packed"))
import mixed_height
import replay

def minus_outputs(z,mark):
    q=len(z)
    p=q-len(mark)
    mu=replay.remove(z,mark)
    left=tuple(c for c in z if c not in mark)
    coeff,_=replay.expansion(q,p,left)
    labels=sorted(replay.subs(left),key=len)
    negative=[]
    for i,nu in enumerate(replay.additions(mu,p)):
        factors=replay.factors(mu,nu)
        scale=prod(factors[c].denominator for c in left)
        values={():scale}
        for s in labels[1:]:
            f=factors[s[0]]
            values[s],rem=divmod(values[s[1:]]*f.numerator,f.denominator)
            assert not rem
        if sum(v*values[j] for j,v in coeff)<0:
            negative.append(i)
    return negative

def verify(line):
    raw,*fields=line.split()
    key=int(raw)
    z=tuple(i-11 for i in range(32) if key&(1<<i))
    assert len(z)==18 and len(fields)%3==0
    terms=[]
    for kind,arg,w in zip(fields[::3],fields[1::3],fields[2::3]):
        arg=int(arg)
        if kind in ("s","m"):
            assert 1<=arg<18
            terms.append((arg-1+(17 if kind=="m" else 0),[],w))
        else:
            assert kind=="r" and arg and not (arg & ~key)
            mark=tuple(c for c in z if arg&(1<<(c+11)))
            terms.append((mark,minus_outputs(z,mark),w))
    slack=mixed_height.recheck.verify(z,terms)
    assert slack>=0
    return key,len(terms)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("archives",nargs="+",type=Path)
    p.add_argument("--masks",nargs="+",type=int,required=True)
    args=p.parse_args()
    expected=set(args.masks)
    for path in args.archives:
        with gzip.open(path,"rt") as stream:
            for line in stream:
                key=int(line.split(maxsplit=1)[0])
                if key in expected:
                    key,n=verify(line)
                    print("verified mask",key,"terms",n,flush=True)
                    expected.remove(key)
    assert not expected,expected
