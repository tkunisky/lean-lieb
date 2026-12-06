"""Replay each cut as integer products of the Vandermonde minors of pieri_audit.py and check zero trace."""
import argparse,ctypes as C
from fractions import Fraction
from math import prod
from pathlib import Path
import subprocess,tempfile
from audit_strict import pa,linear_forms,ordinary_columns,BITS,UNIT,audit
here=Path(__file__).resolve().parent
lib=None

def library():
    global lib
    if lib is None:
        with tempfile.TemporaryDirectory() as work:
            target=Path(work)/'replay.so'
            subprocess.run(['g++','-O3','-std=c++17','-shared','-fPIC',here/'replay_kernel.cpp','-lgmpxx','-lgmp','-o',target],check=True)
            lib=C.CDLL(str(target))
    return lib

def strings(xs):
    data=[str(v).encode() for v in xs]
    return (C.c_char_p*len(data))(*data)

def inds(xs):
    return (C.c_int*len(xs))(*xs)

def cut_sum(p,b,flip,terms,compare=False):
    outs=pa.h_additions(b,p);n=len(outs)
    shapes=[pa.tr(t) if flip else t for t in outs]
    degrees=[pa.flam(t) for t in shapes]
    valid={tuple(sorted(pa.content(c) for c in z)):z for z in pa.h_removals(b,p)}
    marks=list(terms);prices=list(terms.values())
    assert all(m and m in valid for m in marks) and sum(prices)<1<<63
    old={pa.content(c):c[1] for m in marks for c in valid[m]}
    sites=sorted(old);ix={z:i for i,z in enumerate(sites)}
    nums=[];dens=[]
    for out in outs:
        added=[(i,j) for i,l in enumerate(out) for j in range(b[i] if i<len(b) else 0,l)]
        used={j for i,j in added};contents=[j-i for i,j in added]
        for z in sites:
            f=Fraction(0) if old[z] in used else Fraction(prod(x-z+1 for x in contents),prod(x-z for x in contents))
            nums.append(f.numerator);dens.append(f.denominator)
    forms,subs=linear_forms(marks)
    closed={ss[k:] for ss in subs for k in range(len(ss)+1)}
    subs=sorted(closed,key=lambda t:(len(t),t));pos={t:i for i,t in enumerate(subs)}
    prior=[0]+[pos[t[1:]] for t in subs[1:]]
    site=[0]+[ix[t[0]] for t in subs[1:]]
    offsets=[0];products=[];weights=[]
    for form in forms:
        for ss,v in form:products.append(pos[ss]);weights.append(v)
        offsets.append(len(products))
    high=(C.c_int64*n)();low=(C.c_uint64*n)();err=(C.c_uint64*n)()
    rc=library().replay(n,len(sites),len(subs),len(marks),BITS,
            strings(degrees),strings(nums),strings(dens),inds(prior),inds(site),
            inds(offsets),inds(products),strings(weights),(C.c_int64*len(prices))(*prices),
            inds([-1 if flip and len(m)%2 else 1 for m in marks]),high,low,err)
    assert rc==0,('GMP replay error',rc)
    lower=[(h<<64)+l for h,l in zip(high,low)];err=list(err)
    if compare:
        ref=[0]*n;wide=[0]*n
        for w,(sh,vals) in zip(prices,ordinary_columns(p,b,flip,marks)):
            assert sh==shapes
            pk=max(map(abs,vals))
            for i,v in enumerate(vals):
                q,r=divmod(v*UNIT,pk);ref[i]+=q*w;wide[i]+=bool(r)*w
        assert ref==lower and err==wide
    return shapes,lower,err

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('paths',nargs='+',type=Path)
    a.add_argument('--record',action='store_true');a.add_argument('--compare',action='store_true')
    args=a.parse_args()
    for path in args.paths:audit(path,args.record,lambda *v:cut_sum(*v,compare=args.compare))
