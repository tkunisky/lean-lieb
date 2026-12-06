"""Use a single full-sector sign and bound proper-sector costs by Hilbert--Schmidt."""
from corner import *
from math import isqrt
from itertools import product
from functools import lru_cache


@lru_cache(120000)
def dim(q,shape):
    # Accept a polynomial or a mixed highest weight.
    a=shape+(0,)*(q-len(shape))
    return prod(a[i]-a[j]+j-i for i in range(q) for j in range(i+1,q))//prod(factorial(j) for j in range(1,q))


def entries(shape,q,z,j):
    residual=after(shape,j)
    p=q-1
    dr=dim(q,residual)
    top=tuple(c for pair,c in z if (pair,c) not in j)
    for nu,pi,f in outputs(residual,p):
        yield nu,scalar(top,f,p)*Q(dim(q,nu),dr),pi,f


def stripdata(q,r,shape):
    cells=list(removals(shape,q))
    top=next(j for j in cells if len(j)==q)
    rows=[]
    for j in cells:
        s=tuple(c for _,c in j)
        i=len(s)
        H=Q(prod(r+2*q-1+c for c in s),prod(range(r,r+i)))-(-1)**i*Q(prod(q-1+c for c in s),falling(q,i))
        rows.append((s,H,dim(q,mixed_shape(shape,q,q,j))))
    return top,rows


def one(q,shape,top,rows,j,exact):
    c=j[0][1]
    residual=after(shape,j)
    dims=dim(q,residual)*comb(2*q-2,q-1)
    costs=[]
    for s,H,dm in rows:
        if c not in s:continue
        g=weight((c,),s)*Q(2*q-len(s)+c,q+c)
        if not g:continue
        if len(s)==q:
            assert H<0
            need=-H/g
        else:
            assert H>0
            # Positive masses sum to one on the empty residual sector.
            B=1 if len(s)==1 else 1+isqrt(dims//dm)
            costs.append((g/H,q+B,s))
    v=list(entries(shape,q,top,j))
    trace=sum(abs(a) for _,a,_,_ in v)
    if trace<=q:return
    t=need/(trace-q)
    proper=[(g,s) for g,b,s in costs if t*g*b>1]
    if proper and not exact:return
    neg=[(pi,f) for nu,a,pi,f in v if a<0]
    for g,s in proper:
        left=tuple(x for x in s if x!=c)
        # Sign agrees with the maximal residual sector. Sum just the negative outputs.
        cost=q-1+2*sum(mixed(q,q-1,left,pi,f) for pi,f in neg)
        if t*g*cost>1:return
    return c,t,len(proper)


def test(q,z,exact):
    shape=tuple(sum(j-c>=i for j,c in enumerate(z,1)) for i in range(1,1+max(j-c for j,c in enumerate(z,1))))
    top,rows=stripdata(q,10,shape)
    for j in reversed(list(removals(shape,1))):
        if j:
            sol=one(q,shape,top,rows,j,exact)
            if sol:return sol


if __name__=='__main__':
    import json,time
    q=int(sys.argv[1])
    path=Path(sys.argv[2])
    idx,count=map(int,sys.argv[3:5])
    exact=int(sys.argv[5])
    done=0
    started=time.monotonic()
    for i,line in enumerate(path.read_text().splitlines()[idx:idx+count],idx):
        z=tuple(map(int,line.split()))
        sol=test(q,z,exact)
        if sol:
            c,t,n=sol
            print(i,'pass',c,str(t),'extra',n,flush=True)
            done+=1
        else:print(i,'unresolved',flush=True)
    print('tested',count,'passed',done,'seconds',time.monotonic()-started)
