"""Costs and gains for a norm-normalized swap on the residual full strip."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'core_residual'))
from projectors import *


def full_values(shape,q,j):
    z=next(cells for cells in removals(shape,q) if len(cells)==q)
    residual=after(shape,j)
    eta=after(shape,z)
    marked=tuple(c for cell,c in z if (cell,c) not in j)
    p=q-len(j)
    dr=lambda s:dimension(s+(0,)*(q-len(s)))
    ratio=dr(residual)/dr(eta)
    vals=[(nu,scalar(marked,f,p),dr(nu)/dr(residual)) for nu,pi,f in outputs(residual,p)]
    norm=max(abs(a) for nu,a,d in vals)
    trace=sum(abs(a)*d for nu,a,d in vals)
    assert trace>=ratio/norm
    return ratio,norm,trace


if __name__=='__main__':
    shape=(12,12,12,5)
    for j in removals(shape,1):
        if j:
            ratio,norm,trace=full_values(shape,12,j)
            print(j,'dimension ratio',ratio,'swap norm',norm,'gain',float(ratio/norm),'optimal',float(trace))
