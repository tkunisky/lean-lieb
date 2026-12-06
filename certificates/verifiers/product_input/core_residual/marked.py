"""Residual masses and their sign inequalities on any marked contraction."""
from projectors import *


def mass_table(shape,q,cells,j):
    d=q
    z=tuple(c for _,c in j)
    p=q-len(j)
    residual=after(shape,j)
    outs=list(outputs(residual,p))
    # A common positive factor d(shape)/(C(q,k)d(residual)) is suppressed.
    norms=[]
    rows=[]
    for cell in cells:
        s=tuple(c for _,c in cell)
        if not set(z)<=set(s):
            g=0
        else:
            g=weight(z,s)*prod(Q(d+q-len(s)+c,d+c) for c in z)
        norms.append(g)
        t=tuple(c for c in s if c not in z)
        rows.append([g*mixed(d,p,t,pi,f) for _,pi,f in outs] if g else [0]*len(outs))
        assert sum(rows[-1])==g
    return norms,rows


def column(q,k,norms,rows,ids):
    return [(comb(q,k)-1)*g+2*sum(row[j] for j in ids) for g,row in zip(norms,rows)]


def target(r,q,s):
    return (prod(Q(r+2*q-1+c,r+t) for t,c in enumerate(s))
            -(-1)**len(s)*prod(Q(q-1+c,q-t) for t,c in enumerate(s)))
