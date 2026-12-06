"""Check two closed-form choices of the shares assigned to the marked corners."""
from corner_weights import columns,Q,mixed
from pathlib import Path
import sys


def solve(q,z,r=10):
    rows,infos,columns_by_corner=columns(q,z,r)
    if not infos:return
    caps=[]
    for (c,t,neg),col in zip(infos,columns_by_corner):
        i=next(i for i,(s,_,_) in enumerate(rows) if s==(c,))
        caps.append(1/(col[i][0]*col[i][1]))
    for name,raw in [('single',caps),('max',[1/max(g*b for g,b in col) for col in columns_by_corner])]:
        w=[x/sum(raw) for x in raw]
        extra=0
        for i,(s,_,_) in enumerate(rows):
            if sum(x*col[i][0]*col[i][1] for x,col in zip(w,columns_by_corner))<=1:continue
            extra+=1
            total=0
            for x,(c,t,neg),col in zip(w,infos,columns_by_corner):
                g,b=col[i]
                if g:
                    left=tuple(a for a in s if a!=c)
                    total+=x*g*(q-1+2*sum(mixed(q,q-1,left,pi,f) for pi,f in neg))
            if total>1:break
        else:
            return name,extra


if __name__=='__main__':
    from concurrent.futures import ProcessPoolExecutor
    def job(z):
        return ' '.join(map(str,z))+' | '+str(solve(12,z))
    path=Path(sys.argv[1])
    zs=[tuple(map(int,l.split())) for l in path.read_text().splitlines()]
    with ProcessPoolExecutor(max_workers=int(sys.argv[2])) as pool:
        for line in pool.map(job,zs,chunksize=2):print(line,flush=True)
