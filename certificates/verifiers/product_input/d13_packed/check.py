"""Generate exact single-degree prices, then check all prefixes at height thirteen."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'d12_even'))
from shared import budgets, gap, newton, ratio, hooks
from fractions import Fraction as F

def prices(q,r):
    single=[None]*(q-1)
    for i in range(1,q):
        for s in hooks['corners'](1-r,q-1,i):
            h=gap(q,r,s)
            assert h>=0
            for j,a in enumerate(newton(q,s)):
                if a:
                    val=F(h,a)
                    if single[j] is None or val<single[j]:single[j]=val
    return budgets(q,r)+single

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('width',type=int,nargs='+')
    p.add_argument('--dir',type=Path,required=True)
    args=p.parse_args()
    args.dir.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'profile'
        subprocess.run(['g++','-O2','-std=c++17',str(here/'profile.cpp'),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
        for q in args.width:
            assert [i for i in range(2,q+1,2) if ratio(q,12,i)>1]==[q]
            print('checking',q,flush=True)
            subprocess.run([str(exe),str(q),'12',str(args.dir/f'profile-{q}.txt')],text=True,
                           input=' '.join(map(str,prices(q,12)))+'\n',check=True)
