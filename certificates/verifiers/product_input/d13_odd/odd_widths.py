"""Run the exact degree-(q-1) one-box screen at the remaining odd widths."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'d12_odd'))
from odd import candidates
from math import comb

p=argparse.ArgumentParser()
p.add_argument('width',nargs='+',type=int)
p.add_argument('--dir',type=Path,required=True)
args=p.parse_args()
args.dir.mkdir(parents=True,exist_ok=True)
with tempfile.TemporaryDirectory() as temp:
    exe=Path(temp)/'screen'
    subprocess.run(['g++','-O2','-std=c++17',str(here.parent/'d13_square'/'screen.cpp'),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
    for q in args.width:
        sizes=[(b,k) for b in range(1,q+1) for k in range(2,b+1,2)
               if comb(12+k-1,k)*comb(q+b-2,k)>comb(q,k)*comb(12+2*q+b-2,k)]
        assert all(k==q-1 and b in (q-1,q) for b,k in sizes)
        print('checking width',q,flush=True)
        with (args.dir/f'odd-{q}.txt').open('w') as out:
            run=subprocess.Popen([str(exe),str(q)],stdin=subprocess.PIPE,stdout=out,text=True)
            for b,k in sizes:
                for heights in candidates(q,12,b,k):
                    print(*heights,file=run.stdin)
            run.stdin.close()
            assert run.wait()==0
