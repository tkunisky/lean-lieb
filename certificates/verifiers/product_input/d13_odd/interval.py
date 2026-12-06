"""Run the GMP prefix verifier of Theorem 5.7 at height thirteen."""
from pathlib import Path
import argparse
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
previous=here.parent/'d12_even'
sys.path.insert(0,str(previous))
from shared import ratio,budgets

p=argparse.ArgumentParser()
p.add_argument('width',type=int,nargs='+')
p.add_argument('--output-dir',type=Path,required=True)
args=p.parse_args()
args.output_dir.mkdir(parents=True,exist_ok=True)
with tempfile.TemporaryDirectory() as temp:
    exe=Path(temp)/'interval'
    subprocess.run(['g++','-O2','-std=c++17',str(previous/'interval.cpp'),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
    for q in args.width:
        assert [k for k in range(2,q+1,2) if ratio(q,12,k)>1]==[q]
        out=args.output_dir/f'open-{q}.txt'
        print('checking',q,flush=True)
        subprocess.run([str(exe),str(q),'12',str(out)],check=True,text=True,
                       input=' '.join(map(str,budgets(q,12)))+'\n')
