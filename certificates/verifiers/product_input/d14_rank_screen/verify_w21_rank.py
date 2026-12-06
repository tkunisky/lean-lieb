"""Regenerate the odd-width one-box misses, replay prices, and summarize coverage."""
import argparse
from collections import Counter
import gzip
from pathlib import Path
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from run_screen import launch

def build(src,dest):
    subprocess.run(['g++','-std=c++17','-O3',src,'-lgmpxx','-lgmp','-o',dest],check=True)

def rows(path):
    with (gzip.open(path,'rt') if path.suffix=='.gz' else path.open()) as f:
        yield from f

def check(q,queue,archives,exe):
    pending={tuple(map(int,row.split())) for row in rows(queue)}
    if len(pending)!=sum(1 for _ in rows(queue)):raise ValueError('repeated one-box miss')
    print('width',q,'one-box misses',len(pending),flush=True)
    for path in archives:
        proc=subprocess.Popen([exe,str(q),'reduced'],stdin=subprocess.PIPE,text=True)
        try:
            for line in rows(path):
                values=line.split()
                b=int(values[0])
                typ=tuple(map(int,values[1:b+1]))
                pending.remove(typ)
                proc.stdin.write(line)
        finally:
            proc.stdin.close()
            code=proc.wait()
            if code:raise RuntimeError(f'{path}: checker exit {code}')
    print('width',q,'remaining',len(pending),flush=True)
    for b in (q-1,q):
        mins=Counter(q+182+sum(h[14:]) for h in pending if len(h)==b)
        print('width',q,'number of columns',b,'remaining by least core order',sorted(mins.items()))
    return pending

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('width',type=int)
    p.add_argument('archives',type=Path,nargs='*')
    p.add_argument('--queue',type=Path)
    p.add_argument('--checker',type=Path)
    p.add_argument('--open',type=Path)
    args=p.parse_args()
    q=args.width
    with tempfile.TemporaryDirectory() as d:
        tmp=Path(d)
        queue=args.queue
        if queue is None:
            build(here/'screen.cpp',tmp/'screen')
            queue=tmp/'misses'
            launch(q,tmp/'screen',queue)
        if args.checker is None:
            exe=tmp/'verify'
            build(here/'verify_rank.cpp',exe)
        else:
            exe=args.checker.resolve()
        files=args.archives or sorted(here.glob(f'prices-{q}-*.txt.gz'))
        pending=check(q,queue,files,exe)
        if args.open:
            with args.open.open('w') as f:
                for h in sorted(pending,key=lambda v:(len(v),v)):
                    print(*h,file=f)
