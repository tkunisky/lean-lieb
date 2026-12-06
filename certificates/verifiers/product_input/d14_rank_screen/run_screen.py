"""Enumerate all candidate long types and run the reduced one-box test."""
from math import comb
from pathlib import Path
import subprocess
import sys

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from odd_cases import inputs

def launch(q,binary,dst):
    with dst.open('w') as f:
        proc=subprocess.Popen([binary,str(q)],stdin=subprocess.PIPE,stdout=f,text=True)
        for b in (q-1,q):
            for h in inputs(q,b):
                print(*h,file=proc.stdin)
        proc.stdin.close()
        if proc.wait(): raise RuntimeError(proc.returncode)

if __name__=='__main__':
    binary=Path(sys.argv[1]).resolve()
    dst=Path(sys.argv[2])
    for q in map(int,sys.argv[3:]):
        launch(q,binary,dst/f'reduced-{q}.txt')
