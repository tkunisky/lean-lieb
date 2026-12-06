"""Replay the height-twelve proof, including the prefix partition and all exceptional types."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

here=Path(__file__).resolve().parent
archives=here.parents[2]/'d12_product'
# Counts after prefix pruning and after rounding each square root downward.
expected={12:(8617,1805),14:(29462,1855),16:(36733,278),18:(375,0),20:(0,0),22:(0,0)}

def run(name,*args,env=None):
    subprocess.run([sys.executable,str(here/name),*map(str,args)],env=env,check=True)

def line_count(path):
    with path.open() as stream:
        return sum(1 for _ in stream)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('widths',type=int,nargs='*',default=list(expected))
    parser.add_argument('--python-prefix',action='store_true',
                        help='use the standard-library prefix enumeration in place of C++/GMP')
    args=parser.parse_args()
    assert all(q in expected for q in args.widths)
    with TemporaryDirectory() as directory:
        tmp=Path(directory)
        if not args.python_prefix:
            run('run_interval.py',*args.widths,env={**os.environ,'LIEB_INTERVAL_OUTPUT':directory})
        for q in args.widths:
            prefix_count,exception_count=expected[q]
            path=tmp/f'open-{q}.txt'
            if args.python_prefix:
                from prefix_check import leaves
                with path.open('w') as stream:
                    for z in leaves(q,11):
                        print(*z,file=stream)
            assert line_count(path)==prefix_count
            if prefix_count:
                run('slices.py',path)
                remaining=tmp/f'slices-{q}-open.txt'
                assert line_count(remaining)==exception_count
                if exception_count:
                    run('recheck.py',remaining,archives/f'd12_w{q}_prices.jsonl.gz')
            print('height 12 width',q,'verified',flush=True)
