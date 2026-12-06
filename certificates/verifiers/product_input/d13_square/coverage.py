"""Rebuild the first screen and check that the two rational archives cover its complement."""
import gzip
import json
from pathlib import Path
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
archives=here.parents[2]/'d13_durfee13'/'product_square13'
with tempfile.TemporaryDirectory() as tmp:
    exe=Path(tmp)/'screen'
    subprocess.run(['g++','-O2','-std=c++17',str(here/'screen.cpp'),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
    candidates=subprocess.check_output([sys.executable,str(here/'candidates.py')])
    assert len(candidates.splitlines())==16374
    screen=subprocess.run([str(exe)],input=candidates,stdout=subprocess.PIPE,check=True)
with gzip.open(archives/'d13_square13_unresolved.txt.gz','rb') as f:assert screen.stdout==f.read()
remaining=[tuple(map(int,line.split())) for line in screen.stdout.splitlines()]
assert len(remaining)==len(set(remaining))==2801
def read(stream):
    return [(tuple(h),terms) for h,terms in map(json.loads,stream)]
with gzip.open(archives/'d13_square13_rank.jsonl.gz','rt') as f:rank=read(f)
assert [h for h,t in rank]==remaining
with gzip.open(archives/'d13_square13_signed.jsonl.gz','rt') as f:signed=read(f)
assert [h for h,t in signed]==[h for h,t in rank if not t]
assert len(signed)==1129 and all(t for h,t in signed)
print('all 16374 candidate types accounted for; 13573 interval, 1672 marked rank, 1129 signed')
