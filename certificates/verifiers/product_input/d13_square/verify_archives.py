"""Replay the positive rational certificates in one or more height-13 archives."""
import argparse
import gzip
import json
import rank
from pathlib import Path
from rank import verify, verify_general

p=argparse.ArgumentParser()
p.add_argument('files',type=Path,nargs='+')
p.add_argument('--width',type=int,default=13)
args=p.parse_args()
rank.set_width(args.width)
certified=set()
for path in args.files:
    count=sectors=0
    stream=gzip.open(path,"rt") if path.suffix==".gz" else path.open()
    for line in stream:
        h,terms=json.loads(line)
        if not terms:continue
        h=tuple(h)
        assert h not in certified
        if isinstance(terms[0][0],int):
            sectors+=verify(h,terms)
        else:
            sectors+=verify_general(h,terms)
        certified.add(h)
        count+=1
        if count%100==0:print(path.name,'verified',count,'types;',sectors,'sectors',flush=True)
    print(path.name,'finished',count,'types;',sectors,'sectors',flush=True)
