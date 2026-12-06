"""Extract unchecked packed types, or replay the signed checks in a batch checkpoint."""
import argparse
import gzip
import hashlib
import json
import os
import subprocess
import tempfile
from pathlib import Path

here=Path(__file__).resolve().parent
p=argparse.ArgumentParser()
p.add_argument('width',type=int,choices=[14,16,18])
p.add_argument('packed',type=Path)
p.add_argument('remaining',type=Path)
p.add_argument('--replay',type=Path,help='signed_prices executable')
p.add_argument('--before172',action='store_true',help='reconstruct the checkpoint preceding the order-172 tests')
args=p.parse_args()
raw=args.packed.read_bytes()
with gzip.open(here.parents[2]/'d13_durfee13'/'product_other_widths'/'d13_checkpoint.json.gz','rt') as stream:
    data=json.load(stream)[str(args.width)]
assert hashlib.sha256(raw).hexdigest()==data['sha256']
lines=raw.splitlines(keepends=True)
assert len(lines)==len(set(lines))==data['count']
covered=set()
with tempfile.TemporaryDirectory() as tmp:
    for block in data['blocks']:
        if args.before172 and block['name'].startswith('order 172'):continue
        indices=block['passed']
        assert len(indices)==len(set(indices))
        assert all(0<=i<len(lines) for i in indices)
        covered.update(indices)
        if not args.replay:continue
        if 'archive' in block:
            cmd=['python3',str(here/'mixed_height.py'),str(here/block['cases']),str(here/block['archive']),'--replay']
            assert set((here/block['cases']).read_bytes().splitlines(keepends=True))=={lines[i] for i in indices}
            subprocess.run(cmd,check=True)
        else:
            src=Path(tmp)/'cases.txt';out=Path(tmp)/'open.txt'
            src.write_bytes(b''.join(lines[i] for i in indices))
            cmd=[str(args.replay.resolve()),str(args.width),str(src),str(out),str(block['order'])]
            if block.get('adaptive'):cmd.append('adaptive')
            env=os.environ.copy()
            if block.get('numeric'):env['LIEB_NUMERIC_SIGN_SELECTION']='1'
            else:env.pop('LIEB_NUMERIC_SIGN_SELECTION',None)
            subprocess.run(cmd,check=True,env=env)
            assert out.read_bytes()==b'',block['name']
missing=[s for i,s in enumerate(lines) if i not in covered]
args.remaining.write_bytes(b''.join(missing))
print('width',args.width,'packed',len(lines),'certified',len(covered),'unresolved',len(missing))
