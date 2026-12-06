"""Verify that the exact certificates cover all necessary packed types and report core counts."""
import argparse
from collections import Counter
from hashlib import sha256
import gzip
from pathlib import Path
from itertools import combinations_with_replacement
import subprocess
import tempfile
import sys
import os
import json

here=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("verifier", type=Path)
parser.add_argument("limit", type=int)
parser.add_argument("archives", nargs="+", type=Path)
parser.add_argument("--prior-signed",type=Path,help="replay earlier d13_packed/ passes for any required type absent from the archives")
parser.add_argument("--shape",help="verify just this thirteen-row core, given as comma-separated row lengths")
parser.add_argument("--mixed",nargs="+",type=Path,default=[],help="also replay explicit sign selections in the d13_packed/mixed_height.py JSONL format")
args=parser.parse_args()
with gzip.open(here.parents[2]/"d13_durfee13"/"product_w18"/"packed-18.txt.gz","rb") as stream:
    packed=stream.read()
# Digest recorded by d13_checkpoint.json.gz at width 18.
with gzip.open(here.parents[2]/"d13_durfee13"/"product_other_widths"/"d13_checkpoint.json.gz","rt") as stream:
    checkpoint=json.load(stream)["18"]
digest=checkpoint["sha256"]
assert sha256(packed).hexdigest()==digest
profiles={}
for line in packed.splitlines():
    z=tuple(map(int,line.split()))
    top=sum(1<<(c+11) for c in z)
    heights=tuple(j-c for j,c in enumerate(z,1))
    assert len(z)==18 and 12>=heights[0] and heights[-1]>=1
    assert heights==tuple(sorted(heights,reverse=True))
    profiles[top]=heights[13:]
assert len(profiles)==11250
required={top for top,heights in profiles.items() if 174+sum(heights)<=args.limit}
shape=None
if args.shape:
    shape=tuple(map(int,args.shape.split(",")))
    assert len(shape)==13 and 18==shape[0] and shape[-1]>=13
    assert shape==tuple(sorted(shape,reverse=True)) and sum(shape)<=args.limit
    heights=tuple(sum(row>=col for row in shape[1:]) for col in range(14,19))
    required={top for top,h in profiles.items() if all(x<=y for x,y in zip(h,heights))}
seen=set()
for path in args.archives:
    with gzip.open(path,"rb") as stream:
        allrows=stream.readlines()
    rows=[]
    for line in allrows:
        top=int(line.split()[0])
        if top not in required:continue
        assert top in profiles and top not in seen
        seen.add(top)
        rows.append(line)
    if rows:subprocess.run([args.verifier.resolve(),"18"],input=b"".join(rows),check=True)
if args.mixed:
    sys.path.insert(0,str(here.parent/"d13_packed"))
    import mixed_height
    for path in args.mixed:
        with (gzip.open(path,"rt") if path.suffix==".gz" else path.open()) as stream:
            for line in stream:
                z,terms=json.loads(line)
                top=sum(1<<(c+11) for c in z)
                if top not in required or top in seen:continue
                assert len(z)==18 and tuple(sorted(set(z)))==tuple(z) and terms
                assert mixed_height.recheck.verify(tuple(z),terms)>=0
                seen.add(top)
missing=required-seen
if missing and args.prior_signed:
    before=len(missing)
    lines=packed.splitlines(keepends=True)
    masks=[sum(1<<(int(c)+11) for c in line.split()) for line in lines]
    with tempfile.TemporaryDirectory() as dirname:
        tmp=Path(dirname)
        for block in checkpoint["blocks"]:
            needed=[i for i in block["passed"] if masks[i] in missing]
            if not needed:continue
            if "archive" in block:
                root=here.parent/"d13_packed"
                cases=(root/block["cases"]).read_bytes()
                assert set(cases.splitlines(keepends=True))=={lines[i] for i in block["passed"]}
                subprocess.run([sys.executable,root/"mixed_height.py",root/block["cases"],root/block["archive"],"--replay"],check=True)
            else:
                src=tmp/"input";dst=tmp/"open"
                src.write_bytes(b"".join(lines[i] for i in needed))
                env=os.environ.copy()
                if block.get("numeric"):env["LIEB_NUMERIC_SIGN_SELECTION"]="1"
                else:env.pop("LIEB_NUMERIC_SIGN_SELECTION",None)
                cmd=[args.prior_signed.resolve(),"18",src,dst,str(block["order"])]
                if block.get("adaptive"):cmd.append("adaptive")
                subprocess.run(cmd,check=True,env=env)
                assert dst.read_bytes()==b""
            missing.difference_update(masks[i] for i in needed)
    print("verified additional earlier signed decisions:",before-len(missing))
assert not missing, f"{len(missing)} types missing through {args.limit}"
if shape:
    print("certified",shape,"in order",sum(shape),"using",len(required),"packed types")
    sys.exit(0)
counts=Counter()
for hs in combinations_with_replacement(range(13),5):
    n=174+sum(hs)
    if n<=args.limit: counts[n]+=1
print(f"width 18 through order {args.limit}: {sum(counts.values())} cores; {len(seen)} archived types")
print("cores by order:",sorted(counts.items()))
