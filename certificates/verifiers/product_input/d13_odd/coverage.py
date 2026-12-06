"""Check that the rational certificate archives cover every interval miss."""
import gzip
import json
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
archives=here.parents[2]/'d13_durfee13'/'product_other_widths'
root=Path(sys.argv[1])
for q in (15,17,19):
    lines=(root/f'odd-{q}.txt').read_text().splitlines()
    pending=[tuple(map(int,line.split())) for line in lines]
    assert len(pending)==len(set(pending))
    original=len(pending)
    stages=['rank','signed'] if q==15 else ['rank']
    for stage in stages:
        stream=gzip.open(archives/f'd13_w{q}_{stage}.jsonl.gz','rt')
        with stream as f:records=[(tuple(h),t) for h,t in map(json.loads,f)]
        assert [h for h,t in records]==pending
        pending=[h for h,t in records if not t]
    assert not pending
    print('width',q,'all',original,'interval misses covered',flush=True)
