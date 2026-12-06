"""Replay the stored rational certificates at odd widths eleven and thirteen.

Each record of d11_product/d11_w11_w13_odd.jsonl.gz names a restricted type by its column
heights and lists, for negative sectors Y of that type, a positive multiplier on the one-crossing
comparison of rank.py. The replay checks that the records are exactly the candidate types of
enumerate_types.py, in order, and that on every legal sector the mixed gap is at least the
weighted sum of the comparisons. verify.py proves the same types by one uniform rule and does
not read the archive.
"""
import json
import sys
from pathlib import Path
from enumerate_types import bad
from rank import Q,data
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from archives import text

records=[(tuple(h),terms) for h,terms in map(json.loads,text('d11_product/d11_w11_w13_odd.jsonl.gz').splitlines())]
assert [h for h,_ in records]==[h for q in (11,13) for h in bad(q,10)]
sectors=0
for h,terms in records:
    S,high,gap,cut=data(h,10)
    rest=list(gap)
    assert terms
    for y,k,w in terms:
        y=tuple(y)
        assert Q(w)>0 and k==1 and gap[S.index(y)]<0
        rest=[v-Q(w)*c for v,c in zip(rest,cut(y,k))]
    assert min(rest)>=0,h
    sectors+=len(S)
print('odd widths 11 and 13:',len(records),'types,',sectors,'sectors, every certificate valid',flush=True)
