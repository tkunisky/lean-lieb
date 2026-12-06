"""Check every height-thirteen width not already in the analytic wide regime."""
import sys
from math import comb
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'d12_even'))
from shared import ratio
r=12
for q in range(13,50):
    failures=[(b,k) for b in range(1,q+1) for k in range(2,b+1,2)
              if comb(r+k-1,k)*comb(q+b-2,k)>comb(q,k)*comb(r+2*q+b-2,k)]
    assert sorted({k for b,k in failures})==[k for k in range(2,q+1,2) if ratio(q,r,k)>1]
    if failures:print(q,*failures)
