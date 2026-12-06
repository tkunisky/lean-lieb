"""Check the first-row height drop at height eleven outside widths eleven through fourteen."""
from check import ratio, budgets, failing_types, full_pass

r=10
for q in range(15,75):
    sizes=[i for i in range(2,q+1,2) if ratio(q,r,i)>1]
    if not sizes:
        continue
    assert sizes==[q]
    prices=budgets(q,r)
    count=0
    for z in failing_types(q,r):
        assert full_pass(q,r,z,prices),(q,z)
        count+=1
    print('width',q,'full removals repaired',count,flush=True)
print('all widths 15 through 74 passed')

from math import comb
for q in range(11,15):
    b=q-1
    for i in range(2,b+1,2):
        assert comb(r+i-1,i)*comb(q+b-2,i)<=comb(q,i)*comb(r+2*q+b-2,i)
print('widths 11 through 14 passed with second row shorter')
