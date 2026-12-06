"""Regenerate all hook-product exceptions (d10_hooks/) and replay the explicit (q+c) rule."""
from concurrent.futures import ProcessPoolExecutor
from collections import Counter
from batch import candidates
from rule import solve
import sys


def check(z):
    ans=solve(12,z)
    assert ans and ans[0]=='single',z
    return ans[1]


if __name__=='__main__':
    zs=candidates()
    assert len(zs)==1712
    workers=int(sys.argv[1]) if len(sys.argv)>1 else 1
    with ProcessPoolExecutor(max_workers=workers) as pool:
        counts=Counter(pool.map(check,zs,chunksize=2))
    print('restricted types',sum(counts.values()),'type counts by number of sectors needing exact determinants',dict(sorted(counts.items())))
