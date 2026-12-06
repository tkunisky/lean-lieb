"""Recheck each remaining prefix leaf using the individual dyadic square roots."""
import argparse
from pathlib import Path
from check import prices, gap, newton
from slices import slice_gains

def test(z, shared, single):
    q=len(z)
    h=gap(q,12,z)
    gains=slice_gains(z)
    extra=[max(0,g-c) for g,c in zip(gains,newton(q,z))]
    return h+max(sum(a*b for a,b in zip(shared,extra)),max(a*b for a,b in zip(single,extra)))>=0

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('q',type=int)
    p.add_argument('folder',type=Path)
    a=p.parse_args()
    price=prices(a.q,12)
    checked=failed=0
    with (a.folder/f'profile-{a.q}.txt').open() as src, (a.folder/f'leaves-{a.q}.txt').open('w') as dst:
        for line in src:
            checked+=1
            if not test(tuple(map(int,line.split())),price[:a.q-1],price[a.q-1:]):
                failed+=1
                dst.write(line)
            if checked%1000==0:print('checked',checked,'unresolved',failed,flush=True)
    print('width',a.q,'checked',checked,'unresolved',failed,flush=True)
