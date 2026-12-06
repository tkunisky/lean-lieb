"""Enumerate all width-twelve exceptions to the hook-product bound (d10_hooks/) and test the full-sector signs."""
from screen import *
from concurrent.futures import ProcessPoolExecutor


def proposal(z):
    sol=test(12,z,True)
    return ' '.join(map(str,z))+' | '+('unresolved' if sol is None else ' '.join(map(str,sol)))


def candidates():
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'d10_hooks'))
    from check import budgets,failing_types,full_pass
    prices=budgets(12,10)
    return [z for z in failing_types(12,10) if not full_pass(12,10,z,prices)]


if __name__=='__main__':
    with ProcessPoolExecutor(max_workers=3) as pool:
        for line in pool.map(proposal,candidates(),chunksize=2):
            print(line,flush=True)
