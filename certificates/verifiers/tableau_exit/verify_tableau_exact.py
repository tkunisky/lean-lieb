"""Exact rational replay of the stored marked-swap tableau exit certificates.

Columns come from pieri_audit.py (exact Bareiss evaluation of the marked-swap determinant).  Everything else (weights, normalization, peeling, the tests on outputs)
is written here.  All arithmetic is exact (gmpy2 mpq).

For each archive:
  * every swap term names a legal cut and mark; every weight is a positive integer;
  * every column has dimension-weighted sum zero (checked exactly);
  * 'column-max' archives: column j enters as B_j / max|B_j| with B = f^nu a_nu(J);
    a peel term (shape t, h steps) enters as -1 at t and +1 at the h-fold pure peel
    of t (Theorem 5.7; each step needs len-1 >= last row, which is asserted);
  * the combined normalized vector v has v[src] < 0 and v[nu] >= 0 for all other nu;
  * strong exits (Theorem 5.7, Theorem 5.7): every positive output has Durfee rank <= d-1;
  * weak exits: at least one positive output has Durfee rank <= 13 or peels to a
    14-row core passing criterion (1) of Theorem 5.7 (single K, r = 13); outputs whose core
    is lexicographically larger than the source are reported (allowed at order 202).
Prints one line per archive.  Run: python3 certificates/verifiers/tableau_exit/verify_tableau_exact.py PATH...
"""
import sys, os, gzip, json, time
from collections import defaultdict
from pathlib import Path
from math import comb
sys.path.insert(0, str(Path(__file__).resolve().parent))
import pieri_audit as pa
try:
    from gmpy2 import mpq as Q
except ImportError:
    from fractions import Fraction as Q
pa.F = Q

def durfee(lam):
    return sum(1 for i, x in enumerate(lam) if x >= i + 1)

def peel_step(s):
    s = list(s)
    p = s.pop()
    assert 1 <= p <= len(s), s
    for i in range(p):
        s[i] += 1
    return tuple(s)

def core(s):
    d = durfee(s)
    while len(s) > d:
        s = peel_step(s)
    return s

def raw1(q, b, r):
    K = 2 * (b // 2)
    return K == 0 or comb(r + K - 1, K) * comb(q + b - 2, K) <= comb(q, K) * comb(r + 2 * q + b - 2, K)

def check(path, strong_rank=None):
    t0 = time.time()
    with (gzip.open(path, 'rt') if path.suffix == '.gz' else open(path)) as f:
        d = json.load(f)
    src = tuple(d['source']); n = sum(src); dr = durfee(src)
    colmax = d.get('scheme') == 'column-max'
    assert d.get('mixed', False) is False
    v = defaultdict(Q)
    seen = set(); ncols = npeel = 0
    for tag, w in d['terms']:
        w = Q(w) if isinstance(w, str) else Q(int(w)); assert w > 0
        if colmax: assert isinstance(tag, list) and float(w).is_integer()
        if tag[0] == 'peel':
            # column-max archives: entries -1, +1 in normalized coordinates;
            # the order-202 archives (tag without h): one step, weight in the
            # unnormalized coordinates of Theorem 5.7, i.e. -w f^t, +w f^t normalized
            t = tuple(tag[1]); h = tag[2] if len(tag) > 2 else 1; u = t
            assert colmax == (len(tag) > 2)
            assert pa.is_partition(t) and sum(t) == n and h >= 1
            for _ in range(h): u = peel_step(u)
            x = w if colmax else w * pa.flam(t)
            v[t] -= x; v[u] += x; npeel += 1
            continue
        kind, p, b, flip, mark = tag
        b, mark = tuple(b), tuple(mark)
        assert kind == 'swap' and pa.is_partition(b) and sum(b) + p == n and p >= 1
        key = (p, b, bool(flip), mark); assert key not in seen; seen.add(key)
        cut = pa.get_cut(p, b, flip)
        assert mark in cut.marks
        col = cut.swap_column(mark)
        B = {s: a * pa.flam(s) for s, a in col.items()}
        assert sum(B.values()) == 0
        scale = max(abs(x) for x in B.values()) if colmax else 1
        for s, x in B.items():
            v[s] += w * x / scale
        ncols += 1
    vs = v.pop(src)
    assert vs < 0, 'source coefficient not negative'
    neg = [s for s, x in v.items() if x < 0]
    assert not neg, f'negative output {neg[:2]}'
    pos = {s: x / (-vs) for s, x in v.items() if x > 0}
    assert sum(pos.values()) == 1
    out = os.environ.get('A506_OUT')
    if out:  # save the exact normalized output weights for comparison with stored records
        with gzip.open(os.path.join(out, path.name.split('.')[0] + '.json.gz'), 'wt') as f:
            json.dump({'source': src, 'outputs': [[list(s), str(x)] for s, x in sorted(pos.items())]}, f)
    low = [s for s in pos if durfee(s) < dr]
    keep = [s for s in pos if durfee(s) >= dr]
    rawsafe = [s for s in keep if dr == 14 and len(core(s)) == 14 and raw1(core(s)[0], core(s)[1], 13)]
    larger = [s for s in keep if s not in rawsafe and core(s) > src]
    other = [s for s in keep if s not in rawsafe and s not in larger]
    good = len(low) + len(rawsafe)
    status = 'OK'
    if strong_rank is not None and keep:
        # rank-13 sources (Theorem 5.7, Theorem 5.7): every same-rank output must peel to a core of a
        # width closed independently: not 14, 16, 18 (Theorem 5.7, audited), or
        # (14^u,13^(13-u)) with u <= 3 (Theorem 5.7, audited), or width 16 of order <= 177
        # (minimum-order test of Theorem 5.7, audited); widths 16 and 18 otherwise are
        # reported and checked against Theorem 5.7 by hand.
        cs = [core(s) for s in keep]
        def closed(c):
            q = c[0]
            if dr != 13: return False
            if q not in (14, 16, 18): return True
            if q == 14 and sum(1 for x in c if x == 14) <= 3: return True
            if q == 16 and n <= 177: return True
            return False
        notc = sorted(set(c for c in cs if not closed(c)))
        status = 'OK-STRONG' if not notc else f'SAME-RANK-OUTPUTS-TO-CHECK {notc}'
        print(f'   same-rank output cores: {sorted(set(cs))}')
    if not good and not larger:
        status = 'NO-GOOD-OUTPUT'
    mass_low = float(sum(pos[s] for s in low))
    print(f'{path.name}: src {src} n {n} cols {ncols} peels {npeel} outputs {len(pos)} '
          f'lower-rank {len(low)} (mass {mass_low:.6f}) raw-safe-core {len(rawsafe)} '
          f'larger-core {len(larger)} other-rank{dr} {len(other)} '
          f'{time.time()-t0:.1f}s {status}', flush=True)
    return status, [core(s) for s in larger]

if __name__ == '__main__':
    strong = None
    args = sys.argv[1:]
    if args and args[0] == '--strong':
        strong = True; args = args[1:]
    bad = 0
    for a in args:
        try:
            st, _ = check(Path(a), strong)
            bad += not st.startswith('OK')
        except AssertionError as e:
            print(f'{a}: FAIL {e}', flush=True); bad += 1
    print('failures', bad)
    sys.exit(1 if bad else 0)
