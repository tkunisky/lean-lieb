"""Independent exact rational verifier for marked Pieri-swap certificates (Theorem 5.5).

Computes marked-swap scalars directly from the closed-form determinant formula via integer
Bareiss elimination:
  * horizontal cut on base b with symmetric p-block: for each nonempty horizontal removal J
    of b with |J| <= p, sum_nu a_nu(J) I_nu(A) >= 0 (nu over b + horizontal p-strip);
  * vertical cut on base beta: sign twist of the horizontal cut on beta' = transpose(beta);
  * level-one mixed projector eigenvalues via the shifted Vandermonde weight w(J, S + tail).

Run from the repository root:
  python3 certificates/verifiers/tableau_exit/pieri_audit.py PATH...
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial
import json
import sys
import time
from pathlib import Path


def tr(s):
    s = tuple(s)
    if not s:
        return ()
    return tuple(sum(1 for x in s if x > j) for j in range(s[0]))


def is_partition(s):
    return all(s[i] >= s[i + 1] for i in range(len(s) - 1)) and all(x > 0 for x in s)


@lru_cache(None)
def hook_product(s):
    st = tr(s)
    out = 1
    for i, row in enumerate(s):
        for j in range(row):
            out *= (row - j - 1) + (st[j] - i - 1) + 1
    return out


@lru_cache(None)
def flam(s):
    """Number of standard Young tableaux."""
    return factorial(sum(s)) // hook_product(s)


@lru_cache(None)
def gl_dim(s, D):
    """Dimension of the GL_D irreducible with highest weight s (a partition)."""
    if len(s) > D:
        return 0
    num = 1
    for i, row in enumerate(s):
        for j in range(row):
            num *= D + j - i
    return F(num, hook_product(s))


@lru_cache(None)
def h_additions(b, p):
    """All nu with nu/b a horizontal strip of size p."""
    b = tuple(b)
    rows = len(b)
    out = []

    def rec(i, left, cur):
        if i == rows + 1:
            if left == 0:
                nu = tuple(x for x in cur if x)
                out.append(nu)
            return
        # row index i (0-based); row i can grow by at most b[i-1]-b[i] (i>=1)
        if i == 0:
            m = left
        else:
            above = b[i - 1]
            here = b[i] if i < rows else 0
            m = min(left, above - here)
        for a in range(m + 1):
            rec(i + 1, left - a, cur + [(b[i] if i < rows else 0) + a])

    rec(0, p, [])
    return tuple(out)


@lru_cache(None)
def h_removals(b, kmax):
    """All horizontal removals from b of size 1..kmax, as tuples of (row, col) cells (0-based)."""
    b = tuple(b)
    rows = len(b)
    res = []

    def rec(i, left, cells):
        if i == rows:
            if cells:
                res.append(tuple(cells))
            return
        below = b[i + 1] if i + 1 < rows else 0
        m = min(left, b[i] - below)
        for a in range(m + 1):
            rec(i + 1, left - a, cells + [(i, b[i] - 1 - t) for t in range(a)])

    rec(0, kmax, [])
    return tuple(res)


def content(cell):
    return cell[1] - cell[0]


def mark_cells(b, mark):
    """Find the horizontal removal of b whose content set is mark; None if illegal."""
    target = tuple(sorted(mark))
    for cells in h_removals(tuple(b), len(mark)):
        if len(cells) == len(mark) and tuple(sorted(content(c) for c in cells)) == target:
            return cells
    return None


def bareiss_det(M):
    n = len(M)
    if n == 0:
        return 1
    M = [row[:] for row in M]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            for r in range(k + 1, n):
                if M[r][k] != 0:
                    M[k], M[r] = M[r], M[k]
                    sign = -sign
                    break
            else:
                return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sign * M[n - 1][n - 1]


def scalar_a(b, nu, mark_cells_, p):
    """a_nu(J) by the marked-swap determinant (equation (16) of the paper)."""
    b = tuple(b)
    added = []
    for i, row in enumerate(nu):
        old = b[i] if i < len(b) else 0
        for j in range(old, row):
            added.append((i, j))
    used_cols = {c[1] for c in added}
    zs = sorted(content(c) for c in mark_cells_)
    col_of = {content(c): c[1] for c in mark_cells_}
    k = len(zs)
    rows = []
    for z in zs:
        if col_of[z] in used_cols:
            N, Dn = 0, 1
        else:
            N, Dn = 1, 1
            for x in added:
                d = content(x) - z
                N *= d + 1
                Dn *= d
            assert Dn != 0
            if Dn < 0:
                N, Dn = -N, -Dn
        rows.append(([Dn * z ** j - N * (z + 1) ** j for j in range(k)], Dn))
    det = bareiss_det([r for r, _ in rows])
    den = 1
    for _, d in rows:
        den *= d
    vand = 1
    for i in range(k):
        for j in range(i + 1, k):
            vand *= zs[j] - zs[i]
    return F((-1) ** k * det, den * comb(p, k) * vand)


def w_factor(J, X):
    v = F(1)
    Jset = set(J)
    for c in J:
        for x in X:
            if x in Jset:
                continue
            v *= F(c - x + 1, c - x)
    return v


class Cut:
    """A Pieri cut: stored base b (horizontal frame), strip size p, vertical flag."""

    def __init__(self, p, b, flip):
        self.p, self.b, self.flip = p, tuple(b), bool(flip)
        self.outs = h_additions(self.b, p)
        self.true_outs = [tr(s) if flip else s for s in self.outs]
        self.marks = {}
        for cells in h_removals(self.b, p):
            key = tuple(sorted(content(c) for c in cells))
            self.marks[key] = cells
        self._col = {}

    def swap_column(self, mark):
        """Ordinary coordinates of the marked swap G_J, keyed by true output shape."""
        if mark not in self._col:
            cells = self.marks[mark]
            sg = (-1) ** (len(mark) * self.flip)
            col = {}
            for s, ts in zip(self.outs, self.true_outs):
                v = scalar_a(self.b, s, cells, self.p)
                if v:
                    col[ts] = sg * v
            self._col[mark] = col
        return self._col[mark]

    # ---- level-one mixed projectors -------------------------------------------------
    def tail(self, S, D):
        t = self.p - len(S)
        return tuple(D - i for i in range(t)) if self.flip else tuple(-D - i for i in range(t))

    def true_shape(self, s):
        return tr(s) if self.flip else s

    def strip(self, cells):
        parts = list(self.b)
        for (i, j) in cells:
            parts[i] -= 1
        return tuple(x for x in parts if x)

    def lam(self, J, S, D):
        if not set(J) <= set(S):
            return F(0)
        A = self.true_shape(self.b)
        M = self.true_shape(self.strip(self.marks[J]))
        X = tuple(S) + self.tail(S, D)
        return gl_dim(A, D) / gl_dim(M, D) * w_factor(J, X) / comb(self.p, len(J))

    def mixed_dim(self, S, D):
        """GL_D dimension of the mixed summand E_S (true frame)."""
        t = self.p - len(S)
        eta = self.true_shape(self.strip(self.marks[S])) if S else self.true_shape(self.b)
        if not self.flip:
            # horizontal: row D gets -t; shift by t
            rows = list(eta) + [0] * (D - len(eta))
            rows[D - 1] -= t
            shift = [x + t for x in rows]
        else:
            # vertical (true frame): the last t rows get -1; shift by 1
            rows = list(eta) + [0] * (D - len(eta))
            if len(eta) > D - t:
                return 0
            for i in range(D - t, D):
                rows[i] -= 1
            shift = [x + 1 for x in rows]
        return gl_dim(tuple(x for x in shift if x), D)

    def mixed_column(self, S, D, memo):
        """Ordinary coordinates of Q_S by triangular inversion from the largest S down."""
        if S in memo:
            return memo[S]
        acc = defaultdict(F, self.swap_column(S))
        for T in self.marks:
            if T != S and set(S) < set(T):
                l = self.lam(S, T, D)
                if l:
                    for sh, v in self.mixed_column(T, D, memo).items():
                        acc[sh] -= l * v
        d = self.lam(S, S, D)
        assert d > 0
        col = {sh: v / d for sh, v in acc.items() if v}
        memo[S] = col
        return col


_cuts = {}


def get_cut(p, b, flip):
    key = (p, tuple(b), bool(flip))
    if key not in _cuts:
        _cuts[key] = Cut(*key)
    return _cuts[key]


def verify_exit(cert, name):
    src = tuple(cert["source"])
    n = sum(src)
    D = n
    mixed_ok = bool(cert.get("mixed", False))
    total = defaultdict(F)
    memos = defaultdict(dict)
    bases = set()
    for (kind, p, b, flip, mark), wt in cert["terms"]:
        w = F(wt)
        b, mark = tuple(b), tuple(mark)
        assert w > 0
        assert is_partition(b) and p >= 1 and sum(b) + p == n
        cut = get_cut(p, b, flip)
        assert mark in cut.marks, f"illegal mark {mark} on {(p, b, flip)}"
        assert mark == tuple(sorted(mark))
        bases.add((p, b, bool(flip)))
        if kind == "swap":
            col = cut.swap_column(mark)
        else:
            assert kind == "mixed" and mixed_ok
            col = cut.mixed_column(mark, D, memos[(p, b, bool(flip))])
        for sh, v in col.items():
            total[sh] += w * v
    assert total[src] < 0, total[src]
    neg = [s for s, v in total.items() if s != src and v < 0]
    assert not neg, f"negative off-source coordinates: {neg[:3]}"
    denom = -total[src] * flam(src)
    weights = {s: v * flam(s) / denom for s, v in total.items() if s != src and v > 0}
    assert sum(weights.values()) == 1
    hmax = max(len(s) for s in weights)
    assert hmax <= len(src) - 1
    if "targets" in cert:
        assert set(weights) <= {tuple(t) for t in cert["targets"]}
    summary = ", ".join(f"{s}:{float(w):.6f}" for s, w in sorted(weights.items(), key=lambda kv: -kv[1]))
    print(f"{name}: EXIT OK ({'mixed' if mixed_ok else 'swap only'}); {len(cert['terms'])} terms on "
          f"{len(bases)} cuts; outputs (max height {hmax}): {summary}", flush=True)
    return weights


# ---- families for the separators, built from the note's text ---------------------------
def fam_F1_without_H1(q, include_V0_j0):
    T0 = (q,) * (q - 1)
    T1 = (q + 1,) + (q,) * (q - 2)
    cuts = []
    for j in range(q):  # H0: horizontal on (T0, 1^j), p = q - j
        cuts.append((q - j, T0 + (1,) * j, False))
    for j in range(q):  # V0: vertical on (T0, j), p = q - j
        if j == 0 and not include_V0_j0:
            continue
        cuts.append((q - j, tr(T0 + ((j,) if j else ())), True))
    for j in range(q - 1):  # V1: vertical on (T1, j), p = q - 1 - j
        cuts.append((q - 1 - j, tr(T1 + ((j,) if j else ())), True))
    return cuts


def fam_rect_tr1_k2_both(a, r):
    core = (a,) * (r - 1)
    cuts = set()
    for p in range(1, a + 1):
        m = a - p
        for k in range(min(m, 2) + 1):
            top = (a + k,) + core[1:]
            rem = m - k
            sigs = [()] if rem == 0 else [(rem,), (1,) * rem]
            for sig in sigs:
                base = top + sig
                assert is_partition(base)
                cuts.add((p, base, False))
                cuts.add((p, tr(base), True))
    return sorted(cuts)


def verify_separator(cert, name, cuts, label):
    src = tuple(cert["source"])
    z = {tuple(s): F(v) for s, v in cert["z"]}
    assert src not in z and all(v > 0 for v in z.values())
    touched = set()
    ncols = 0
    worst = None
    missing = set()
    for p, b, flip in cuts:
        cut = get_cut(p, b, flip)
        touched.update(cut.true_outs)
        for mark in cut.marks:
            col = cut.swap_column(mark)
            val = F(0)
            for sh, v in col.items():
                if sh == src:
                    continue
                if sh not in z:
                    missing.add(sh)
                    continue
                val += z[sh] * v
            ncols += 1
            if worst is None or val > worst:
                worst = val
    touched.discard(src)
    ok = worst <= 0 and not missing and touched == set(z)
    print(f"{name} [{label}]: {len(cuts)} cuts, {len(touched)} off-source shapes, {ncols} swap columns; "
          f"max pairing {float(worst):.3e} ({'<= 0' if worst <= 0 else 'POSITIVE'}); "
          f"shapes outside z: {len(missing)}; support equal: {touched == set(z)} -> {'OK' if ok else 'FAILS'}",
          flush=True)
    return ok, missing


def main(paths):
    for path in paths:
        t0 = time.time()
        cert = json.loads(Path(path).read_text())
        name = Path(path).name
        if "terms" in cert:
            verify_exit(cert, name)
        else:
            src = tuple(cert["source"])
            if cert["family"] == "H0+V0+V1":
                q = src[0]
                verify_separator(cert, name, fam_F1_without_H1(q, False), "H0+V0+V1 without V0 j=0")
                verify_separator(cert, name, fam_F1_without_H1(q, True), "H0+V0+V1 with V0 j=0")
            elif cert["family"] == "rect_tr1_k2_both":
                verify_separator(cert, name, fam_rect_tr1_k2_both(src[0], len(src)), "rect tr=1 k<=2 both")
            else:
                raise ValueError(cert["family"])
        print(f"  ({time.time() - t0:.1f} s)", flush=True)


if __name__ == "__main__":
    main(sys.argv[1:])
