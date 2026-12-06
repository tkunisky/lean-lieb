"""Enumerate the only restricted types whose uncorrected spectrum can be negative."""
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'd12_odd'))
from odd import candidates

q, r = 13, 12
for width in range(1, q + 1):
    for size in range(2, width + 1, 2):
        numerator = comb(r + size - 1, size) * comb(q + width - 2, size)
        denominator = comb(q, size) * comb(r + 2*q + width - 2, size)
        if numerator <= denominator:
            continue
        assert (width, size) in [(12, 12), (13, 12)]
        for heights in candidates(q, r, width, size):
            print(*heights)
