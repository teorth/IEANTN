#!/usr/bin/env python3
"""Numerals for Partial2.lean: certified bounds on sum_{n <= 2000} log^2 n / n^2.

    python3 gen_partial2.py

Reuses the factorisations of Partial.lean and the prime-log brackets of LogTableDefs.lean:
log n is bracketed by sum k * logLo p and sum k * logHi p (over 10^10), both non-negative,
so log^2 n is bracketed by their squares. Prints the floor / ceiling (over 10^12) of the two
rational sums, which Partial2.lean checks with `decide +kernel`.
"""
import os
import re
from fractions import Fraction as Q
from math import floor, ceil
from sympy import factorint

here = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(here, '..', 'LogTableDefs.lean')).read()


def table(name):
    blk = src[src.index('def ' + name):]
    blk = blk[blk.index('[') + 1:blk.index(']')]
    return {int(a): int(b) for a, b in re.findall(r'\((\d+),\s*(-?\d+)\)', blk)}


lo, hi = table('tableLo'), table('tableHi')
D, E, N = 10**10, 10**12, 2000
lo_sum = hi_sum = Q(0)
for n in range(2, N + 1):
    fs = factorint(n)
    a = sum(k * lo[p] for p, k in fs.items())
    b = sum(k * hi[p] for p, k in fs.items())
    assert 0 <= a <= b
    lo_sum += Q(a * a, D * D * n * n)
    hi_sum += Q(b * b, D * D * n * n)
LO, HI = floor(lo_sum * E), ceil(hi_sum * E)
print(f"LO = {LO}  ({LO / E:.15f})\nHI = {HI}  ({HI / E:.15f})")
