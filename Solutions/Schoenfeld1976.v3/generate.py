# Copyright (c) 2026 IEANTN contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Teddy Tennant
"""Rebuild Certificates.lean and Certificates/*.lean with Python 3.9+.

Generate inputs for Joshua Pinckard's Pocklington checker adapted here to
21 bits. Nothing in this script has to be trusted. Lean checks each block,
including both endpoints of its state transition, by kernel reduction.
"""

from pathlib import Path
from functools import cache
from math import prod


@cache
def cert(p):
    """Pack fields as decimal digits from right to left; see Checker.unpack."""
    if p < 4225:
        return f"{p:07}", 1
    m = p - 1
    f = []
    d = 2
    while d * d <= m:
        if m % d == 0:
            e = 0
            while m % d == 0:
                m //= d
                e += 1
            f.append((d, e))
        d += 1
    if m > 1:
        f.append((m, 1))
    f.sort(key=lambda z: z[0] ** z[1], reverse=True)
    while prod(q**e for q, e in f[:-1]) ** 2 > p:
        f.pop()
    a = 2
    while any(pow(a, (p - 1) // q, p) == 1 for q, e in f):
        a += 1
    w = []
    depth = 1
    for q, e in f:
        b, h = cert(q)
        depth = max(depth, h + 1)
        u = pow(pow(a, (p - 1) // q, p) - 1, -1, p)
        assert e < 100 and u < 10000000
        w.insert(0, f"{b}{u:07}{e:02}")
    assert a < 100 and len(w) < 10
    return "".join(w) + f"{len(w)}{a:02}{p:07}", depth


N = 1300000
sieve = bytearray(N + 1)
for i in range(2, 1141):
    if not sieve[i]:
        sieve[i * i :: i] = bytes([1]) * ((N - i * i) // i + 1)
primes = [i for i in range(2, N + 1) if not sieve[i]]
print(len(primes), max(cert(p)[1] for p in primes))

out = Path(__file__).resolve().parent / "Certificates"
out.mkdir(exist_ok=True)
header = """/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Checker

/-! # Prime certificates for Schoenfeld (5.6*) -/

namespace Schoenfeld1976.v3.Certificates


"""


def combine(a):
    if len(a) == 1:
        return a[0]
    h = len(a) // 2
    return "(Run.join\n    " + combine(a[:h]) + "\n    " + combine(a[h:]) + ")"


# Group 20 primes per proof, 60 proofs per module for bounded reduction costs.
s = prev = 0
for i in range(0, len(primes), 1200):
    blocks = []
    start = (prev, s)
    for j in range(i, min(i + 1200, len(primes)), 20):
        old = (prev, s)
        entries = []
        for p in primes[j : j + 20]:
            if p > 758711:
                assert (
                    p * 10**6 * (9531920 + p) < s * (9531920 + p) + 239922 * 76000 * p
                )
            k = p.bit_length() - 1
            u, v = p - 2**k, p + 2**k
            s += (k * 6931471803) // 10000 + sum(
                (2 * 10**6 * u**d) // (d * v**d) for d in (1, 3, 5)
            )
            prev = p
            entries.append(f"  unpack {int(cert(p)[0])}{k:02}")
        m = len(blocks)
        blocks.append(
            f"private noncomputable def c{m} : List (Pocklington.PrimeCert × ℕ) := [\n"
            + ",\n".join(entries)
            + f"\n]\nprivate theorem ok{m} : check {old} c{m} = some {(prev, s)} := by decide +kernel\n\n"
        )
    name = f"B{i // 1200:02}"
    text = (
        header
        + "".join(blocks)
        + f"theorem {name} : Run {start} {(prev, s)} :=\n  "
        + combine([f"(Run.block ok{m})" for m in range(len(blocks))])
        + "\n\n"
    )
    (out / (name + ".lean")).write_text(text + "end Schoenfeld1976.v3.Certificates\n")
print(prev, s)
names = [f"B{i:02}" for i in range(len(range(0, len(primes), 1200)))]
f = out.parent / "Certificates.lean"
f.write_text(
    header.split("import Checker")[0]
    + "".join("import Certificates." + a + "\n" for a in names)
    + f"""
/-! # Combine the certificate segments for (5.6*) -/

namespace Schoenfeld1976.v3.Certificates

theorem allPrimes : Run (0, 0) {(prev, s)} :=
  {combine(names)}

end Schoenfeld1976.v3.Certificates
"""
)
