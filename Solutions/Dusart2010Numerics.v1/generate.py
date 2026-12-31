# Copyright (c) 2026 IEANTN contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Steve Hubbard
"""Rebuild Certificates.lean and Certificates/*.lean with Python 3.10+.

It chooses the sieve segments and the window sizes, and writes a lower bound for
2^64 theta at each segment end. Nothing here has to be trusted: Lean checks every
segment by kernel reduction. A run takes a few seconds and under 200 MB.
"""

from math import isqrt, log
from pathlib import Path

Q = 1 << 64
START = 122568685  # the first odd number above Dusart's threshold 122568683
END = 201182293  # past the last prime in question, 201182287
BASE = 4097  # odd numbers in the first segment, [3, 8197)
SEG = 1 << 19  # odd numbers in a full sieve segment
PER_FILE = 16
SIZES = {2: (4, 1), 3: (8, 1), 4: (8, 2), 5: (8, 4), 6: (8, 8), 7: (16, 8), 8: (16, 16),
         9: (16, 32), 10: (16, 64), 11: (16, 128), 12: (32, 128), 13: (32, 256)}


def red_lo(num, den):
    a, b = num - den, num + den
    return sum(2 * Q * a ** (2 * j + 1) // ((2 * j + 1) * b ** (2 * j + 1)) for j in range(16))


def cdiv(a, b):
    return (a + b - 1) // b


def red_hi(num, den):
    a, b = num - den, num + den
    s = sum(cdiv(2 * Q * a ** (2 * j + 1), (2 * j + 1) * b ** (2 * j + 1)) for j in range(16))
    return s + cdiv(2 * Q * a**33 * b**2, 33 * b**33 * (b**2 - a**2))


LOG2 = red_lo(2, 1), red_hi(2, 1)


def llo(n):
    k = n.bit_length() - 1
    return k * LOG2[0] + red_lo(n, 1 << k)


def lhi(n):
    k = n.bit_length() - 1
    return k * LOG2[1] + red_hi(n, 1 << k)


def sieve(n):
    """Byte i says whether 2i + 1 is prime."""
    s = bytearray([1]) * (n // 2 + 1)
    s[0] = 0
    for i in range(3, isqrt(n) + 1, 2):
        if s[i // 2]:
            s[i * i // 2 :: i] = bytes(len(range(i * i // 2, len(s), i)))
    return s


def base(s):
    """The bound `accSeg` computes on [3, 3 + 2 BASE)."""
    lo = llo(2)
    for off in range(0, BASE, 64):
        p = 1
        for i in range(off, min(off + 64, BASE)):
            if s[(3 + 2 * i) // 2]:
                p *= 3 + 2 * i
        lo += llo(p)
    return lo


def window(s, a, w, lo, A):
    """One step of `blk`."""
    b = a + 2 * w
    bits = s[a // 2 : a // 2 + w]
    count, moment, i = 0, 0, bits.find(1)
    while i >= 0:
        count += 1
        moment += i
        i = bits.find(1, i + 1)
    d = max(llo(b) - A, 0)
    return b, lo + (count * w * A + moment * d) // w, A + d


def run(s, a, w, lo, check):
    """Cover w odd numbers from a; None if some endpoint check fails."""
    end, A, H, sizes = a + 2 * w, llo(a), lhi(a + 2 * w), []
    while a < end:
        if check:
            t = 12
        else:
            t = max(5, min(13, int(log(0.16 * a * log(a)) / log(2) / 2) - 1))
        while (2 << t) > end - a:
            t -= 1
        if check:
            while 20 * max((a + (2 << t) - 2) * Q - lo, 0) * H * H > a * Q**3:
                t -= 1
                if t < 2:
                    return None
        a, lo, A = window(s, a, 1 << t, lo, A)
        if sizes and sizes[-1][0] == t:
            sizes[-1][1] += 1
        else:
            sizes.append([t, 1])
    return lo, [(*SIZES[t], k) for t, k in sizes]


HEAD = """/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
"""


def main():
    s = sieve(END + 2 * SEG)
    here = Path(__file__).parent
    (here / "Certificates").mkdir(exist_ok=True)
    a, lo = 3 + 2 * BASE, base(s)
    steps = []
    first = lo
    while a < END:
        check = a >= START
        left = ((END if check else START) - a) // 2
        w = min(SEG, left)
        while (r := run(s, a, w, lo, check)) is None:
            w = w // 8 * 4
        steps.append((check, a, w, lo, r[1], a + 2 * w, r[0]))
        a, lo = a + 2 * w, r[0]
    files = [steps[i : i + PER_FILE] for i in range(0, len(steps), PER_FILE)]
    for n, block in enumerate(files):
        out = [HEAD + "import Window\n\n/-! # Sieve segments, written by generate.py -/\n\n"
               "set_option Elab.async false\nset_option maxRecDepth 100000\n\nnamespace ThetaEndpoints.Certificates\n\n"
               "open ThetaSieve\n"]
        for i, (check, a, w, lo, sizes, b, lo2) in enumerate(block, n * PER_FILE):
            c = "true" if check else "false"
            z = ", ".join(map(str, sizes))
            concl = f"At {b} {lo2}" + (f" ∧ Ends {a} {b}" if check else "")
            proof = "⟨h.1, h.2 rfl⟩" if check else "h.1"
            out.append(f"\nprivate theorem c{i} : segB {c} {a} {w} {lo}\n    [{z}]\n    {b} {lo2} = true := by\n"
                       f"  decide +kernel\n\ntheorem s{i} (h0 : At {a} {lo}) :\n    {concl} :=\n"
                       f"  have h := segB_sound c{i} h0\n  {proof}\n")
        out.append("\nend ThetaEndpoints.Certificates\n")
        (here / "Certificates" / f"B{n:02}.lean").write_text("".join(out))
    out = [HEAD] + [f"import Certificates.B{n:02}\n" for n in range(len(files))]
    out.append(f"\n/-! # All segments, written by generate.py -/\n\nnamespace ThetaEndpoints\n\n"
               f"open ThetaSieve Certificates\n\ntheorem at_start : At {3 + 2 * BASE} {first} :=\n"
               f"  startB_sound (W := {BASE}) (by decide +kernel)\n\ntheorem ends : Ends {START} {END} := by\n")
    prev, terms = "at_start", []
    for i, st in enumerate(steps):
        out.append(f"  have h{i} := s{i} {prev}\n")
        prev = f"h{i}.1" if st[0] else f"h{i}"
        if st[0]:
            terms.append(f"h{i}.2")
    acc = terms[0]
    for i, t in enumerate(terms[1:]):
        out.append(f"  have e{i} := Ends.trans {acc if i == 0 else f'e{i - 1}'} {t}\n")
    out.append(f"  exact {f'e{len(terms) - 2}' if len(terms) > 1 else acc}\n\nend ThetaEndpoints\n")
    (here / "Certificates.lean").write_text("".join(out))
    print(len(steps), "segments,", sum(st[0] for st in steps), "with endpoint checks,",
          sum(k for st in steps for _, _, k in st[4]), "windows")


if __name__ == "__main__":
    main()
