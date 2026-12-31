"""Regenerate GapData.lean from Table 8 with GNU factor. Lean checks the output."""

from collections import Counter
from functools import cache
from pathlib import Path
import re
import subprocess


@cache
def factors(n):
    return list(map(int, subprocess.check_output(['factor', str(n)]).split()[1:]))


def certificate(p):
    if p <= 4000:
        return f'.small {p}'
    # Keep only enough prime powers to exceed the square root.
    powers = Counter(factors(p - 1))
    chosen = []
    product = 1
    for q, e in sorted(powers.items(), key=lambda t: t[0] ** t[1], reverse=True):
        chosen.append((q, e))
        product *= q**e
        if product**2 > p:
            break
    a = 2
    while any(pow(a, (p - 1) // q, p) == 1 for q, _ in chosen):
        a += 1
    parts = []
    for q, e in chosen:
        u = pow(pow(a, (p - 1) // q, p) - 1, -1, p)
        parts.append(f'({certificate(q)}, {e}, {u})')
    return f'.pock {p} {a} [' + ', '.join(parts) + ']'


def main():
    here = Path(__file__).resolve().parent
    source = here.parents[1] / 'IEANTN/Nodes/OliveiraESilva2014/v1/Tables.lean'
    rows = [(int(p), int(g)) for p, g in re.findall(r'\((\d+), (\d+)\)', source.read_text().split('def table8')[1])]
    interiors = [n for p, g in rows for n in range(p + 2, p + g, 2)]
    result = subprocess.run(['factor'], input=''.join(f'{n}\n' for n in interiors),
                            capture_output=True, text=True, check=True)
    divisors = {int(line.split(':')[0]): int(line.split()[1]) for line in result.stdout.splitlines()}
    with (here / 'GapData.lean').open('w') as f:
        print('''/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import GapCheck

/-! # Table 8 witnesses from `generate.py` -/

namespace PrimeGapRecords

set_option maxRecDepth 4096
''', file=f)
        for i, (p, g) in enumerate(rows):
            print(f'def row{i} : Row :=\n  ⟨{certificate(p)},\n   {certificate(p + g)},', file=f)
            ds = [str(divisors[n]) for n in range(p + 2, p + g, 2)]
            print('   [' + ',\n    '.join(', '.join(ds[j:j+16]) for j in range(0, len(ds), 16)) + ']⟩\n', file=f)
            print(f'theorem check{i} : row{i}.valid = true := by decide +kernel\n', file=f)
        print('def rows : List Row :=\n  [' + ',\n   '.join(', '.join(f'row{i}' for i in range(j, min(j + 10, len(rows)))) for j in range(0, len(rows), 10)) + ']\n', file=f)
        print('theorem all_valid : ∀ r ∈ rows, r.valid = true := by\n  intro r hr\n  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr', file=f)
        print('  rcases hr with ' + ' | '.join(['rfl'] * len(rows)), file=f)
        for i in range(len(rows)):
            print(f'  · exact check{i}', file=f)
        print('\nend PrimeGapRecords', file=f)


if __name__ == '__main__':
    main()
