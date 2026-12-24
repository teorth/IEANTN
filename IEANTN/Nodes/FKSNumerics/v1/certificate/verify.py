"""Check the cell record for FKSNumerics.v1.psi_classical_mid_range and recompute its bounds in Arb.

Needs Python 3 and python-flint 0.9.0 (pip install python-flint==0.9.0); nothing else.

    python verify.py --A 121.096 cells-121.096.txt
    python verify.py --A 121.096 cells-121.096.txt --recompute all --jobs 16
    python verify.py --A 121.096 cells-121.096.txt --recompute 7870 7890

The record is a chain (see run.py), so the cells tile its span exactly. Without --recompute this checks
the tiling, that [2100, 200000] is covered, and that every recorded ratio is below A. --recompute reruns
cert.cell on every cell, or on the cells meeting [lo, hi], from the recorded sigma2 and log T, and
checks eps < A F(Lhi) in Arb. All 19,611 cells take about 30 CPU minutes.
"""
import argparse, os, re, sys
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
TARGET = (2100.0, 200000.0)


def read(path):
    start, cells = None, []
    for line in open(path):
        if line.startswith('#'):
            m = re.search(r'start ([^;\s]+);', line)
            if m: start = float(m.group(1))
            continue
        t = line.split()
        lo = start if not cells else cells[-1][1]
        cells.append((lo, float(t[0]), float(t[1]), float(t[2]), float(t[3])))
    if start is None or not cells:
        raise SystemExit('%s: no start line or no cells' % path)
    return cells


def check_tiling(cells):
    # Each cell starts where the previous one ends, so the chain tiles exactly if every cell is nonempty.
    for c in cells:
        if not c[0] < c[1]:
            raise SystemExit('empty or reversed cell at %r' % c[0])
    return cells


def check_cell(args):
    A, (lo, hi, s2, lt, _) = args
    from flint import arb
    import cert
    ok, ratio, tot, parts = cert.cell(lo, hi, s2, lt)
    return bool(tot < arb(A)*cert.F(arb(hi))), float(ratio.upper()), lo, hi


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('record')
    ap.add_argument('--A', required=True)
    ap.add_argument('--recompute', nargs='+', metavar='all | lo hi')
    ap.add_argument('--jobs', type=int, default=1)
    a = ap.parse_args()
    A = float(a.A)
    r = a.record
    cells = check_tiling(read(r if os.path.exists(r) else os.path.join(HERE, r)))
    covers = cells[0][0] <= TARGET[0] and cells[-1][1] >= TARGET[1]
    bad = [c for c in cells if not c[4] < A]
    m = max(cells, key=lambda c: c[4])
    print('cells %d tiling [%r, %r], covers [2100, 200000]: %s' % (len(cells), cells[0][0], cells[-1][1], covers))
    print('recorded: %d at or above A = %s; max ratio %.9f on [%r, %r], margin %.6f'
          % (len(bad), a.A, m[4], m[0], m[1], A - m[4]))
    fail = bad or not covers
    if a.recompute:
        if a.recompute == ['all']:
            todo = cells
        else:
            lo, hi = map(float, a.recompute)
            todo = [c for c in cells if c[1] >= lo and c[0] <= hi]
        with Pool(a.jobs) as pool:
            res = pool.map(check_cell, [(a.A, c) for c in todo], chunksize=16)
        nok = [r for r in res if not r[0]]
        worst = max(res, key=lambda r: r[1])
        print('recomputed %d cells in Arb: %d fail eps < A F(Lhi); max ratio %.9f on [%r, %r]'
              % (len(res), len(nok), worst[1], worst[2], worst[3]))
        if len(todo) <= 20:
            for r in res:
                print('  [%r, %r] ratio <= %.9f %s' % (r[2], r[3], r[1], 'ok' if r[0] else 'FAIL'))
        fail = fail or nok
    sys.exit(1 if fail else 0)


if __name__ == '__main__':
    main()
