"""Run with python-flint 0.9.0. Reuse the v1 checker and its fixed parameters."""
import sys
from multiprocessing import Pool
from pathlib import Path

CERTIFICATE = Path(__file__).resolve().parents[1] / 'v1' / 'certificate'
sys.path.insert(0, str(CERTIFICATE))
import verify


def main():
    if not __debug__:
        raise SystemExit('cert.py requires assertions enabled')
    cells = verify.check_tiling(verify.read(CERTIFICATE / 'cells-121.096.txt'))
    if not cells[0][0] <= 1000 or not cells[-1][1] >= 20000:
        raise SystemExit('record does not cover [1000, 20000]')
    # The cell straddling 4000 must satisfy the smaller budget throughout.
    work = [('113.91' if c[0] <= 4000 else '121.0565', c)
            for c in cells if c[1] >= 1000 and c[0] <= 20000]
    with Pool(6) as pool:
        results = pool.map(verify.check_cell, work, chunksize=16)
    for ok, _, lo, hi in results:
        if not ok:
            raise SystemExit(f'budget failed on [{lo}, {hi}]')
    for budget in ('113.91', '121.0565'):
        rows = [r for (a, _), r in zip(work, results) if a == budget]
        _, ratio, lo, hi = max(rows, key=lambda r: r[1])
        print(f'{budget}: {len(rows)} cells, peak {ratio:.9f} on [{lo}, {hi}]')


if __name__ == '__main__':
    main()
