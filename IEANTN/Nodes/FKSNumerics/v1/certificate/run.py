# Search for a cell chain over [Lstart, Lend] and certify each cell (cert.cell), in the format verify.py
# reads: one line per cell, "Lhi sigma2 logT ratio_up", where Llo is the previous line's Lhi, so the cells
# tile exactly. sigma2 and log T are rounded to the printed digits before the cell is certified, so the
# record is exactly what was checked. ratio_up is the upper end of eps/F(Lhi).
#
#   FKS_A=121.096 python run.py 1000 4500 out.txt
#
# Optional: verify.py checks the committed record without this. The search (cell widths, sigma2, T)
# is floating point and affects only how many cells are needed. cells-121.096.txt came from chains like
# this run in parallel and concatenated, about 2 CPU hours.
import sys, math, time
from cert import *

def slope(L): return 1/math.sqrt(Rf*L) - 1.5/L     # -(d/dL) log F

def scan_sigma2(Llo, Lhi):
    best = None
    for i in range(248):
        s = 0.95 + i*0.0002
        P0 = block_params(s); LT = choose_LT(Llo, Lhi, Ff(Llo)*121)
        v = eps_float(Llo, Lhi, s, LT, float(P0.c1(arb(s)).mid()), float(P0.c2(arb(s)).mid()))[0]
        if best is None or v < best[0]: best = (v, s)
    return best[1]

def main():
    L0, L1, out = float(sys.argv[1]), float(sys.argv[2]), sys.argv[3]
    fh = open(out, 'w')
    fh.write('# A %s; start %r; one cell per line: Lhi sigma2 logT ratio_up, Llo is the previous Lhi.\n' % (AF, L0))
    b = L0; s2 = 0.99; width = 4e-4; r = None
    t0 = time.time(); n = 0
    while b < L1:
        if r is None: h = 0.05
        else: h = 0.6*math.log(AF/r)/slope(b)
        h = max(min(h, 0.1*b, L1 - b), 1e-4)
        for attempt in range(25):
            hi = min(b + h, L1)
            def track(sg, w):
                while True:
                    s = opt_sigma2(b, hi, s_guess=sg, width=w)
                    if abs(s - (sg - w)) < 0.02*w or abs(s - (sg + w)) < 0.02*w:
                        sg = s; w = min(w*4, 0.01); continue
                    return s
            cands = [track(s2, width)]
            if n % 25 == 0:
                cands.append(track(scan_sigma2(b, hi), 4e-4))
            LT = choose_LT(b, hi, Ff(b)*121)
            def fobj(sv):
                P0 = block_params(sv)
                return eps_float(b, hi, sv, LT, float(P0.c1(arb(sv)).mid()), float(P0.c2(arb(sv)).mid()))[0]
            s = float('%.10f' % min(cands, key=fobj)); LT = float('%.6f' % LT)
            ok, ratio, tot, parts = cell(b, hi, s, LT)
            if ok: break
            h /= 2
        else:
            raise SystemExit('cell failed at %r: %r' % (b, float(ratio.upper())))
        fh.write('%r %.10f %.6f %.9f\n' % (hi, s, LT, math.ceil(float(ratio.upper())*1e9)/1e9))
        n += 1
        if n % 50 == 0: fh.flush()
        r = float((tot/F(arb(b))).upper()); s2 = s; width = max(width/2, 1e-4)
        b = hi
    fh.close()
    print('cells %d  cpu %.1f s' % (n, time.time() - t0))

if __name__ == '__main__':
    main()
