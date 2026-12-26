# Upper bounds for B0inf(s) = c1/(1-p)^{q+1} Gamma(q+1, (1-p) log H_s) + c2 Gamma(3, log H_s), the
# bound of FKS Lemma 2.5 with V -> infinity in the Gamma terms (the Ntilde(V)/V terms are added per cell
# in cert.py), at s = j/10^7 on a fixed grid. c1(s), c2(s) come from kln_arb.Params at the KLN parameters
# of s's block in b0blocks.txt; any admissible parameters give a valid bound, and every block is checked.
#
# table() rebuilds the table in memory from b0blocks.txt in a few seconds.
# Optional: `python gen_b0.py --blocks` re-optimises the 40 parameter blocks and rewrites b0blocks.txt;
# verifying the record does not need it.
import os, sys, math
from flint import arb, ctx
from kln_arb import Params, opt_c1, H0, LH0, PI
ctx.prec = 128
R = arb('5.5666305')
HERE = os.path.dirname(os.path.abspath(__file__))
BLOCKS = os.path.join(HERE, 'b0blocks.txt')

def up(x):
    f = float(x.upper()); return math.nextafter(math.nextafter(f, math.inf), math.inf)

def LHs_lo(s):
    """exact arb <= log H_s = max(log H0, 1/(R(1-s)))"""
    a = LH0.lower(); b = (1/(R*(1-s))).lower()
    return arb(max(a, b))

def grid():
    return list(range(9000000, 9800000, 100)) + list(range(9800000, 9935000, 10)) \
        + list(range(9935000, 9941000, 1)) + list(range(9941000, 9999001, 10))

def block_of(j):
    return min(int((j - 9000000)//25000), 39)

def read_blocks():
    return [tuple(float(v) for v in l.split()[1:]) for l in open(BLOCKS) if l.strip()]

def table():
    """Rows (j, B0up, c1up, c2up, block), floats rounded up past the Arb upper bound."""
    blocks = []
    for b, x in enumerate(read_blocks()):
        P = Params(*x)
        ok, why = P.check(0.9 + 0.0025*b)
        if not ok: raise SystemExit('KLN hypotheses fail for block %d: %s' % (b, why))
        blocks.append(P)
    out = []
    for j in grid():
        s = arb(j)/10**7
        b = block_of(j)
        P = blocks[b]
        c1, c2 = P.c1(s), P.c2(s)
        p = 8*(1-s)/3; q = 5 - 2*s
        LH = LHs_lo(s)
        B0 = c1/(1-p)**(q+1)*((1-p)*LH).gamma_upper(q+1) + c2*LH.gamma_upper(arb(3))
        out.append((j, up(B0), up(c1), up(c2), b))
    return out

def regen_blocks():
    """Parameter blocks of width 0.0025, optimised at the block's top (floating point search)."""
    x0 = (0.104, 0.336, 0.309, 1.0)
    rows = []
    for b in range(40):
        lo = 0.9 + 0.0025*b; hi = lo + 0.0025
        x, fx = opt_c1(arb(hi - 1e-9), x0=x0); x0 = x
        ok, why = Params(*x).check(lo)
        if not ok: raise SystemExit('KLN hypotheses fail for block %d: %s' % (b, why))
        print('block', b, lo, hi, 'alpha d delta k', ' '.join('%.10g' % v for v in x), 'c1(hi)', fx, flush=True)
        rows.append('%d %s\n' % (b, ' '.join(repr(v) for v in x)))
    with open(BLOCKS, 'w') as fh:
        fh.writelines(rows)

if __name__ == '__main__':
    if '--blocks' in sys.argv:
        regen_blocks()
    t = table()
    print('rows %d  max B0 %r  max c1 %r  max c2 %r' % (len(t), max(r[1] for r in t), max(r[2] for r in t), max(r[3] for r in t)))
