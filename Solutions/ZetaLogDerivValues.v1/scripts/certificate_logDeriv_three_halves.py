#!/usr/bin/env python3
"""
Rigorous bracket for zeta'/zeta(3/2), the IEANTN conclusion ZetaLogDerivValues.v1.logDeriv_three_halves:

    exists c : R, |c - (-1.505235)| <= 1e-6  and  zeta'(3/2)/zeta(3/2) = c.

Route:
  Z = zeta(3/2)   = sum_{n>=1} g(n),  g(x) = x^(-3/2)
  D = -zeta'(3/2) = sum_{n>=2} h(n),  h(x) = log x * x^(-3/2)
  zeta'/zeta(3/2) = -D/Z.

  Partial sums up to N use rational brackets of sqrt n (a^2 <= n <= b^2, kernel-checkable) and the
  LogTable brackets of log p (log n through the factorisation of n).

  Tails, both functions convex and decreasing on [3, oo):
    midpoint   f(n) <= int_{n-1/2}^{n+1/2} f   =>  T_N <= F(N + 1/2)
    trapezoid  int_n^{n+1} f <= (f(n)+f(n+1))/2 =>  T_N >= F(N) - f(N)/2
  with F the tail integral:  F_g(a) = 2/sqrt a,  F_h(a) = 2 (log a + 2)/sqrt a.

Exact rationals throughout; mpmath only proposes brackets, each checked with Arb (python-flint).
"""
from fractions import Fraction as Q
import sys
import mpmath
import flint
from sympy import factorint
import certificate_logDeriv_two as c2

mpmath.mp.dps = 50
flint.ctx.prec = 200
c2.D = 10**10
SQ = 10**12                       # sqrt brackets have denominator 10^12
CENTRE, TOL = Q(-1505235, 10**6), Q(1, 10**6)


def sqrt_bounds(x: Q):
    """a <= sqrt x <= b with a, b rational (denominator SQ); checked exactly via squares."""
    v = mpmath.sqrt(mpmath.mpf(x.numerator) / x.denominator)
    a = Q(int(mpmath.floor(v * SQ)), SQ)
    b = Q(int(mpmath.ceil(v * SQ)), SQ)
    assert a * a <= x <= b * b
    return a, b


def logb(x: Q):
    return c2.log_bounds(x)


def logn(n: int):
    lo = hi = Q(0)
    for p, e in factorint(n).items():
        l, h = logb(Q(p))
        lo += e * l
        hi += e * h
    return lo, hi


def run(N: int, verbose=True):
    # partial sums: g(n) = 1/(n sqrt n) in [1/(n b), 1/(n a)]
    Zlo = Zhi = Dlo = Dhi = Q(0)
    for n in range(1, N + 1):
        a, b = sqrt_bounds(Q(n))
        glo, ghi = 1 / (n * b), 1 / (n * a)
        Zlo += glo
        Zhi += ghi
        if n >= 2:
            l, h = logn(n)
            Dlo += l * glo
            Dhi += h * ghi
    # tails
    aN, bN = sqrt_bounds(Q(N))
    aM, bM = sqrt_bounds(Q(2 * N + 1, 2))
    lN = logn(N)
    lM = logb(Q(2 * N + 1, 2))
    gN_hi = 1 / (N * aN)
    hN_hi = lN[1] / (N * aN)
    TZlo = 2 / bN - gN_hi / 2
    TZhi = 2 / aM
    TDlo = 2 * (lN[0] + 2) / bN - hN_hi / 2
    TDhi = 2 * (lM[1] + 2) / aM
    Zl, Zh = Zlo + TZlo, Zhi + TZhi
    Dl, Dh = Dlo + TDlo, Dhi + TDhi
    Rlo, Rhi = -Dh / Zl, -Dl / Zh
    ok = CENTRE - TOL <= Rlo and Rhi <= CENTRE + TOL
    if verbose:
        print(f"N = {N}")
        print(f"  Z in [{float(Zl):.12f}, {float(Zh):.12f}]  width {float(Zh - Zl):.2e}")
        print(f"  D in [{float(Dl):.12f}, {float(Dh):.12f}]  width {float(Dh - Dl):.2e}")
        print(f"  zeta'/zeta(3/2) in [{float(Rlo):.12f}, {float(Rhi):.12f}]")
        print(f"  slack below {float(Rlo - (CENTRE - TOL)):.2e}, above {float(CENTRE + TOL - Rhi):.2e}  ok={ok}")
    return ok, dict(Zl=Zl, Zh=Zh, Dl=Dl, Dh=Dh, Zlo=Zlo, Zhi=Zhi, Dlo=Dlo, Dhi=Dhi,
                    TZlo=TZlo, TZhi=TZhi, TDlo=TDlo, TDhi=TDhi, Rlo=Rlo, Rhi=Rhi)


if __name__ == "__main__":
    z = mpmath.zeta(1.5)
    print("mpmath reference: zeta(3/2) =", mpmath.nstr(z, 20), " zeta'/zeta(3/2) =",
          mpmath.nstr(mpmath.zeta(1.5, derivative=1) / z, 20))
    for N in [int(a) for a in sys.argv[1:]] or [50, 100, 200, 400]:
        run(N)
