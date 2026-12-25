#!/usr/bin/env python3
"""
Rigorous bracket for zeta'/zeta(2), the IEANTN conclusion ZetaLogDerivValues.v1.logDeriv_two:

    exists c : R, |c - (-0.569961)| <= 1e-6  and  zeta'(2)/zeta(2) = c.

Route (every step is one a Lean solution can reproduce from Mathlib + LeanCert):

  zeta(2)  = pi^2/6                               (Mathlib: riemannZeta_two)
  zeta'(2) = -S,  S = sum_{n>=2} log n / n^2       (Mathlib: LSeries_deriv, LSeries_one_eq_riemannZeta)
  so zeta'/zeta(2) = -6 S / pi^2.

  S = P_N + T_N, P_N = sum_{2<=n<=N} log n / n^2 (finite), T_N = sum_{n>N} f(n), f(x) = log x / x^2.

  Tail bounds, two variants:
   (A) antitone only  (f decreasing on [2, oo)):
         G(N+1) <= T_N <= G(N),          G(x) = (log x + 1)/x = int_x^oo f.
   (B) convexity      (f convex on [2, oo), f'' = (6 log x - 5)/x^4 > 0 for x > e^(5/6)):
         midpoint  f(n) <= int_{n-1/2}^{n+1/2} f       =>  T_N <= G(N + 1/2)
         trapezoid int_n^{n+1} f <= (f(n)+f(n+1))/2    =>  T_N >= G(N) - f(N)/2

  log p for primes p <= N (and log N, log(N+1), log(2N+1), log 2 for the tail) are bracketed by
  rationals with denominator 10^D, rounded outward; log n for composite n is the sum over its
  factorisation, so only prime logs are certified (one LeanCert call each in Lean).
  pi is bracketed by Mathlib's Real.pi_gt_d20 / Real.pi_lt_d20.

All arithmetic below is exact (fractions.Fraction); mpmath only proposes the rational log bounds,
and each proposed bound is re-checked with Arb ball arithmetic (python-flint) before use.
"""
from fractions import Fraction as Q
import sys
import mpmath
import flint
from sympy import factorint, primerange

mpmath.mp.dps = 50
flint.ctx.prec = 200
D = 10**15                     # denominator for log bounds
PI_LO = Q(314159265358979323846, 10**20)   # Real.pi_gt_d20 : 3.14159265358979323846 < pi
PI_HI = Q(314159265358979323847, 10**20)   # Real.pi_lt_d20 : pi < 3.14159265358979323847
CENTRE = Q(-569961, 10**6)
TOL = Q(1, 10**6)


def log_bounds(x: Q):
    """Outward-rounded rational bracket of log x (x a positive rational), Arb-verified."""
    v = mpmath.log(mpmath.mpf(x.numerator) / x.denominator)
    lo = Q(int(mpmath.floor(v * D)) - 1, D)
    hi = Q(int(mpmath.ceil(v * D)) + 1, D)
    ball = flint.arb(x.numerator) / x.denominator
    lg = ball.log()
    # Arb check: lo < log x < hi rigorously
    assert (flint.arb(lo.numerator) / lo.denominator < lg), (x, "lo")
    assert (lg < flint.arb(hi.numerator) / hi.denominator), (x, "hi")
    return lo, hi


def run(N: int, variant: str, verbose=True):
    primes = list(primerange(2, N + 2))
    plog = {p: log_bounds(Q(p)) for p in primes}

    def logn(n):
        lo = hi = Q(0)
        for p, e in factorint(n).items():
            if p not in plog:
                plog[p] = log_bounds(Q(p))
            lo += e * plog[p][0]
            hi += e * plog[p][1]
        return lo, hi

    P_lo = P_hi = Q(0)
    for n in range(2, N + 1):
        lo, hi = logn(n)
        P_lo += lo / (n * n)
        P_hi += hi / (n * n)

    def G_lo(x: Q):  # lower bound of (log x + 1)/x
        return (log_bounds(x)[0] + 1) / x

    def G_hi(x: Q):
        return (log_bounds(x)[1] + 1) / x

    if variant == "A":
        T_lo = G_lo(Q(N + 1))
        T_hi = G_hi(Q(N))
    else:
        lN = logn(N)
        T_lo = G_lo(Q(N)) - lN[1] / (2 * N * N)
        T_hi = G_hi(Q(2 * N + 1, 2))
    S_lo, S_hi = P_lo + T_lo, P_hi + T_hi
    # zeta'/zeta(2) = -6 S / pi^2 ; negative, so the bracket flips
    R_lo = -6 * S_hi / PI_LO**2
    R_hi = -6 * S_lo / PI_HI**2
    ok = (CENTRE - TOL <= R_lo) and (R_hi <= CENTRE + TOL)
    if verbose:
        print(f"variant {variant}, N = {N}, primes certified = {len(plog)}")
        print(f"  S in [{float(S_lo):.15f}, {float(S_hi):.15f}]  width {float(S_hi - S_lo):.3e}")
        print(f"  zeta'/zeta(2) in [{float(R_lo):.12f}, {float(R_hi):.12f}]")
        print(f"  slack below {float(R_lo - (CENTRE - TOL)):.3e}, above {float(CENTRE + TOL - R_hi):.3e}")
        print(f"  target [-0.569962, -0.569960] satisfied: {ok}")
    return ok, S_lo, S_hi, R_lo, R_hi, plog


if __name__ == "__main__":
    truth = mpmath.zeta(2, derivative=1) / mpmath.zeta(2)
    print(f"mpmath reference zeta'/zeta(2) = {mpmath.nstr(truth, 25)}")
    # smallest N that closes, per variant
    for variant in ("B", "A"):
        lo, hi = 2, 4096
        while lo < hi:
            mid = (lo + hi) // 2
            if run(mid, variant, verbose=False)[0]:
                hi = mid
            else:
                lo = mid + 1
        print(f"\nsmallest N for variant {variant}: {lo}")
        run(lo, variant)
    print("\nchosen certificate:")
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 60, "B")
