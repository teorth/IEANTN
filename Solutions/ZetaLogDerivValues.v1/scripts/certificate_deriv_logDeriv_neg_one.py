#!/usr/bin/env python3
"""
Rigorous bracket for (zeta'/zeta)'(-1), the IEANTN conclusion
ZetaLogDerivValues.v1.deriv_logDeriv_neg_one:

    exists c : R, |c - (-0.937985)| <= 1e-6  and  (zeta'/zeta)'(-1) = c.

Route (DerivAnalytic.lean, DerivNegOne.lean):
  differentiate the functional equation at s = 2 (cos pi = -1), with psi'(2) = pi^2/6 - 1
  (Trigamma.lean), and (zeta'/zeta)'(2) = 6T/pi^2 - 36 S^2/pi^4:

      (zeta'/zeta)'(-1) = 6T/pi^2 - 36 S^2/pi^4 - 1 - pi^2/12,

  S = sum log n / n^2,  T = sum log^2 n / n^2, each = partial sum to 2000 + convexity tail:
      -P(N) - f(N)/2  <=  tail  <=  -P(N + 1/2),
      P1 = -(log x + 1)/x,  P2 = -(log^2 x + 2 log x + 2)/x.

Every numeral used in the Lean files is re-derived or re-checked here with exact rationals and
Arb balls (python-flint). Run from this directory (gen_partial2.py supplies the T partial sum).
"""
from fractions import Fraction as Q
import subprocess
import sys
import os
import flint
from flint import arb

flint.ctx.prec = 200


def A(q: Q) -> arb:
    return arb(q.numerator) / q.denominator


def lt(x, y) -> bool:
    return bool(x < y)


# --- log brackets (LeanCert in Lean; re-checked here with Arb) --------------------------------
L0_LO, L0_HI = Q(76009024595, 10**10), Q(76009024596, 10**10)
L5_HI = Q(76011524283, 10**10)
assert lt(A(L0_LO), arb(2000).log()) and lt(arb(2000).log(), A(L0_HI))
assert lt((arb(4001) / 2).log(), A(L5_HI))

# --- partial sums ------------------------------------------------------------------------------
P_LO, P_HI = Q(933248752905, 10**12), Q(933248753178, 10**12)      # Partial.partial_bounds
here = os.path.dirname(os.path.abspath(__file__))
out = subprocess.run([sys.executable, os.path.join(here, 'gen_partial2.py')],
                     capture_output=True, text=True, check=True).stdout
LO2 = int(out.split('LO = ')[1].split()[0])
HI2 = int(out.split('HI = ')[1].split()[0])
assert (LO2, HI2) == (1951799692897, 1951799693859), (LO2, HI2)   # Partial2.partial2_bounds
Q_LO, Q_HI = Q(LO2, 10**12), Q(HI2, 10**12)

# --- S and T -----------------------------------------------------------------------------------
N = Q(2000)
S_lo = P_LO + (L0_LO + 1) / N - L0_HI / N**2 / 2
S_hi = P_HI + (L5_HI + 1) / Q(4001, 2)
T_lo = Q_LO + (L0_LO**2 + 2 * L0_LO + 2) / N - L0_HI**2 / N**2 / 2
T_hi = Q_HI + (L5_HI**2 + 2 * L5_HI + 2) / Q(4001, 2)
S_LO, S_HI = Q(937548254, 10**9), Q(937548255, 10**9)
T_LO, T_HI = Q(1989280232, 10**9), Q(1989280236, 10**9)
assert S_LO <= S_lo and S_hi <= S_HI
assert T_LO <= T_lo and T_hi <= T_HI

# --- the three pieces ----------------------------------------------------------------------------
a, b = Q(314159265358979323846, 10**20), Q(314159265358979323847, 10**20)
E = 10**12
q1 = (Q(1209337366215, E), Q(1209337368647, E))
q2 = (Q(324855533430, E), Q(324855534124, E))
q3 = (Q(822467033424, E), Q(822467033425, E))
assert q1[0] <= 6 * T_LO / b**2 and 6 * T_HI / a**2 <= q1[1]
assert q2[0] <= 36 * S_LO**2 / b**4 and 36 * S_HI**2 / a**4 <= q2[1]
assert q3[0] <= a**2 / 12 and b**2 / 12 <= q3[1]

c_lo = q1[0] - q2[1] - 1 - q3[1]
c_hi = q1[1] - q2[0] - 1 - q3[0]
CENTRE, TOL = Q(-937985, 10**6), Q(1, 10**6)
assert CENTRE - TOL <= c_lo and c_hi <= CENTRE + TOL
print(f"(zeta'/zeta)'(-1) in [{float(c_lo):.10f}, {float(c_hi):.10f}]  "
      f"(target {float(CENTRE)} +- {float(TOL)})")

# cross-checks against mpmath
import mpmath
mpmath.mp.dps = 40
Lz = lambda s: mpmath.diff(mpmath.zeta, s) / mpmath.zeta(s)
true = mpmath.diff(Lz, -1)
assert c_lo <= Q(str(true)) <= c_hi
assert S_LO <= Q(str(-mpmath.diff(mpmath.zeta, 2))) <= S_HI
assert T_LO <= Q(str(mpmath.diff(mpmath.zeta, 2, 2))) <= T_HI
assert abs(mpmath.diff(mpmath.digamma, 2) - (mpmath.pi**2 / 6 - 1)) < mpmath.mpf(10)**-30
print(f"mpmath value {mpmath.nstr(true, 15)} lies inside; S, T, psi'(2) agree: OK")
