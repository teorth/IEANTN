#!/usr/bin/env python3
"""
Rigorous bracket for zeta'/zeta(-1), the IEANTN conclusion ZetaLogDerivValues.v1.logDeriv_neg_one:

    exists c : R, |c - 1.985054| <= 1e-6  and  zeta'(-1)/zeta(-1) = c.

Route (NegOne.lean):
  functional equation at s = 2, tan(pi) = 0, psi(2) = 1 - gamma, zeta'/zeta(2) = -6 S / pi^2:
      zeta'/zeta(-1) = 6 S / pi^2 + log(2 pi) - 1 + gamma.

  S      in [0.937547304, 0.937549205]            (Two.S_bounds)
  pi     in (3.14159265358979323846, ...847)      (Real.pi_gt_d20 / pi_lt_d20)
  log 2pi in [1.837877066, 1.837877067]           (LeanCert at 6.2831853071 / 6.2831853072, monotone)
  gamma  in [0.577215662, 0.577215984]            (EulerGamma.gamma_bounds)

gamma (EulerGamma.lean): with b(n) = H(n) - log(n + 1/2) and M = 10^10,
  b(50) - 1/(24*50.5^2) - 1/(2M+1)  <  gamma  <  b(50) - 1/(24*51^2) + 1/(24(M+1)^2) + 1/(2M).

Every numeral used in the Lean files is re-derived here with exact rationals and Arb balls
(python-flint), and each inequality the Lean proof relies on is checked.
"""
from fractions import Fraction as Q
import flint
from flint import arb

flint.ctx.prec = 200


def A(q: Q) -> arb:
    return arb(q.numerator) / q.denominator


def lt(x: arb, y: arb) -> bool:
    """x < y, certified (False if the balls overlap)."""
    return bool(x < y)


# --- gamma ---------------------------------------------------------------------------------
H50 = sum(Q(1, k) for k in range(1, 51))
assert H50 == Q(13943237577224054960759, 3099044504245996706400)
L505_LO, L505_HI = Q(3921973336, 10**9), Q(3921973337, 10**9)
assert lt(A(L505_LO), (arb(101) / 2).log())
assert lt((arb(101) / 2).log(), A(L505_HI))
M = 10**10
g_lo = H50 - L505_HI - Q(1, 24) / Q(101, 2) ** 2 - Q(1, 2 * M + 1)
g_hi = H50 - L505_LO - Q(1, 24) / Q(51) ** 2 + Q(1, 24) / Q(M + 1) ** 2 + Q(1, 2 * M)
G_LO, G_HI = Q(577215662, 10**9), Q(577215984, 10**9)
assert G_LO <= g_lo and g_hi <= G_HI, (float(g_lo), float(g_hi))
gamma = arb.const_euler()
assert lt(A(G_LO), gamma) and lt(gamma, A(G_HI))

# --- log 2 pi ------------------------------------------------------------------------------
LP_LO, LP_HI = Q(1837877066, 10**9), Q(1837877067, 10**9)
a, b = Q(62831853071, 10**10), Q(62831853072, 10**10)
PI_LO, PI_HI = Q(314159265358979323846, 10**20), Q(314159265358979323847, 10**20)
assert a <= 2 * PI_LO and 2 * PI_HI <= b
assert lt(A(LP_LO), A(a).log()) and lt(A(b).log(), A(LP_HI))

# --- 6 S / pi^2 ----------------------------------------------------------------------------
S_LO, S_HI = Q(937547304, 10**9), Q(937549205, 10**9)
Q_LO, Q_HI = Q(5699604153, 10**10), Q(5699615711, 10**10)
assert Q_LO * PI_HI ** 2 <= 6 * S_LO and 6 * S_HI <= Q_HI * PI_LO ** 2

# --- assembly ------------------------------------------------------------------------------
c_lo = Q_LO + LP_LO - 1 + G_LO
c_hi = Q_HI + LP_HI - 1 + G_HI
CENTRE, TOL = Q(1985054, 10**6), Q(1, 10**6)
assert CENTRE - TOL <= c_lo and c_hi <= CENTRE + TOL
print(f"zeta'/zeta(-1) in [{float(c_lo):.10f}, {float(c_hi):.10f}]  "
      f"(target {float(CENTRE)} +- {float(TOL)})")

# cross-check against the true value
import mpmath
mpmath.mp.dps = 40
true = mpmath.diff(mpmath.zeta, -1) / mpmath.zeta(-1)
assert c_lo <= Q(str(true)) <= c_hi
print(f"mpmath value {mpmath.nstr(true, 15)} lies inside: OK")
