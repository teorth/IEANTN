# Copyright (c) 2026 IEANTN contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Teddy Tennant

"""Check LowZeroes.v1.sum_inv_ordinates_below_2e4 without Platt's data.

From the repository root:
    uv run --with python-flint==0.9.0 python IEANTN/Nodes/LowZeroes/v1/check_sum.py

The first check uses the contracts of arb.zeta_nzeros (all zeros with
0 < Im(s) <= T, counted with multiplicity) and acb.zeta_zeros (consecutive
nontrivial zeros, starting at index 1 here). See:
https://python-flint.readthedocs.io/en/latest/arb.html#flint.arb.zeta_nzeros
https://python-flint.readthedocs.io/en/latest/acb.html#flint.acb.zeta_zeros
https://arblib.org/acb_dirichlet.html#riemann-zeta-function-zeros

Arb documents low-index isolation via Gram's law (n <= 126) and Rosser's
rule (n <= 13999526), not unconditional rules for arbitrary n. For a check
that does not need those indexing guarantees or even the count routine,
use the returned ordinates merely as guesses for sign brackets and verify
the count by the argument principle. For the count formula and branches see:
https://arblib.org/acb_dirichlet.html#c.acb_dirichlet_backlund_s
https://python-flint.readthedocs.io/en/latest/acb.html#flint.acb.lgamma
Both checks trust FLINT ball arithmetic and special functions; neither is
a Lean proof.
"""

import flint
from flint import acb, arb, ctx

T = 20_000
N = 22_491


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def positive_real_part(left, right):
    """Cover [left,right] + iT by balls proving Re zeta > 0."""
    if acb(left.union(right), T).zeta().real > 0:
        return
    require(right - left > arb(2)**-24, f"inconclusive near {left} + {T}i")
    mid = (left + right) / 2
    positive_real_part(left, mid)
    positive_real_part(mid, right)


def theta(t):
    # acb.lgamma is the continuous log Gamma on the right half-plane,
    # not the principal log of Gamma. This branch matters for the count.
    s = acb(arb(1) / 2, t)
    return (s / 2).lgamma().imag - t * arb.pi().log() / 2


def check_count():
    require(arb(T).zeta_nzeros() == N, "unexpected N(T)")
    # On Re s = 2, |zeta(s) - 1| <= zeta(2) - 1 < 1. Check the rest of
    # the path 2 -> 2+iT -> 1/2+iT, so the continued arg stays in (-pi/2,pi/2).
    # By symmetry there is no zero anywhere at height T. Thus the exact
    # Riemann-von Mangoldt formula N(T) = 1 + (theta(T) + arg zeta)/pi
    # puts the integer count (with multiplicity) strictly within 1/2 of
    # center. There is room for at most one integer there; check it is N.
    positive_real_part(arb(1) / 2, arb(2))
    center = 1 + theta(arb(T)) / arb.pi()
    require(abs(center - N) < arb(1) / 2, f"count ambiguous: {center}")
    print(f"N({T}) = {N}; 1 + theta(T)/pi = {center}")


def hardy_z(t):
    # Real and continuous by the zeta functional equation, with the same
    # zeros as zeta(1/2 + it). Evaluate directly at exact dyadic endpoints.
    z = acb(0, theta(t)).exp() * acb(arb(1) / 2, t).zeta()
    require(z.imag.contains(0), f"nonreal Hardy Z at {t}")
    return z.real


def check_bounds(label, total):
    margin = (arb(1001) / 1000)**0  # IEANTN.margin 0
    require(margin == 1, "unexpected margin")
    lower = arb("10.319317") / margin
    upper = margin * arb("10.319318")
    require(lower < total < upper, f"{label}: bracket not certified: {total}")
    print(f"{label}: 2 sum 1/gamma = {total}")
    print(f"  lower slack: {total - lower}; upper slack: {upper - total}")


def main():
    print(f"python-flint {flint.__version__}, FLINT {flint.__FLINT_VERSION__}")
    ctx.threads = 2
    ctx.prec = 80
    check_count()
    with ctx.workprec(52):
        zeros = acb.zeta_zeros(1, N)
    require(len(zeros) == N, "wrong number of zeros")
    radius = arb(2)**-26
    previous = direct = brackets = arb(0)
    for i, zero in enumerate(zeros, 1):
        t = zero.imag
        a, b = t.mid() - radius, t.mid() + radius
        require(zero.real == arb(1) / 2, f"off critical line at {i}")
        require(previous < a < t < b < T, f"ordering or endpoint failure at {i}")
        require(hardy_z(a) * hardy_z(b) < 0, f"no certified sign change at {i}")
        previous = b
        direct += 2 / t
        brackets += 2 / a.union(b)
    # N disjoint sign changes account for the entire count: exactly one
    # simple zero in each interval, no others (including off the line).
    print(f"{N} disjoint sign changes; first {zeros[0].imag}, last {zeros[-1].imag}")
    check_bounds("zero balls", direct)
    check_bounds("sign brackets", brackets)


if __name__ == "__main__":
    main()
