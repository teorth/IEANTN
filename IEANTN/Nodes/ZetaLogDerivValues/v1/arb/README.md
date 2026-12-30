# The five numerical claims in ZetaLogDerivValues.v1

Run `uv run --with python-flint==0.9.0 python check.py` here. This replays
Chirre and Helfgott's box argument for Lemma A.7, not the Hadamard proof
in ZetaLogDerivLaurent.v1. It trusts FLINT's ball enclosures. There is no
Lean verification of this computation.

## The four values

At each real centre x the Taylor series of ζ(x+t) has real coefficients
by conjugation. Its constant term is nonzero (the series division gives
finite enclosures). Take the formal derivative before dividing by the
original series. The constant term gives ζ'/ζ(x) and the linear term at
x = −1 gives the derivative of the quotient there. All four balls lie
strictly inside the requested intervals with `margin 0 = 1`.

## Checking that the boundary bound extends inside

Put H(s) = (s−1)ζ(s)/(s+2). The pole of ζ at 1 has residue 1 and its
zero at −2 is simple by the functional equation. Thus H extends
holomorphically across both points. On each segment of the boundary of
[−3,5] + i[−4,4] the checker verifies that H misses the closed negative
real axis, by enclosing either its real part strictly above zero or its
imaginary part strictly to one side of zero. It also checks

    |G(s)| = |−ζ'/ζ(s) − 1/(s−1) + 1/(s+2)| < 1.396.

The bisection uses closed intervals and the lower half follows by
conjugation. At 128 bits I get 4361, 1233 and 1 segments on the upper
left, top and upper right respectively. Avoiding the cut makes the
boundary winding number zero, so the argument principle excludes every
zero of H inside. This step matters: a boundary bound alone would not
exclude poles of G. Now G = −H'/H is holomorphic on and inside the box.

## Coefficient signs

The maximum modulus principle and Cauchy's estimate on |s−1| = 4 give
`|[t^n]G(1+t)| ≤ 1.396/4^n`. In the regular part of −ζ'/ζ the subtracted
term `−1/(3+t)` contributes `(-1)^(n+1)/3^(n+1)`. It dominates strictly
from n = 5 on, since `1396·3^6 < 1000·4^5` and the error ratio falls by
3/4 per step. Both expansions converge on |t| < 3.

For n = 0 through 4 the checker forms U(t) = tζ(1+t) using the deflated
zeta series, then tests the signs of the coefficients of −U'/U. The
identification at zero is exact: U(t) = 1 + γt + O(t²) by the Laurent
expansion of ζ, so the constant coefficient is −γ. A decimal match would
not establish the equality in the statement.
