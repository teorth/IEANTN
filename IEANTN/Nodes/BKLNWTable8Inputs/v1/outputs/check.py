# Copyright (c) 2026 IEANTN contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Teddy Tennant

"""Check the five BKLNW Table 8 inputs. Adapted from Buthe2016.v3 (PR #619)."""

from hashlib import sha256
from math import comb
from pathlib import Path

from flint import arb, ctx


H = 20000
TERMS = 105
# Match ../Tables.lean in order. Evaluate the logarithm at working precision.
ROWS = (
    ('19*log(10)', 25, 2900000000, '0.11', '1.93378e-8'),
    (45, 28, 6000000000, '0.12', '1.09073e-8'),
    (50, 31, 71000000000, '0.116', '1.11990e-9'),
    (100, 33, 3000000000000, '0.06', '2.45299e-12'),
    (200, 33, 3000000000000, '0.03', '1.92279e-12'),
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def integrals(c, T, a):
    """Enclose U and V; return an upper estimate for the density integral S."""
    tau = 2 * arb.pi()
    require(T > H > tau, 'density range')
    g, l, z = (T / tau).log(), (H / tau).log(), H / T
    J = [arb(1) - a]
    I = [(g*g - l*l) / 2]
    for j in range(1, TERMS):
        m = 2*j
        J.append((1 - a**(m+1)) / (m+1))
        I.append((g - arb(1)/m - z**m * (l - arb(1)/m)) / m)

    A = c / (2 * c.sinh())
    D = 2 * A
    U, V, S = arb(0), arb(0), arb(0)
    w = 1 - a*a
    for n in range(TERMS):
        Jn, In = arb(0), arb(0)
        for j in range(n+1):
            coeff = (-1)**j * comb(n, j)
            Jn += coeff * J[j]
            In += coeff * I[j]
        U += A * Jn
        V += A * (w**(n+1) / (2*n+2) - a * Jn)
        S += D * In / tau
        A *= c*c / (4 * (n+1)**2)
        D *= c*c / ((2*n+2) * (2*n+3))

    # A, D are now the first omitted coefficients. Include the full tails.
    r = c*c / (4 * (TERMS+1)**2)
    require(0 < r < 1, 'geometric ratio')
    uv_tail = A / (1 - r)
    s_tail = D * I[0] / (tau * (1 - r))
    require(0 < uv_tail < arb('1e-40') and 0 < s_tail < arb('1e-40'), 'series tails')
    error = arb(0, uv_tail.upper())
    require(error.contains(uv_tail), 'tail enclosure')
    return U + error, V + error, S + s_tail


def check_row(b, c, T, a, delta):
    require(c >= 3 and T > H and 0 < a < 1 and delta > 0, 'input range')
    eps = c / T
    x = (b - a*eps).exp()
    require(0 < eps < arb('1e-3') and x >= 100, 'epsilon or x0')
    require(c*c*eps <= arb('1e-4') and x >= 446, 'printed E2 range')
    U, V, S_upper = integrals(c, T, a)
    require(U > 0 and V > 0, 'kernel integrals')
    B = eps * (-eps).exp() * x * V / (2 * U)
    require(B > 1, 'B0')
    E1 = ((2*eps).exp() * (eps + x.log()) *
          (2*eps*V / B.log() + arb('2.01')*eps / x.sqrt() + (2*x*x).log().log() / (2*x))
          + (a*eps).expm1())
    E2 = (arb('0.16') * (1 + 1/x) / c.sinh()
          * (arb('0.71') * (c*eps).sqrt()).exp() * T.log())
    # PlattZeroSum.v1.inv_ordinate_sum_le and ZeroCount.v1.rvm_error_bound.
    Y = arb('10.3194') / 2 + S_upper + 2 * (T.log()/5 + 2) / H
    E3_upper = 2 * Y / x.sqrt() + 2/x
    total = (a*eps).exp() * (E1 + E2 + E3_upper)
    require(0 < total < delta, 'table bound')

    if b == 100:
        require(total < arb('2.011e-12'), 'stronger bound at b=100')

    # Test the printed integer bounds too, independently of formatting.
    milli = int((1000 * Y).ceil().unique_fmpz())
    ppm = int((10**6 * (1 - total / delta)).floor().unique_fmpz())
    require(0 < 1000 * Y < milli, 'printed zero sum')
    require(ppm > 0 and 10**6 * total < (10**6 - ppm) * delta, 'printed slack')
    return milli, ppm


def main(bits=320):
    table = Path(__file__).resolve().parents[1] / 'Tables.lean'
    require(sha256(table.read_bytes()).hexdigest() ==
            'dd0248cd7e322dd7a85ee2b18221ef3c587eeee93b43190fae3724042c3669af',
            'Tables.lean changed; compare ROWS again')
    ctx.prec = bits
    print('         b    1000*sum <    slack (ppm) >')
    for label, *fields in ROWS:
        b = 19 * arb(10).log() if label == '19*log(10)' else arb(label)
        try:
            milli, ppm = check_row(b, *map(arb, fields))
        except Exception as error:
            raise ValueError(f'b={label}: {error}') from error
        print(f'{label:>10} {milli:13} {ppm:16}')
    print('All 5 rows passed.')


if __name__ == '__main__':
    main()
