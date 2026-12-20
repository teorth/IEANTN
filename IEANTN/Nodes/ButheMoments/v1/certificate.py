#!/usr/bin/env python3
"""Exact integer/rational checks for ButheMoments.v1. Run with Python 3.8+.

Sieve once through floor(exp(20)), bounding theta from above at every prime.
R(w) = (w - theta(w))/sqrt(w), A(t) = pi(t) - li(t) + (t - theta(t))/log(t).
"""
from fractions import Fraction as F
from itertools import compress, islice
from math import ceil, factorial, floor, isqrt, prod


S = 10**16  # log and theta bounds are integers in units of 1/S


def log_bounds(a, b):
    """Enclose S log(a/b) for integers a >= b > 0."""
    if not a >= b > 0:
        raise ValueError((a, b))
    # log(a/b) = 2 sum_{k odd >= 1} z^k/k with 0 <= z = u/v < 1.
    # Each floor loses less than one unit. From k = 25 on, consecutive
    # terms have ratio at most z^2, giving the geometric tail below.
    u, v = a - b, a + b
    lower = sum(2*S*u**k // (k*v**k) for k in range(1, 25, 2))
    tail = 2*S*u**25 // (25*v**23*(v*v - u*u)) + 1
    return lower, lower + 12 + tail


L2, U2 = log_bounds(2, 1)
L10 = F(3*L2 + log_bounds(10, 8)[0], S)  # 0 < L10 <= log(10)
lo, hi = log_bounds(210, 128)
L210, U210 = 7*L2 + lo, 7*U2 + hi  # theta(10) = log(2*3*5*7)


def endpoint(n):
    """Return floor(exp(n)), a lower bound on exp(n), and an upper
    bound on li(exp(n)) - li(10), for n = 16, 20."""
    # Sum exp(n) through k = 96. After term 97 the ratio is at most n/98.
    x = sum(F(n**k, factorial(k)) for k in range(97))
    tail = F(n**97, factorial(97)) / (1 - F(n, 98))
    if floor(x) != floor(x + tail):
        raise ArithmeticError('exp floor not resolved')
    # Substitute t = exp(u) and integrate exp(u)/u from log(10) to n.
    # Lowering the left endpoint to L10 increases this positive integral.
    # The constant term of exp(u) contributes log(n/L10); the tail is
    # at most the exp tail divided by 97, dropping the subtracted powers.
    log_ratio = F(2*U2 + log_bounds(n*L10.denominator, 4*L10.numerator)[1], S)
    series = sum((n**k - L10**k) / (k*factorial(k)) for k in range(1, 97))
    return floor(x), x, log_ratio + series + tail/97


def sieve(a, b, factors):
    """Odd primes in (a,b], a >= 2. Use increasing odd factors >= 3
    including every odd prime <= sqrt(b); extra composites are harmless."""
    first = (a + 1) | 1
    odds = range(first, b + 1, 2)
    flags = bytearray(b'\x01') * len(odds)
    for p in factors:
        if p*p > b:
            break
        # Strike odd multiples >= p^2. Every odd composite has a least
        # prime factor p <= its square root; stride 2p is p indices.
        m = max(p*p, ((first + p - 1)//p)*p)
        if m % 2 == 0:
            m += p
        i = (m - first)//2
        flags[i::p] = bytes(len(range(i, len(odds), p)))
    return compress(odds, flags)


def advance(theta, block):
    """Extend an upper bound on S theta, checking theta(p) <= p throughout."""
    # Group small products first. Rounding the product P up after its
    # leading 32 bits gives P <= m*2^shift, hence the log upper bound.
    product = prod(prod(block[i:i+32]) for i in range(0, len(block), 32))
    shift = max(0, product.bit_length() - 32)
    m = ((product - 1) >> shift) + 1  # ceil(P / 2^shift)
    e = m.bit_length() - 1
    upper = theta + (shift + e)*U2 + log_bounds(m, 1 << e)[1]
    # theta is nondecreasing: compare its last value with the first p.
    # If inconclusive, check both halves in order, or fail at a singleton.
    if upper <= S*block[0]:
        return upper
    mid = len(block)//2
    if not mid:
        raise ArithmeticError(f'theta check failed at {block[0]}')
    return advance(advance(theta, block[:mid]), block[mid:])


def main():
    w_values = (3593310, 36917098)
    targets = {16: 39, 20: 155}
    endpoints = {}
    for n in targets:
        b, x, li_diff = endpoint(n)
        endpoints[b] = (n, x, li_diff)
    root = isqrt(max(endpoints))
    # First sieve up to root using all odd trial factors, then use just
    # the resulting primes for every segment up to floor(exp(20)).
    factors = list(sieve(2, root, range(3, isqrt(root) + 1, 2)))
    a, pi, theta = 10, 4, U210
    if theta > 10*S:
        raise ArithmeticError('theta check failed at 10')
    for b in sorted([*w_values, *endpoints]):
        while a < b:
            end = min(a + 8_000_000, b)
            primes = sieve(a, end, factors)
            while block := list(islice(primes, 512)):
                theta = advance(theta, block)
                pi += len(block)
            a = end
        print(f'{b}: pi = {pi}, theta <= {theta}/{S}')
        if b in w_values:
            # The gap is nonnegative by the theta check, so square safely.
            gap = b*S - theta
            if gap < 0 or 100*gap**2 < 289*b*S**2:
                raise ArithmeticError(f'R check failed at {b}')
            print(f'R({b}) >= 17/10')
        else:
            n, x, li_diff = endpoints[b]
            # The numerator at 10 is positive. Bound it up, its divisor
            # down, exp(n) down and theta(exp(n)) = theta(b) up.
            upper = 4 - pi + li_diff + (10 - F(L210, S))/L10 - (x - F(theta, S))/n
            if upper > targets[n]:
                raise ArithmeticError(f'A check failed at n = {n}')
            print(f'A(10) - A(exp({n})) <= {ceil(1000*upper)}/1000 <= {targets[n]}')
    # Between primes theta stays constant and t increases.
    print('theta(t) <= t for 10 <= t <= exp(20)')


if __name__ == '__main__':
    main()
