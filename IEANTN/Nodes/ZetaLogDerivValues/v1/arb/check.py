from flint import acb, acb_series, arb, arb_series, ctx

ctx.prec = 128
ctx.cap = 8


def boundary(z, w, depth=0):
    """Certify a horizontal or vertical segment by bisection."""
    mid = (z + w) / 2
    radius = (z - w) / 2
    s = acb(arb(mid.real, abs(radius.real)), arb(mid.imag, abs(radius.imag)))
    f = acb_series([s, 1], prec=2).zeta()
    h = (s - 1) * f[0] / (s + 2)
    if h.real > 0 or h.imag > 0 or h.imag < 0:
        g = -f[1] / f[0] - 1 / (s - 1) + 1 / (s + 2)
        if abs(g) < arb('1.396'):
            return 1
    if depth >= 30:
        raise ArithmeticError(f'could not certify {s}')
    return boundary(z, mid, depth + 1) + boundary(mid, w, depth + 1)


def check():
    for x, target, derivative in [(2, '-0.569961', 0), (arb(3)/2, '-1.505235', 0),
                                  (-1, '1.985054', 0), (-1, '-0.937985', 1)]:
        f = arb_series([x, 1]).zeta()
        c = (f.derivative() / f)[derivative]
        if not abs(c - arb(target)) < arb('1e-6'):
            raise ArithmeticError(c)
        print(f'order {derivative} at {x}: {c.str(14)}')

    t = arb_series([0, 1])
    u = 1 + t * (1 + t).zeta(deflate=True)
    regular = -u.derivative() / u
    for n in range(5):
        a = (-1)**(n + 1) * regular[n]
        if not a > 0:
            raise ArithmeticError(a)
        print(f'a_{n}: {a.str(14)}')
    if 1396 * 3**6 >= 1000 * 4**5:
        raise ArithmeticError('tail not small enough')

    corners = (acb(-3), acb(-3, 4), acb(5, 4), acb(5))
    for z, w in zip(corners, corners[1:]):
        print(f'{z} to {w}: {boundary(z, w)} segments')


if __name__ == '__main__':
    check()
