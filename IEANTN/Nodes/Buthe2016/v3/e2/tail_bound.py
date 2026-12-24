# Rigorous evaluation (python-flint / Arb ball arithmetic) of the closed-form bound in PROOF.md
#   sinh(c) * sum_{gamma > T} |ell_{c,eps}(gamma - i(beta - 1/2))| / gamma  <=  B(c, T)
# against the one-sided printed E2 constant  0.16 e^{0.71 sqrt(c eps)} log(c/eps),  eps = c/T.
# Every quantity below is an Arb ball; a row passes only if the upper end of B is below the lower
# end of the target.  No quadrature, no zeros: B is a finite expression in c and T.
#
# run:  python3 tail_bound.py > tail_bound.out   (python-flint 0.9.0: pip install python-flint==0.9.0)
from flint import arb, ctx

# Tables 1 and 2 of arXiv:1410.7015v4 (chebb.tex lines 52-63, 74-86): (b, c, T, alpha, delta0)
T1 = [(45, 25, '3.5e9', '0.11', '1.11742e-8'), (50, 30, '3.061e10', '0.11', '1.16465e-9'),
      (55, 30, '3.061e10', '0.1', '2.88434e-10'), (60, 28, '3.061e10', '0.09', '2.08162e-10'),
      (65, 28, '3.061e10', '0.09', '1.96865e-10'), (70, 28, '3.061e10', '0.08', '1.91910e-10'),
      (80, 28, '3.061e10', '0.07', '1.84848e-10'), (90, 29, '3.061e10', '0.06', '1.79330e-10'),
      (100, 29, '3.061e10', '0.05', '1.75185e-10'), (500, 29, '3.061e10', '0.01', '1.47067e-10'),
      (1000, 29, '3.061e10', '0.005', '1.43770e-10'), (3000, 29, '3.061e10', '0.001', '1.41594e-10')]
T2 = [(55, 39, '8.5e11', '0.1', '1.12494e-10'), (60, 33, '2.445e12', '0.11', '1.22147e-11'),
      (65, 33, '2.445e12', '0.1', '3.57125e-12'), (70, 33, '2.445e12', '0.09', '2.79233e-12'),
      (75, 32, '2.445e12', '0.08', '2.70358e-12'), (80, 33, '2.445e12', '0.08', '2.61079e-12'),
      (90, 33, '2.445e12', '0.07', '2.52129e-12'), (100, 33, '2.445e12', '0.06', '2.45229e-12'),
      (500, 33, '2.445e12', '0.012', '1.99986e-12'), (1000, 33, '2.445e12', '0.005', '1.94751e-12'),
      (2000, 33, '2.445e12', '0.003', '1.92155e-12'), (3000, 33, '2.445e12', '0.001', '1.91298e-12'),
      (4000, 33, '2.445e12', '0.001', '1.90866e-12')]

ctx.prec = 256
PI = arb.pi()
LOG2 = arb(2).log()
S2 = arb(2).sqrt()


def Q(t):
    # ZeroCount.v1.rvm_error_bound: |N(t) - M(t)| <= (1/5) log t + 2 for t >= 1
    return t.log() / 5 + 2


def bound(c, T):
    c, T = arb(c), arb(T)
    eps = c / T
    # hypotheses used in PROOF.md, section 3
    assert c >= 1 and eps <= 1 and c * eps <= 1 and T >= 2 * PI and S2 * T >= 2 * PI, (c, T)
    main = ((T / (2 * PI)).log() + PI / 2 * LOG2) / (2 * PI)                 # (3.2)
    V0 = arb(13) / 6 + 2 * c.asinh()                                         # 1 + A + B, (3.4)
    V1 = 7 + 2 * LOG2 + 1 / (12 * c * c)                                     # A' + B',  (3.5)
    EN = eps * (Q(T) * V0 + V1 / 10)                                         # (3.3)
    Ch = (2 * c * eps).sqrt().cosh()                                         # (4.2)
    m1 = S2 * c * eps + eps * eps / 4
    off1 = c * Ch * m1 / 6 * ((S2 - 1) * (S2 * T / (2 * PI)).log() / (2 * PI) + 2 * Q(S2 * T) / T)
    off2 = 4 * Ch * eps * (S2 * Q(S2 * T) / T + (T / (2 * PI)).log() / 8 + LOG2 / 4
                           + PI / 4 * (arb(1) / 5) / (S2 * T))               # (4.3)
    B = main + EN + off1 + off2
    target = arb("0.16") * (arb("0.71") * (c * eps).sqrt()).exp() * T.log()
    return B, target, main, EN, off1 + off2


def show(label, c, T):
    c, T = arb(c), arb(T)
    B, tg, mn, en, off = bound(c, T)
    ok = bool(B < tg)
    r = (B / tg).upper()
    print(f"{label:<28} c={c.str(6, radius=False):<8} T={T.str(6, radius=False):<14} B<={B.upper().str(10, radius=False)}"
          f"  target>={tg.lower().str(10, radius=False)}  B/target<={r.str(6, radius=False)}"
          f"  [N-err {en.upper().str(2, radius=False)}, off-line {off.upper().str(2, radius=False)}]  {'OK' if ok else 'FAIL'}")
    return ok, r


if __name__ == "__main__":
    allok, worst = True, arb(0)
    print("== Tables 1 and 2 of arXiv:1410.7015v4 (one line per distinct (c, T))")
    seen = set()
    for name, tab in (("T1", T1), ("T2", T2)):
        for (b, c, T, a, d) in tab:
            if (c, T) in seen:
                continue
            seen.add((c, T))
            ok, r = show(f"{name} first row e^{b}", c, arb(T))
            allok &= ok
            worst = max(worst, r) if bool(r > worst) else worst
    print("worst table ratio <=", worst.str(6, radius=False))

    print("== Theorem 2's applications of Theorem 1 (ppnt.tex l.136): y_n = e^{n/4}, c = n/8 + 5")
    worst2, fails = arb(0), []
    for n in range(72, 176):
        c = arb(n) / 8 + 5
        Ts = []
        if n <= 129:
            Ts.append(("T=2 sqrt(y)", 2 * (arb(n) / 8).exp()))
        if n >= 129:
            Ts.append(("T=4 sqrt(y/log y)", 4 * (arb(n) / 8).exp() / (arb(n) / 4).sqrt()))
        for lab, T in Ts:
            B, tg, *_ = bound(c, T)
            r = (B / tg).upper()
            if not bool(B < tg):
                fails.append((n, lab))
            if bool(r > worst2):
                worst2 = r
            if n in (72, 100, 129, 150, 175):
                show(f"n={n} {lab}", c, T)
    print(f"Theorem 2 points: {2 + 175 - 72} checked, failures: {fails}, worst ratio <= {worst2.str(6, radius=False)}")
    allok &= not fails

    print("== general range c >= 1, T >= 1e4 c^3: corners (the proof is analytic, PROOF.md section 5)")
    for c, T in ((1, arb(10) ** 4), (3, 27 * arb(10) ** 4), (40, 64000 * arb(10) ** 4),
                 (1000, arb(10) ** 13), (1, arb(10) ** 40), (10 ** 6, arb(10) ** 22)):
        ok, r = show("corner", arb(c), arb(T))
        allok &= ok
    print("ALL OK" if allok else "SOME FAILED")
