"""Audit the A column of FKS Table 6 (arXiv:2204.02588v3, pp. 17, 23).

Run with Python 3 and python-flint (tested with 0.9.0). This is an external
interval check, not a dependency of the Lean proof. No data files required.
The first 19 rows are controls; the last 12 include the FKSNumerics.v1 row.
"""

from flint import arb, ctx

ctx.prec = 105
R = arb("5.5666305")
C1, C2 = arb("17.4194"), arb("2.9089")  # §5, just after (5.1)
EXTRA = arb("1.92998e-9") + arb("1e-10") + arb("6.8979e-6")

# (log x₀, A), not the rightmost column of Table 6.
ROWS = [
    (1000, "338.3058"), (2000, "263.2129"), (3000, "233.0775"),
    (4000, "215.8229"), (5000, "204.2929"), (6000, "195.8842"),
    (7000, "189.3959"), (8000, "184.1882"), (9000, "179.8849"),
    (10000, "176.2484"), (20000, "156.4775"), (30000, "147.5424"),
    (40000, "142.1006"), (50000, "138.3136"), (60000, "135.4686"),
    (70000, "133.2221"), (80000, "131.3849"), (90000, "129.8428"),
    (100000, "128.5221"), (200000, "121.0360"), (300000, "117.4647"),
    (400000, "115.2251"), (500000, "113.6357"), (600000, "112.4241"),
    (700000, "111.4565"), (800000, "110.6577"), (900000, "109.9819"),
    (10**6, "109.3992"), (10**7, "100.5097"), (10**8, "96.0345"),
    (10**9, "93.6772"),
]


def coefficient(y, K):
    # Use (3.22) directly, independently of the simplifications in (3.27).
    L = (y / R).sqrt()
    sigma = 1 - 2 / (R * L)
    p, q = 8 * (1 - sigma) / 3, 5 - 2 * sigma
    step = 3 * L / K
    total = 0
    prev = 0  # the full first mass is counted
    u = L
    for k in range(1, K + 1):
        v = L + step * k  # u = log t_{k-1}, v = log t_k
        N = C1 * (p * v).exp() * v**q + C2 * v**2  # (2.17)
        total += (2 * L - u - L**2 / u).exp() * (N - prev)
        prev, u = N, v
    return 2 * total / L**3 + EXTRA  # (5.2)


if __name__ == "__main__":
    print("log(x0)  printed  K=100000  K=200000")
    for y, printed in ROWS:
        a, b = coefficient(y, 100000), coefficient(y, 200000)
        print(y, printed, a, b, flush=True)
        target = arb(printed)
        # Strict comparisons of intervals. Overlap also fails the check.
        if not (a > target if y >= 200000 else a < target):
            raise ArithmeticError(f"unexpected result at {y}, K=100000")
        if not b < target:
            raise ArithmeticError(f"insufficient refinement at {y}")
