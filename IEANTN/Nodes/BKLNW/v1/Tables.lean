/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
-/
import IEANTN.Vocabulary.ErrorTerms

/-!
# Tables: `BKLNW.v1`

Data from Broadbent, Kadiri, Lumley, Ng and Wilk, *Sharper bounds for the Chebyshev function
`theta(x)`*, Math. Comp. **90** (2021), 2281-2315. Data only -- what is claimed *about* it is in
`Conclusions.lean`.

Extracted from the typeset tables rather than retyped, so that a slip of the finger is not one of
the things that can go wrong; the per-table docstrings record what was cross-checked.
-/

namespace BKLNW.v1

/-- **Table 8**: the entries `(b, eps)` of the paper's Table 8, in the printed order.

What the table asserts is fixed by the paper's own Corollary 8.1: for `b` and `b'` **consecutive**
entries of column 1, `|psi x - x| <= eps b * x` for all `x` in `[e^b, e^b']`. The caption writes
`eps(b, b')` for the entry and lists only `b`, which is why the pairing has to be read off the
column rather than the row.

The paper also uses the entries in the unbounded form, and its own Theorem 2 states that form
outright: "Let `b > 0`. Then there exists a positive constant `eps(b)` such that
`|psi(x) - x| / x <= eps(b)` for all `x >= e^b`." Corollary 2.1 and Corollary 15.1 both apply it
that way. That is consistent with the piecewise reading
because the tabulated values are strictly decreasing (checked mechanically: all 57 consecutive
pairs), so a bound holding on each later interval holds on their union -- but only out to
`e^25000`, the last entry. Past that the table says nothing and the paper's Theorem 13 takes over.

Note also that `eps` is applied to arguments that are not tabulated: `eps(19 log 10)` with
`19 log 10 = 43.7...` is quoted as the `b = 40` entry, i.e. rounded down to the previous row,
which is the safe direction for a decreasing bound.

The first twenty-three rows (`b <= 2000`) are computed by the method of the paper's reference [3]
-- Buthe, *Estimating pi(x) and related functions under partial RH assumptions*, Math. Comp. **85**
(2016), 2483-2498, which is a *different* paper from the [4] that `Buthe.v1` records -- and the
rest (`b >= 2500`) as in the paper's Theorem 13 by the method of [37], Platt-Trudgian, *The error
term in the prime number theorem*, Math. Comp. **90** (2021), 871-881, itself distinct from the
[38] that `PlattTrudgian.v1` records. The paper notes [3] is the better of the two below
`b = 2400`. Theorem 2 is attributed to "Buthe, Platt-Trudgian" and drawn from [3], [4] and [37],
so `Buthe.v1` is one of the three inputs. See this node's `imports` notes.

Extracted from the typeset table rather than retyped. Checked at four points against the paper's
own prose: `eps(40) = 1.93378e-8` is the value Corollaries 2.1 and 5.1 quote, `eps(3000)` matches
the introduction's `4.60e-14`, and the first and last rows match the printed table. -/
def table8 : List (ℕ × ℝ) :=
  [
    (20, 4.26760e-5),
    (21, 2.58843e-5),
    (22, 1.56996e-5),
    (23, 9.52229e-6),
    (24, 5.77556e-6),
    (25, 3.50306e-6),
    (30, 2.87549e-7),
    (35, 2.36034e-8),
    (40, 1.93378e-8),
    (45, 1.09073e-8),
    (50, 1.11990e-9),
    (100, 2.45299e-12),
    (200, 2.18154e-12),
    (300, 2.09022e-12),
    (400, 2.03981e-12),
    (500, 1.99986e-12),
    (600, 1.98894e-12),
    (700, 1.97643e-12),
    (800, 1.96710e-12),
    (900, 1.95987e-12),
    (1000, 1.94751e-12),
    (1500, 1.93677e-12),
    (2000, 1.92279e-12),
    (2500, 9.06304e-13),
    (3000, 4.59972e-14),
    (3500, 2.48641e-15),
    (4000, 1.42633e-16),
    (4500, 8.68295e-18),
    (5000, 5.63030e-19),
    (5500, 3.91348e-20),
    (6000, 2.94288e-21),
    (6500, 2.38493e-22),
    (7000, 2.07655e-23),
    (7500, 1.96150e-24),
    (8000, 1.97611e-25),
    (8500, 2.12970e-26),
    (9000, 2.44532e-27),
    (9500, 2.97001e-28),
    (10000, 3.78493e-29),
    (10500, 5.10153e-30),
    (11000, 7.14264e-31),
    (11500, 1.04329e-31),
    (12000, 1.59755e-32),
    (12500, 2.53362e-33),
    (13000, 4.13554e-34),
    (13500, 7.21538e-35),
    (14000, 1.22655e-35),
    (15000, 4.10696e-37),
    (16000, 1.51402e-38),
    (17000, 6.20397e-40),
    (18000, 2.82833e-41),
    (19000, 1.36785e-42),
    (20000, 7.16209e-44),
    (21000, 4.11842e-45),
    (22000, 2.43916e-46),
    (23000, 1.56474e-47),
    (24000, 1.07022e-48),
    (25000, 7.57240e-50),
  ]

/-- **Table 15**: the entries `(b, M)` of the paper's Table 15, in the printed order, where
`b = log X₀ = log X₁` is the first column and `M k` is the column headed `m_{k+1} = M_{k+1}`.

What the table asserts is its own caption: for `k ∈ {1,…,5}`,
`−m_k x / (log x)^k < θ(x) − x` for `x > X₀` and `θ(x) − x < M_k x / (log x)^k` for `x > X₁`. The
tabulated rows have `m_k = M_k`, which is why one vector per row suffices. `thm_1b_table` below
says this; note the indexing shift, `M 0` being the paper's `M_1` and carrying exponent `1`.

**The first row is `b = 0`, and a consumer must exclude it.** The paper's claim there is for
`x > X₀ = 1`, which is fine — as `x → 1⁺` the bound `m_1/(log x)` blows up and says nothing — but
in Lean `log 1 = 0`, so at `x = 1` exactly the division is junk, `M k / 0 = 0`, and the two
inequalities collapse to `θ(1) = 1`, which is false. `thm_1b_table` therefore requires `0 < b`,
exactly as PrimeNumberTheoremAnd's version does. The row is kept because the table has it.

Extracted from the LaTeX source of arXiv:2002.11068v2 rather than retyped, and cross-checked
against PrimeNumberTheoremAnd's independent transcription in `IEANTN/BKLNW/BKLNW.lean`: 86 rows and
430 values, no discrepancies. Thresholds are rendered in the paper's own notation — `Real.log 1e5`
where it prints `log(10⁵)` — so the column can be read against the printed one without arithmetic.
Note that `b = 43` appears twice in the paper, once as `43` and once as `19 log 10 = 43.749…`; both
are kept, and they are different thresholds despite the duplicated values.

The last row is `b = 25000`, and past it the table is silent, as with `table8`. -/
noncomputable def table15 : List (ℝ × (Fin 5 → ℝ)) :=
  [
    (0, ![1.2323, 3.9649, 2.0829e1, 1.5123e2, 1.3441e5]),
    (Real.log 1e5, ![5.5316e-2, 6.4673e-1, 7.5612, 8.9346e1, 1.3441e5]),
    (Real.log 5e5, ![2.6724e-2, 3.5744e-1, 4.7808, 6.3944e1, 1.3441e5]),
    (Real.log 1e6, ![2.3240e-2, 3.2309e-1, 4.4916, 6.2444e1, 1.3441e5]),
    (Real.log 5e6, ![1.0236e-2, 1.5952e-1, 2.4860, 5.7184e1, 1.3441e5]),
    (Real.log 1e7, ![8.4725e-3, 1.3675e-1, 2.2071, 5.7184e1, 1.3441e5]),
    (Real.log 5e7, ![3.8550e-3, 6.8701e-2, 1.2244, 5.7184e1, 1.3441e5]),
    (Real.log 1e8, ![2.7457e-3, 5.0612e-2, 9.4259e-1, 5.7184e1, 1.3441e5]),
    (Real.log 1e9, ![9.5913e-4, 2.0087e-2, 4.2065e-1, 5.7184e1, 1.3441e5]),
    (Real.log 1e10, ![3.7787e-4, 8.7526e-3, 2.0274e-1, 5.7184e1, 1.3441e5]),
    (Real.log 19035709163, ![2.6773e-4, 6.3370e-3, 1.5000e-1, 5.7184e1, 1.3441e5]),
    (Real.log 2e10, ![2.4601e-4, 5.8365e-3, 1.3848e-1, 5.7184e1, 1.3441e5]),
    (Real.log 5e10, ![1.8556e-4, 4.5722e-3, 1.1266e-1, 5.7184e1, 1.3441e5]),
    (Real.log 1e11, ![1.3392e-4, 3.4053e-3, 8.6589e-2, 5.7184e1, 1.3441e5]),
    (Real.log 2e11, ![7.8683e-5, 2.0591e-3, 5.3886e-2, 5.7184e1, 1.3441e5]),
    (Real.log 3e11, ![7.0193e-5, 1.8758e-3, 5.0536e-2, 5.7184e1, 1.3441e5]),
    (Real.log 4e11, ![7.0193e-5, 1.8758e-3, 5.0536e-2, 5.7184e1, 1.3441e5]),
    (Real.log 5e11, ![6.9322e-5, 1.8717e-3, 5.0536e-2, 5.7184e1, 1.3441e5]),
    (Real.log 6e11, ![6.9322e-5, 1.8717e-3, 5.0536e-2, 5.7184e1, 1.3441e5]),
    (28, ![4.3555e-5, 1.2196e-3, 3.4148e-2, 5.7184e1, 1.3441e5]),
    (29, ![2.7336e-5, 7.9272e-4, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (30, ![1.7139e-5, 5.1415e-4, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (31, ![1.0735e-5, 3.3277e-4, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (32, ![7.0053e-6, 2.2417e-4, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (33, ![4.3798e-6, 1.4454e-4, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (34, ![2.7360e-6, 9.3023e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (35, ![1.7078e-6, 5.9771e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (36, ![1.0652e-6, 3.8345e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (37, ![8.6315e-7, 3.7979e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (38, ![8.6315e-7, 3.7979e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (39, ![8.6315e-7, 3.7979e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (40, ![8.6315e-7, 3.7979e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (41, ![8.6315e-7, 3.7979e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (42, ![8.6315e-7, 3.7979e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (43, ![8.6315e-7, 3.7979e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (19 * Real.log 10, ![8.6315e-7, 3.7979e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (44, ![7.8163e-7, 3.5174e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (45, ![5.0646e-7, 2.3298e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (46, ![3.2935e-7, 1.5480e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (47, ![2.1308e-7, 1.0376e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (48, ![1.3791e-7, 1.0376e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (49, ![8.9140e-8, 1.0376e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (50, ![5.7545e-8, 1.0376e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (55, ![6.3417e-9, 1.0376e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (60, ![4.4627e-9, 1.0376e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (65, ![4.4627e-9, 1.0376e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (70, ![4.4627e-9, 1.0376e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (80, ![4.4627e-9, 1.0376e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (90, ![4.4627e-9, 1.0376e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (100, ![4.4627e-9, 1.0376e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (200, ![4.4627e-9, 1.0376e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (300, ![4.4627e-9, 1.0376e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (400, ![4.4627e-9, 1.0376e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (500, ![4.4627e-9, 1.0376e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (600, ![4.4627e-9, 1.0376e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (700, ![4.4627e-9, 1.0376e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (800, ![4.4627e-9, 1.0376e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (900, ![4.4627e-9, 1.0376e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (1000, ![4.4627e-9, 1.0376e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (1500, ![4.4627e-9, 1.0376e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (2000, ![4.4627e-9, 1.0376e-5, 2.4334e-2, 5.7184e1, 1.3441e5]),
    (2500, ![2.2885e-9, 5.7783e-6, 1.4591e-2, 3.6840e1, 9.3021e4]),
    (3000, ![1.3915e-10, 4.2091e-7, 1.2733e-3, 3.8516, 1.1651e4]),
    (3500, ![8.7646e-12, 3.0896e-8, 1.0891e-4, 3.8390e-1, 1.3533e3]),
    (4000, ![5.7410e-13, 2.3108e-9, 9.3007e-6, 3.7436e-2, 1.5068e2]),
    (5000, ![2.8715e-15, 1.4645e-11, 7.4687e-8, 3.8091e-4, 1.9426]),
    (6000, ![1.7952e-17, 1.0951e-13, 6.6798e-10, 4.0747e-6, 2.4856e-2]),
    (7000, ![1.4744e-19, 1.0468e-15, 7.4322e-12, 5.2769e-8, 3.7466e-4]),
    (8000, ![1.6007e-21, 1.2966e-17, 1.0502e-13, 8.5065e-10, 6.8903e-6]),
    (9000, ![2.2253e-23, 2.0250e-19, 1.8428e-15, 1.6769e-11, 1.5260e-7]),
    (10000, ![3.8228e-25, 3.8610e-21, 3.8997e-17, 3.9387e-13, 3.9780e-9]),
    (11000, ![7.9284e-27, 8.8005e-23, 9.7685e-19, 1.0844e-14, 1.2036e-10]),
    (12000, ![1.9331e-28, 2.3390e-24, 2.8302e-20, 3.4245e-16, 4.1437e-12]),
    (13000, ![5.5830e-30, 7.5371e-26, 1.0175e-21, 1.3737e-17, 1.8544e-13]),
    (14000, ![1.8399e-31, 2.7598e-27, 4.1396e-23, 6.2094e-19, 9.3141e-15]),
    (15000, ![6.5712e-33, 1.0514e-28, 1.6823e-24, 2.6916e-20, 4.3065e-16]),
    (16000, ![2.5739e-34, 4.3756e-30, 7.4384e-26, 1.2646e-21, 2.1497e-17]),
    (17000, ![1.1168e-35, 2.0101e-31, 3.6182e-27, 6.5127e-23, 1.1723e-18]),
    (18000, ![5.3739e-37, 1.0211e-32, 1.9400e-28, 3.6860e-24, 7.0033e-20]),
    (19000, ![2.7357e-38, 5.4714e-34, 1.0943e-29, 2.1886e-25, 4.3772e-21]),
    (20000, ![1.5041e-39, 3.1585e-35, 6.6329e-31, 1.3929e-26, 2.9251e-22]),
    (21000, ![9.0606e-41, 1.9934e-36, 4.3853e-32, 9.6477e-28, 2.1225e-23]),
    (22000, ![5.6101e-42, 1.2904e-37, 2.9678e-33, 6.8258e-29, 1.5700e-24]),
    (23000, ![3.7554e-43, 9.0129e-39, 2.1631e-34, 5.1915e-30, 1.2460e-25]),
    (24000, ![2.6756e-44, 6.6889e-40, 1.6723e-35, 4.1806e-31, 1.0452e-26]),
    (25000, ![7.5635e-45, 1.8909e-40, 4.7272e-36, 1.1818e-31, 2.9545e-27])
  ]

end BKLNW.v1
