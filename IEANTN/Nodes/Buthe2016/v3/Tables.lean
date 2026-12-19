/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
import IEANTN.Vocabulary.ErrorTerms

/-!
# Tables: `Buthe2016.v3`

Data from Büthe, *Estimating `π(x)` and related functions under partial RH assumptions*,
Math. Comp. **85** (2016), 2483–2498, transcribed from `arXiv:1410.7015v4`. Data only — what is
claimed *about* it is in `Conclusions.lean`.

These are the paper's Tables 1 and 2 with **all five printed columns**, `e^{αε}x₀  c  T  α  δ₀`.
`Buthe2016.v1.table1`/`table2` keep only `(b, T, δ₀)`, which is all its consumers need; the `c` and
`α` columns are what Theorem 1 was applied with, and they are needed to state that the tabulated
`δ₀` really is an output of Theorem 1 (`Conclusions.lean`, `table1_theorem_1_output`).

The first column is printed as `e^b` and recorded as the natural number `b`. Every other entry is
the printed decimal as an exact rational literal: `3.061 × 10¹⁰` is `3.061e10`, and so on.
-/

namespace Buthe2016.v3

/-- **Table 1** (arXiv:1410.7015v4, p. 11): rows `(b, c, T, α, δ₀)`.

Caption: "Bounds for `T ≤ 3.061 × 10¹⁰`. The value `δ₀` is an upper bound for
`e^{αε}(ℰ₁ + ℰ₂ + ℰ₃)` in Theorem 1, applied with `ε = c/T`." The first printed column is
`e^{αε}x₀ = e^b`. -/
def table1 : List (ℕ × ℝ × ℝ × ℝ × ℝ) :=
  [
    (45, 25, 3.5e9, 0.11, 1.11742e-8),
    (50, 30, 3.061e10, 0.11, 1.16465e-9),
    (55, 30, 3.061e10, 0.1, 2.88434e-10),
    (60, 28, 3.061e10, 0.09, 2.08162e-10),
    (65, 28, 3.061e10, 0.09, 1.96865e-10),
    (70, 28, 3.061e10, 0.08, 1.91910e-10),
    (80, 28, 3.061e10, 0.07, 1.84848e-10),
    (90, 29, 3.061e10, 0.06, 1.79330e-10),
    (100, 29, 3.061e10, 0.05, 1.75185e-10),
    (500, 29, 3.061e10, 0.01, 1.47067e-10),
    (1000, 29, 3.061e10, 0.005, 1.43770e-10),
    (3000, 29, 3.061e10, 0.001, 1.41594e-10),
  ]

/-- **Table 2** (arXiv:1410.7015v4, p. 12): rows `(b, c, T, α, δ₀)`.

Caption: "Bounds for `T ≤ 2.445 × 10¹²`. The value `δ₀` is an upper bound for
`e^{αε}(ℰ₁ + ℰ₂ + ℰ₃)` in Theorem 1, applied with `ε = c/T`." The first printed column is
`e^{αε}x₀ = e^b`. The height `2.445 × 10¹²` is Gourdon's (2004). -/
def table2 : List (ℕ × ℝ × ℝ × ℝ × ℝ) :=
  [
    (55, 39, 8.5e11, 0.1, 1.12494e-10),
    (60, 33, 2.445e12, 0.11, 1.22147e-11),
    (65, 33, 2.445e12, 0.1, 3.57125e-12),
    (70, 33, 2.445e12, 0.09, 2.79233e-12),
    (75, 32, 2.445e12, 0.08, 2.70358e-12),
    (80, 33, 2.445e12, 0.08, 2.61079e-12),
    (90, 33, 2.445e12, 0.07, 2.52129e-12),
    (100, 33, 2.445e12, 0.06, 2.45229e-12),
    (500, 33, 2.445e12, 0.012, 1.99986e-12),
    (1000, 33, 2.445e12, 0.005, 1.94751e-12),
    (2000, 33, 2.445e12, 0.003, 1.92155e-12),
    (3000, 33, 2.445e12, 0.001, 1.91298e-12),
    (4000, 33, 2.445e12, 0.001, 1.90866e-12),
  ]

end Buthe2016.v3
