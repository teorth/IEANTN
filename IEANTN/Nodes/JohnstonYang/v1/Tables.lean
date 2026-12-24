/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tables: `JohnstonYang.v1`

Data from Johnston and Yang, *Some explicit estimates for the error term in the prime number
theorem*, J. Math. Anal. Appl. **527** (2023) 127460. Data only — what is claimed *about* it is in
`Conclusions.lean`.

Extracted from the LaTeX source of arXiv:2204.01980v2 rather than retyped.
-/

namespace JohnstonYang.v1

/-- **Table 1**: rows `(X, A, B, C, ε₀)` of the paper's Theorem 1.1 and Corollary 1.2.

The printed table has seven columns, `X σ K A B C ε₀`. `σ` and `K` are omitted: the caption calls
them "parameters that appear in the proof of Theorem 1.1", and Theorem 1.1 is stated "for
corresponding values of `X`, `A`, `B`, `C` and `ε₀`". The first row's `X` is `log 2`.

The LaTeX source also carries fourteen commented-out rows with other constants.
They are not in the typeset table and are not here.
The `X = 10000` row has `A = 6.72`, larger than the `X = 9000` row's `6.58`; that is as printed,
and the row's `K` is `5` where the rows above it have `4`. -/
noncomputable def table1 : List (ℝ × ℝ × ℝ × ℝ × ℝ) :=
  [
    (Real.log 2, 9.39, 1.515, 0.8274, 23.17),
    (3000, 8.86, 1.514, 0.8288, 3.14e-14),
    (4000, 8.15, 1.512, 0.8309, 3.43e-17),
    (5000, 7.65, 1.511, 0.8324, 8.14e-20),
    (6000, 7.22, 1.510, 0.8335, 3.35e-22),
    (7000, 6.99, 1.510, 0.8345, 2.14e-24),
    (8000, 6.78, 1.509, 0.8353, 1.89e-26),
    (9000, 6.58, 1.509, 0.8359, 2.22e-28),
    (10000, 6.72, 1.508, 0.8369, 3.27e-30),
    (100000, 23.13, 1.503, 0.8659, 9.12e-111),
    (1000000, 38.57, 1.502, 1.0318, 3.12e-438),
    (10000000, 42.90, 1.501, 1.0706, 6.62e-1459),
    (100000000, 44.41, 1.501, 1.0839, 2.18e-4694),
    (1000000000, 44.97, 1.501, 1.0886, 5.86e-14936),
    (10000000000, 45.17, 1.501, 1.0903, 3.45e-47335),
  ]

end JohnstonYang.v1
