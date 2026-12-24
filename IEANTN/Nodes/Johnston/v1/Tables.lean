/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tables: `Johnston.v1`

Data from Johnston, *Improving bounds on prime counting functions by partial verification of the
Riemann hypothesis*. Data only; what is claimed about it is in `Conclusions.lean`.
-/

namespace Johnston.v1

/-- **Table 2**: the pairs `(a, K)` of Theorem 4.1.

The printed table has a third column, the largest `x` the inequality `K √(x / log³ x) ≤ T` allows at
`T = 3 · 10¹²`. It follows from the other two and is omitted. -/
noncomputable def table2 : List (ℝ × ℝ) :=
  [(1, 1.19),
   (10, 0.117),
   (100, 0.0116),
   (1000, 0.00116),
   (10 ^ (4 : ℕ), 1.16e-4),
   (10 ^ (5 : ℕ), 1.16e-5),
   (10 ^ (6 : ℕ), 1.16e-6),
   (10 ^ (7 : ℕ), 1.16e-7)]

end Johnston.v1
