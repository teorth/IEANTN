/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.BKLNWTable8LastRow.v1.Conclusions

/-!
# Examples: `BKLNWTable8LastRow.v1`

Consequences of `table8_last_row`, taken as a hypothesis, on `[exp 25000, exp 26000]`.
-/

namespace BKLNWTable8LastRow.v1.Examples

open IEANTN

/-- At the left endpoint `exp 25000`. -/
example (h : BKLNWTable8LastRow.v1.table8_last_row) :
    |Chebyshev.psi (Real.exp 25000) - Real.exp 25000| ≤ 7.57240e-50 * Real.exp 25000 :=
  h (Real.exp 25000) le_rfl (Real.exp_le_exp.mpr (by norm_num))

/-- At the right endpoint `exp 26000`. -/
example (h : BKLNWTable8LastRow.v1.table8_last_row) :
    |Chebyshev.psi (Real.exp 26000) - Real.exp 26000| ≤ 7.57240e-50 * Real.exp 26000 :=
  h (Real.exp 26000) (Real.exp_le_exp.mpr (by norm_num)) le_rfl

/-- At a general `x` in `[exp 25000, exp 26000]`. -/
example (h : BKLNWTable8LastRow.v1.table8_last_row) (x : ℝ)
    (hx1 : Real.exp 25000 ≤ x) (hx2 : x ≤ Real.exp 26000) :
    |Chebyshev.psi x - x| ≤ 7.57240e-50 * x :=
  h x hx1 hx2

end BKLNWTable8LastRow.v1.Examples
