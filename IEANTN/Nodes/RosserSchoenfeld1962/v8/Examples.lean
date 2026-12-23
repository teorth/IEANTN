/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.RosserSchoenfeld1962.v8.Conclusions

/-!
# Examples: `RosserSchoenfeld1962.v8`

Consequences of `equation_3_19`, taken as a hypothesis: `log log x < ∑_{p ≤ x} 1/p` for `x > 1`.
-/

namespace RosserSchoenfeld1962.v8.Examples

/-- The strict lower bound at a general `x > 1`. -/
example (h : RosserSchoenfeld1962.v8.equation_3_19) (x : ℝ) (hx : 1 < x) :
    Real.log (Real.log x) < ∑ p ∈ Finset.filter Nat.Prime (Finset.Iic ⌊x⌋₊), (1 / (p : ℝ)) :=
  h x hx

/-- Weakened non-strict form for any `x > 1`. -/
example (h : RosserSchoenfeld1962.v8.equation_3_19) (x : ℝ) (hx : 1 < x) :
    Real.log (Real.log x) ≤ ∑ p ∈ Finset.filter Nat.Prime (Finset.Iic ⌊x⌋₊), (1 / (p : ℝ)) :=
  (h x hx).le

/-- At `x = 2`: `log log 2 < ∑_{p ≤ 2} 1/p`. -/
example (h : RosserSchoenfeld1962.v8.equation_3_19) :
    Real.log (Real.log 2) < ∑ p ∈ Finset.filter Nat.Prime (Finset.Iic ⌊(2 : ℝ)⌋₊), (1 / (p : ℝ)) :=
  h 2 (by norm_num)

end RosserSchoenfeld1962.v8.Examples
