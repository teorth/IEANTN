/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.ZeroFreeHeight.v1.Conclusions

/-!
# Examples for `ZeroFreeHeight.v1`
-/

namespace ZeroFreeHeight.v1.Examples

open IEANTN

/-- It suffices to know RH up to the old cutoff to exclude this boundary point. -/
example (h : classical_region_descends) (R a b : ℝ) (hR : 0 < R)
    (ha : Real.exp (2 / R) < a) (hab : a ≤ b) (hrh : RiemannHypothesisUpTo b)
    (hreg : ClassicalZeroFreeRegion R b) :
    riemannZeta (((1 - 1 / (R * Real.log a) : ℝ) : ℂ) + a * Complex.I) ≠ 0 :=
  h R a b b hR ha hab le_rfl hrh hreg (1 - 1 / (R * Real.log a)) a le_rfl le_rfl

end ZeroFreeHeight.v1.Examples
