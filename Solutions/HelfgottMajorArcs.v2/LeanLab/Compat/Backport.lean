/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! Two lemmas of Mathlib v4.35.0-rc3 that this Mathlib does not have, copied from there:
`Complex.hasDerivAt_Gamma_of_re_pos` and `Real.neg_rpow_div_le_log`. -/

open Filter Set MeasureTheory

theorem Complex.hasDerivAt_Gamma_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt Complex.Gamma
      (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) * (Real.log t * Real.exp (-t))) s := by
  apply (Complex.hasDerivAt_GammaIntegral hs).congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with a ha
  exact Complex.Gamma_eq_integral ha

lemma Real.neg_rpow_div_le_log {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) :
    -x ^ (-ε) / ε ≤ Real.log x := by
  have h := neg_le_neg (Real.log_le_rpow_div (inv_nonneg.mpr hx) hε)
  rwa [Real.log_inv, neg_neg, Real.inv_rpow hx, ← Real.rpow_neg hx, ← neg_div] at h
