/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant (AI-assisted)
-/
import IEANTN.Nodes.FKS.v3.Conclusions
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# An integral bound for the FKS error term

Differentiating the proposed majorant costs a factor of at least `0.99`
once `log t ≥ 2100`. This leaves `9.32 * 0.99 > 9.22023` in the derivative.
-/

namespace Ramanujan

open IEANTN Real intervalIntegral

private noncomputable def primitive (t : ℝ) :=
  9.32 * t * exp (-0.84768363 * √(log t)) / √(log t)

private noncomputable def factor (L : ℝ) := 1 - 0.84768363 / (2 * √L) - 1 / (2 * L)

private lemma factorLower {L : ℝ} (hL : 2100 ≤ L) : 0.99 ≤ factor L := by
  have hs : 45 ≤ √L := le_sqrt_of_sq_le (by linarith)
  calc
    _ ≤ 1 - 0.84768363 / (2 * 45) - 1 / (2 * 2100 : ℝ) := by norm_num
    _ ≤ factor L := by unfold factor; gcongr

private lemma derivPrimitive {t : ℝ} (ht : exp 2100 ≤ t) :
    HasDerivAt primitive (9.32 * factor (log t) * exp (-0.84768363 * √(log t)) / √(log t)) t := by
  have ht0 := (exp_pos _).trans_le ht
  have hl := log_pos ((one_lt_exp_iff.mpr (by norm_num)).trans_le ht)
  have hs := (hasDerivAt_log ht0.ne').sqrt hl.ne'
  have he := (hs.const_mul (-0.84768363)).exp
  convert! (((hasDerivAt_id' t).const_mul 9.32).mul he).div hs (sqrt_pos.2 hl).ne' using 1
  simp only [factor, Pi.mul_apply]
  rw [show 1 / (2 * log t) = 1 / (2 * √(log t) ^ 2) by rw [sq_sqrt hl.le]]
  field_simp
  ring

/-- Bound the integrated error by comparing its integrand with the derivative of
`9.32 * t * exp (-0.84768363 * √(log t)) / √(log t)`. -/
theorem errorIntegral {x : ℝ} (hx : exp 2100 ≤ x) :
    (∫ t in exp 2100..x, 9.22023 * exp (-0.84768363 * √(log t)) / √(log t)) ≤
      9.32 * x * exp (-0.84768363 * √(log x)) / √(log x) := by
  refine le_trans (b := primitive x - primitive (exp 2100)) ?_
    (sub_le_self _ (by unfold primitive; positivity))
  refine integral_le_sub_of_hasDeriv_right_of_le (g' := deriv primitive) hx
    (fun t ht ↦ (derivPrimitive ht.1).continuousAt.continuousWithinAt)
    (fun t ht ↦ (derivPrimitive ht.1.le).differentiableAt.hasDerivAt.hasDerivWithinAt) ?_ ?_
  · apply ContinuousOn.integrableOn_Icc
    intro t ht
    have ht0 := (exp_pos _).trans_le ht.1
    have hl := log_pos ((one_lt_exp_iff.mpr (by norm_num)).trans_le ht.1)
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  · intro t ht
    have hl : 2100 ≤ log t := by simpa only [log_exp] using log_le_log (exp_pos _) ht.1.le
    rw [(derivPrimitive ht.1.le).deriv]
    gcongr
    linarith [factorLower hl]

end Ramanujan
