/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant (AI-assisted)
-/
import IEANTN.Vocabulary.ErrorTerms
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit remainder for the logarithmic integral

Differentiate the truncated expansion instead of iterating integration by parts.
For `A = 0` the error `x * series (log x) A - Li x` decreases on `[exp 2100, ∞)`;
for `A = 10000` it increases there. The initial errors cost at most `2 * x / log x ^ 8`.
-/

namespace Ramanujan

open Real IEANTN

/-- The first seven terms of `Li x / x`, with a free eighth coefficient. -/
noncomputable def series (L A : ℝ) :=
  1 / L + 1 / L ^ 2 + 2 / L ^ 3 + 6 / L ^ 4 + 24 / L ^ 5 + 120 / L ^ 6 +
    720 / L ^ 7 + A / L ^ 8

private lemma integrable {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t : ℝ ↦ 1 / log t) MeasureTheory.volume 2 x := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  rw [Set.uIcc_of_le hx] at ht
  exact (continuousAt_const.div (continuousAt_log (zero_lt_two.trans_le ht.1).ne')
    (log_pos (one_lt_two.trans_le ht.1)).ne').continuousWithinAt

-- See also Taksh Kothari's `hasDerivAt_Li` in FKS2PiFloor.v1/IntegralBounds.
private lemma derivLi {x : ℝ} (hx : 2 ≤ x) : HasDerivAt Li (1 / log x) x := by
  exact intervalIntegral.integral_hasDerivAt_right (integrable hx)
    (measurable_const.div measurable_log).stronglyMeasurable.stronglyMeasurableAtFilter
    (continuousAt_const.div (continuousAt_log (zero_lt_two.trans_le hx).ne')
      (log_pos (one_lt_two.trans_le hx)).ne')

-- Adapted from Rahim Iqbal's `hasDerivAt_div_log_pow` in DudekPlatt.v5/LiExpansion.
private lemma derivTerm (k : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    HasDerivAt (fun t ↦ t / log t ^ (k + 1))
      (1 / log x ^ (k + 1) - (k + 1 : ℝ) / log x ^ (k + 2)) x := by
  have hx0 := (zero_lt_two.trans_le hx).ne'
  have hl := (log_pos (one_lt_two.trans_le hx)).ne'
  convert! (hasDerivAt_id x).div ((hasDerivAt_log hx0).pow (k + 1))
    (pow_ne_zero _ hl) using 1
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ, Pi.pow_apply, id_eq]
  field_simp

private noncomputable def err (A x : ℝ) := x * series (log x) A - Li x

private lemma derivErr (A : ℝ) {x : ℝ} (hx : 2 ≤ x) :
    HasDerivAt (err A) (((A - 5040) * log x - 8 * A) / log x ^ 9) x := by
  have h := (derivTerm 0 hx).add (derivTerm 1 hx)
  have h := (h.add ((derivTerm 2 hx).const_mul 2)).add ((derivTerm 3 hx).const_mul 6)
  have h := (h.add ((derivTerm 4 hx).const_mul 24)).add ((derivTerm 5 hx).const_mul 120)
  have h := (h.add ((derivTerm 6 hx).const_mul 720)).add ((derivTerm 7 hx).const_mul A)
  convert! h.sub (derivLi hx) using 1
  · funext t
    simp only [err, series, Pi.sub_apply, Pi.add_apply]
    ring
  · have hl := log_pos (one_lt_two.trans_le hx)
    norm_num
    field_simp
    ring

private lemma start : 2 ≤ exp 2100 := by linarith [add_one_le_exp 2100]

private lemma initial : 0 ≤ Li (exp 2100) ∧ Li (exp 2100) ≤ 2 * exp 2100 := by
  constructor
  · apply intervalIntegral.integral_nonneg start
    intro t ht
    exact one_div_nonneg.mpr (log_nonneg (one_lt_two.le.trans ht.1))
  calc
    _ ≤ ∫ _t in (2 : ℝ)..exp 2100, (2 : ℝ) := by
      refine intervalIntegral.integral_mono_on start (integrable start) (by simp) ?_
      intro t ht
      rw [div_le_iff₀ (log_pos (one_lt_two.trans_le ht.1))]
      linarith [log_two_gt_d9, log_le_log zero_lt_two ht.1]
    _ ≤ _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; linarith

private lemma errStep (A : ℝ) {x : ℝ} (hx : exp 3156.89 ≤ x) :
    ∃ L ≥ (2100 : ℝ), ∃ c ≥ (0 : ℝ),
      err A x - err A (exp 2100) = ((A - 5040) * L - 8 * A) * c := by
  have h : exp 2100 < x := lt_of_lt_of_le (exp_lt_exp.mpr (by norm_num)) hx
  obtain ⟨t, ht, hs⟩ := exists_hasDerivAt_eq_slope (err A)
    (fun t ↦ ((A - 5040) * log t - 8 * A) / log t ^ 9) h
    (fun t ht ↦ (derivErr A (start.trans ht.1)).continuousAt.continuousWithinAt)
    (fun t ht ↦ derivErr A (start.trans ht.1.le))
  have hl : 2100 ≤ log t := by simpa only [log_exp] using log_le_log (exp_pos _) ht.1.le
  refine ⟨log t, hl, (x - exp 2100) / log t ^ 9, ?_, ?_⟩
  · exact div_nonneg (sub_nonneg.mpr h.le) (pow_nonneg (by linarith) _)
  · rw [← (eq_div_iff (sub_pos.mpr h).ne').mp hs]; ring

-- For L = log x, use log (L / 32) ≤ L / 32 - 1 to give 2100 + 8 log L ≤ L.
theorem absorb {x : ℝ} (hx : exp 3156.89 ≤ x) : exp 2100 ≤ x / log x ^ 8 := by
  have hx0 := (exp_pos _).trans_le hx
  have hl : 3156.89 ≤ log x := by simpa only [log_exp] using log_le_log (exp_pos _) hx
  have hl0 : 0 < log x := by linarith
  rw [le_div_iff₀ (by positivity : 0 < log x ^ 8), ← log_le_log_iff (by positivity) hx0,
    log_mul (exp_pos _).ne' (pow_ne_zero _ hl0.ne'), log_exp, log_pow]
  have h := log_le_sub_one_of_pos (by positivity : 0 < log x / 32)
  rw [log_div hl0.ne' (by norm_num)] at h
  push_cast
  linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 32)]

/-- Upper bound for the offset logarithmic integral. -/
theorem liUpper {x : ℝ} (hx : exp 3156.89 ≤ x) :
    Li x ≤ x * series (log x) 100000 := by
  obtain ⟨L, hL, c, hc, he⟩ := errStep 10000 hx
  have h : 0 ≤ err 10000 x - err 10000 (exp 2100) := by
    rw [he]
    exact mul_nonneg (by linarith) hc
  have h0 : 0 ≤ exp 2100 * series (log (exp 2100)) 10000 := by
    rw [log_exp]; unfold series; positivity
  have heq : x * series (log x) 100000 = x * series (log x) 10000 + 90000 * (x / log x ^ 8) := by
    unfold series; ring
  unfold err at h
  linarith only [h, h0, heq, initial.2, absorb hx, exp_pos 2100]

/-- Lower bound for the offset logarithmic integral. -/
theorem liLower {x : ℝ} (hx : exp 3156.89 ≤ x) :
    x * series (log x) (-100000) ≤ Li x := by
  obtain ⟨L, hL, c, hc, he⟩ := errStep 0 hx
  have h : err 0 x - err 0 (exp 2100) ≤ 0 := by
    rw [he]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hc
  have h0 : exp 2100 * series (log (exp 2100)) 0 ≤ exp 2100 := by
    rw [log_exp]; exact mul_le_of_le_one_right (exp_pos _).le (by norm_num [series])
  have heq : x * series (log x) (-100000) = x * series (log x) 0 - 100000 * (x / log x ^ 8) := by
    unfold series; ring
  unfold err at h
  linarith only [h, h0, heq, initial.1, absorb hx, exp_pos 2100]

end Ramanujan
