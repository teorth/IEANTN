/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Solution.Interface

/-! # The square-root moment of the cancellation kernel

Bound the contribution up to `1/6` by a constant times `√s`, and integrate the
five remaining cubic pieces exactly. -/

noncomputable section
namespace ButheKernel

open MeasureTheory Set

private def momentPoly (a b c d s : ℝ) : ℝ :=
  (a + b * s + c * s^2 + d * s^3) * (s * Real.sqrt s)

private lemma hasDerivAt_momentPoly (a b c d : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (momentPoly a b c d)
      ((3/2 * a + 5/2 * b * s + 7/2 * c * s^2 + 9/2 * d * s^3) * Real.sqrt s) s := by
  have ht := hasDerivAt_id' s
  have hr : HasDerivAt (fun t => t * Real.sqrt t) (3/2 * Real.sqrt s) s := by
    convert ht.mul (Real.hasDerivAt_sqrt hs.ne') using 1 <;> try rfl
    have hp := Real.sqrt_pos.2 hs
    field_simp
    nlinarith [Real.sq_sqrt hs.le]
  have hp := (((ht.const_mul b).const_add a).add ((ht.pow 2).const_mul c)).add
    ((ht.pow 3).const_mul d)
  convert hp.mul hr using 1 <;> try rfl
  simp only [Pi.add_apply, Pi.pow_apply]
  ring

private def cellPrim (n : ℝ) : ℝ → ℝ :=
  momentPoly (-2/3 * n * (n+1)) ((6*n+3)/5 * n * (n+1))
    (-6/7 * n^2 * (n+1)^2) ((6*n^3 + 9*n^2 + n - 1)/27 * n * (n+1))

private lemma hasDerivAt_cellPrim (n : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (cellPrim n) (cubic n s * Real.sqrt s) s := by
  unfold cellPrim cubic
  convert hasDerivAt_momentPoly _ _ _ _ hs using 1
  ring

private lemma moment_small
    (hP : IntervalIntegrable (fun s => P s * Real.sqrt s) volume 0 (1 / 6))
    (hl : ∀ {s : ℝ}, 0 < s → s ≤ 1 / 6 → 0.14 ≤ P s) :
    0.14 * (2/3) * (1/6) * Real.sqrt (1/6) ≤ ∫ s in (0 : ℝ)..1/6, P s * Real.sqrt s := by
  have hi : IntervalIntegrable (fun s => 0.14 * Real.sqrt s) volume 0 (1/6) :=
    (Real.continuous_sqrt.intervalIntegrable _ _).const_mul _
  refine le_trans ?_ (intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) hi hP
    fun s hs => mul_le_mul_of_nonneg_right (hl hs.1 hs.2.le) (Real.sqrt_nonneg s))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := momentPoly (0.14 * (2/3)) 0 0 0) (by norm_num) _ _ hi]
  · apply le_of_eq
    simp [momentPoly]
    ring
  · unfold momentPoly
    fun_prop
  · intro s hs
    convert hasDerivAt_momentPoly _ _ _ _ hs.1 using 1 <;> try rfl
    ring

private lemma moment_step
    (hi : IntervalIntegrable (fun s => P s * Real.sqrt s) volume 0 1)
    (hc : ∀ (n : ℕ) {s : ℝ}, 1 ≤ n → 1 / ((n : ℝ)+1) ≤ s → s ≤ 1 / (n : ℝ) →
      P s = cubic n s) (n : ℕ) (hn : 1 ≤ n) :
    (∫ s in (0 : ℝ)..1/(n : ℝ), P s * Real.sqrt s) =
      (∫ s in (0 : ℝ)..1/((n : ℝ)+1), P s * Real.sqrt s) +
        (cellPrim n (1/n) - cellPrim n (1/((n : ℝ)+1))) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < 1/((n : ℝ)+1) := by positivity
  have hab : 1/((n : ℝ)+1) ≤ 1/(n : ℝ) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hb : 1/(n : ℝ) ≤ 1 := one_div_le_one_div_of_le zero_lt_one hn' |>.trans (by simp)
  have hsub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      IntervalIntegrable (fun s => P s * Real.sqrt s) volume a b := by
    apply hi.mono_set
    rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc ha hb
  have hcell := hsub ha.le hab hb
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hsub le_rfl ha.le (hab.trans hb)) hcell]
  congr 1
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hcell
  intro s hs
  rw [uIcc_of_le hab] at hs
  rw [hc n hn hs.1 hs.2]
  exact hasDerivAt_cellPrim _ (ha.trans_le hs.1)

/-- Lower bound for the square-root moment, using only the first five cells
and the uniform lower bound on the remaining cells. -/
theorem sqrt_moment_aux (hP : IntervalIntegrable P MeasureTheory.volume 0 1)
    (hl : ∀ {s : ℝ}, 0 < s → s ≤ 1 / 6 → 0.14 ≤ P s)
    (hc : ∀ (n : ℕ) {s : ℝ}, 1 ≤ n → 1 / ((n : ℝ)+1) ≤ s → s ≤ 1 / (n : ℝ) →
      P s = cubic n s) : 0.073 ≤ ∫ s in (0 : ℝ)..1, P s * Real.sqrt s := by
  have hi := hP.mul_continuousOn Real.continuous_sqrt.continuousOn
  have hsmall := moment_small (hi.mono_set (by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1/6), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl (by norm_num))) hl
  have h1 := moment_step hi hc 1 (by decide)
  have h2 := moment_step hi hc 2 (by decide)
  have h3 := moment_step hi hc 3 (by decide)
  have h4 := moment_step hi hc 4 (by decide)
  have h5 := moment_step hi hc 5 (by decide)
  -- After summing, the coefficients of √(1/n) for n = 2, …, 5 are all -16/315.
  -- The combined coefficient at 1/6 is positive, so only there do we round down.
  have s2 : Real.sqrt (1/2) ≤ 0.70711 := Real.sqrt_le_iff.mpr (by norm_num)
  have s3 : Real.sqrt (1/3) ≤ 0.57736 := Real.sqrt_le_iff.mpr (by norm_num)
  have s4 : Real.sqrt (1/4) ≤ 0.5 := Real.sqrt_le_iff.mpr (by norm_num)
  have s5 : Real.sqrt (1/5) ≤ 0.44722 := Real.sqrt_le_iff.mpr (by norm_num)
  have s6 : 0.40824 ≤ Real.sqrt (1/6) := Real.le_sqrt_of_sq_le (by norm_num)
  norm_num [cellPrim, momentPoly] at h1 h2 h3 h4 h5 hsmall s2 s3 s4 s5 s6
  linarith only [h1, h2, h3, h4, h5, hsmall, s2, s3, s4, s5, s6]

end ButheKernel
