/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import JLi
import Mathlib.Analysis.Complex.ExponentialBounds

namespace JClass

open IEANTN Real MeasureTheory Set

/-- The regular part of `li` contributes at most `x`, and the pole at most `x / 2`. -/
private lemma small_li {x : ℝ} (hx : 2 ≤ x) : li x ∈ Icc 0 (1.5 * x) := by
  rw [li_eq hx]
  constructor
  · exact add_nonneg (log_nonneg (by linarith))
      (setIntegral_nonneg measurableSet_Ioc fun _ ht ↦ (g_mem_Icc ht.1).1)
  have hg : ∫ t in Ioc 0 x, g t ≤ ∫ _ in Ioc 0 x, (1 : ℝ) :=
    setIntegral_mono_on (integrableOn_g x) (integrableOn_const (by simp))
      measurableSet_Ioc fun _ ht ↦ (g_mem_Icc ht.1).2
  rw [setIntegral_const, smul_eq_mul, volume_real_Ioc_of_le (by linarith)] at hg
  have hl := log_le_sub_one_of_pos (show 0 < (x - 1) / 2 by linarith)
  rw [log_div (by linarith) (by norm_num)] at hl
  linarith [log_two_lt_d9]

/-- With `s = √(log x)`, the bound `log s ≥ 1 - 1/s` reduces the
comparison to a quadratic on `[0.8, 2.84]`. -/
private lemma small_factor {L : ℝ} (hl : 0.69 ≤ L) (hu : L ≤ 8) :
    1 ≤ 6 * L ^ (0.515 : ℝ) * exp (-0.8274 * √L) := by
  have hp : 0 < L := by linarith
  have hs : 0.8 ≤ √L := le_sqrt_of_sq_le (by linarith)
  have ht : √L ≤ 2.84 := (sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
  have hq : 0.8274 * √L ≤ 1.69 + 1.03 * (1 - (√L)⁻¹) := by
    apply le_of_mul_le_mul_right _ (sqrt_pos_of_pos hp)
    have hi := inv_mul_cancel₀ (sqrt_pos_of_pos hp).ne'
    linarith only [hi, ht, mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht)]
  have h6 : 1.69 ≤ log 6 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, log_mul (by norm_num) (by norm_num)]
    have h3 : 1 ≤ log 3 := (le_log_iff_exp_le (by norm_num)).mpr exp_one_lt_three.le
    linarith [log_two_gt_d9]
  have hlog := one_sub_inv_le_log_of_pos (sqrt_pos_of_pos hp)
  rw [log_sqrt hp.le] at hlog
  rw [← log_le_log_iff one_pos (by positivity), log_one, log_mul (by positivity) (by positivity),
    log_exp, log_mul (by norm_num) (by positivity), log_rpow hp]
  linarith only [h6, hlog, hq]

theorem small {x : ℝ} (hx : 2 ≤ x) (hX : x ≤ 2657) :
    |primeCounting x - li x| ≤ 9.59 * x * log x ^ (0.515 : ℝ) * exp (-0.8274 * sqrt (log x)) := by
  have hx0 : 0 ≤ x := by linarith
  have hpi : primeCounting x ≤ x + 1 := by
    have hc : Nat.primeCounting ⌊x⌋₊ ≤ ⌊x⌋₊ + 1 := Nat.count_le Nat.Prime
    refine (Nat.cast_le (α := ℝ) |>.mpr hc).trans ?_
    push_cast
    exact add_le_add_left (Nat.floor_le hx0) _
  have hdiff : |primeCounting x - li x| ≤ 1.5 * x := by
    obtain ⟨hl, hu⟩ := small_li hx
    have hp : 0 ≤ primeCounting x := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith
  have hl : 0.69 ≤ log x := by
    linarith [log_two_gt_d9, log_le_log (show (0 : ℝ) < 2 by norm_num) hx]
  have hu : log x ≤ 8 := by
    have h : (2.7 : ℝ) ^ 8 ≤ exp 1 ^ 8 := by gcongr; linarith [exp_one_gt_d9]
    rw [← exp_nat_mul] at h
    norm_num at h
    exact (log_le_iff_le_exp (by linarith)).mpr (by linarith)
  have hL : 0 < log x := by linarith
  calc
    _ ≤ 1.5 * x := hdiff
    _ ≤ 1.5 * x * (6 * log x ^ (0.515 : ℝ) * exp (-0.8274 * √(log x))) :=
      le_mul_of_one_le_right (by positivity) (small_factor hl hu)
    _ = 9 * x * log x ^ (0.515 : ℝ) * exp (-0.8274 * √(log x)) := by ring
    _ ≤ _ := by gcongr; norm_num

end JClass
