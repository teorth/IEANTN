/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Stieltjes

/-! Small arguments, using Joshua Pinckard's prime-power sum and integral estimates. -/

open IEANTN Real
open ButheNumericsRiemannPi.v1.Dev

namespace Johnston.v3

private lemma li_upper {x : ℝ} (hx : 2 ≤ x) : li x < x - 0.45 := by
  have h2 : li 2 ≤ 1.051 := by
    exact li_two_bounds.2.trans (by norm_num [SCALE])
  have h3 (t : ℝ) (ht : 2 ≤ t) (hu : t ≤ 3) : li t < t - 0.45 := by
    have hl : 0.69 ≤ log 2 := by linarith [log_two_gt_d9]
    have h := integral_le_trapezoid one_lt_two ht (by norm_num) hl (by norm_num)
      (hl.trans (log_le_log (by norm_num) ht))
    rw [← li_sub_li le_rfl ht] at h
    linarith
  rcases le_or_gt x 3 with h | h
  · exact h3 x hx h
  have hl : 1 ≤ log 3 := by linarith [log_three_gt_d9]
  have ht := integral_le_trapezoid (by norm_num : (1 : ℝ) < 3) h.le (by norm_num) hl
    (by norm_num) (hl.trans (log_le_log (by norm_num) h.le))
  rw [← li_sub_li (by norm_num) h.le] at ht
  linarith [h3 3 (by norm_num) le_rfl]

/-- Bound the logarithm using `log (2 / √x) ≤ 2 / √x - 1`, then use the
secant bound for the square root between `1.4²` and `2.83²`. -/
private lemma sqrt_log_lower {x : ℝ} (hx : 2 ≤ x) (hu : x ≤ 8) :
    0.8 * x - 0.85 < √x * log x := by
  have hx0 : 0 ≤ x := by linarith
  have hs : 1.4 ≤ √x := (le_sqrt (by norm_num) hx0).2 (by linarith)
  have ht : √x ≤ 2.83 := (sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)
  have hp : 0 < √x := by linarith
  have h := log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 2) hp)
  rw [log_div (by norm_num) hp.ne', log_sqrt hx0, le_sub_iff_add_le, le_div_iff₀ hp] at h
  linarith [sq_sqrt hx0, mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht),
    mul_le_mul_of_nonneg_right log_two_gt_d9.le hp.le]

open Finset

private lemma table (n : ℕ) (hn : 2 ≤ n) (hu : n ≤ 8) :
    let p := (Nat.primeCounting n : ℝ)
    let r := ∑ k ∈ Ioc 0 n, ppWeight k
    (n + 1 : ℝ) / 5 + 0.4 ≤ p ∧ p ≤ r ∧ r ≤ 0.8 * n + 0.15 := by
  have wp (p : ℕ) (hp : p.Prime) : ppWeight p = 1 := by
    simpa using ppWeight_pow_prime hp (le_refl 1)
  have w4 : ppWeight 4 = 1 / 2 := by
    simpa using ppWeight_pow_prime Nat.prime_two (le_of_lt one_lt_two)
  have w6 := ppWeight_eq_zero_of_not_isPrimePow (n := 6) (by decide)
  have w8 : ppWeight 8 = 1 / 3 := by
    simpa using ppWeight_pow_prime Nat.prime_two (by decide : 1 ≤ 3)
  have wp2 := wp 2 (by decide)
  have wp3 := wp 3 (by decide)
  have wp5 := wp 5 (by decide)
  have wp7 := wp 7 (by decide)
  have hs (m : ℕ) := sum_Ioc_succ_top (Nat.zero_le m) ppWeight
  have h2 := hs 1
  have h3 := hs 2
  have h4 := hs 3
  have h5 := hs 4
  have h6 := hs 5
  have h7 := hs 6
  have h8 := hs 7
  norm_num at h2 h3 h4 h5 h6 h7 h8
  have hcount : Nat.primeCounting n =
      if n = 2 then 1 else if n < 5 then 2 else if n < 7 then 3 else 4 := by
    interval_cases n <;> decide
  rw [hcount]
  interval_cases n <;>
    norm_num [h8, h7, h6, h5, h4, h3, h2, ppWeight_one, wp2, wp3, w4, wp5, w6, wp7, w8]

lemma counts {x : ℝ} (hx : 2 ≤ x) (hu : x ≤ 8) :
    |riemannPrimeCounting x - li x| < √x * log x ∧ |primeCounting x - li x| < √x * log x := by
  have hx0 : 0 ≤ x := by linarith
  have hlo : 1 ≤ li x := by
    exact le_trans (by norm_num [SCALE]) (li_two_bounds.1.trans (li_mono le_rfl hx))
  have hhi := li_upper hx
  have hlog := sqrt_log_lower hx hu
  obtain ⟨hp, hpr, hr⟩ := table ⌊x⌋₊ (Nat.le_floor (by norm_num; exact hx))
    (Nat.floor_le_of_le (by norm_num; exact hu))
  rw [riemannPrimeCounting_eq_sum_ppWeight hx0, primeCounting, abs_lt, abs_lt]
  have := Nat.lt_floor_add_one x
  have hfl := Nat.floor_le hx0
  constructor <;> constructor <;> linarith

end Johnston.v3
