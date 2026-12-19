/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenzhuo Zhao
-/
import Hiary.Basic
import Hiary.ApproxFuncEq

/-!
# Explicit Riemann zeta bound on `115 ≤ t ≤ 10^9`

Proves `Hiary.zeta_bound_range2`:
`‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤ 0.77 * t ^ ((1 : ℝ) / 6) * Real.log t`
for `115 ≤ t ≤ 10 ^ 9`.
-/

namespace Hiary

open Complex Real
open scoped BigOperators

private lemma norm_dirichlet_sum_le (t : ℝ) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 / 2 : ℂ) - t * Complex.I)‖ ≤
      ∑ n ∈ Finset.Icc 1 N, (Real.sqrt (n : ℝ))⁻¹ := by
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n hn => ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    rw [Finset.mem_Icc] at hn; exact_mod_cast (by omega : 0 < n)
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
    show (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I).re = -(1 / 2 : ℝ) by simp,
    Real.rpow_neg hn_pos.le, Real.sqrt_eq_rpow]

private lemma sum_inv_sqrt_le {N : ℕ} (hN : 4 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (Real.sqrt (n : ℝ))⁻¹ ≤ 2 * Real.sqrt (N : ℝ) - 1.21 := by
  induction N, hN using Nat.le_induction with
  | base =>
    rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.cast_one, Nat.cast_ofNat, Real.sqrt_one,
      inv_one]
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h2 : (Real.sqrt 2)⁻¹ ≤ (1.414 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) (Real.le_sqrt_of_sq_le (by norm_num))
    have h3 : (Real.sqrt 3)⁻¹ ≤ (1.732 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) (Real.le_sqrt_of_sq_le (by norm_num))
    rw [h4]; linarith
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    set a : ℝ := Real.sqrt (k : ℝ); set b : ℝ := Real.sqrt ((k + 1 : ℕ) : ℝ)
    have ha_sq : a ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
    have hb_sq : b ^ 2 = (k : ℝ) + 1 := by
      simpa [b, Nat.cast_add] using Real.sq_sqrt (Nat.cast_nonneg (k + 1))
    have hstep : b⁻¹ ≤ 2 * (b - a) := by
      rw [inv_eq_one_div, div_le_iff₀ (Real.sqrt_pos.2 (by positivity))]
      nlinarith [sq_nonneg (b - a), ha_sq, hb_sq]
    linarith

private lemma err_tail_le {N : ℕ} (hN : 5 ≤ N) :
    (23 / 5 : ℝ) / Real.sqrt (N : ℝ) +
      (1 + Real.log ((N : ℝ) - 1)) / (Real.pi * Real.sqrt ((N : ℝ) + 1)) ≤ 2.42 := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hsqrt6 : (2.449 : ℝ) ≤ Real.sqrt 6 := Real.le_sqrt_of_sq_le (by norm_num)
  by_cases h5 : N = 5
  · subst h5
    have hlog4 : Real.log ((5 : ℝ) - 1) ≤ 2 * 0.693148 := by
      rw [show (5 : ℝ) - 1 = 2 ^ 2 by norm_num, Real.log_pow]; push_cast
      linarith [Real.log_two_lt_d9]
    have h1 : (23 / 5 : ℝ) / Real.sqrt (5 : ℝ) ≤ (23 / 5 : ℝ) / 2.236 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Real.le_sqrt_of_sq_le (by norm_num))
    have h2 : (1 + Real.log ((5 : ℝ) - 1)) / (Real.pi * Real.sqrt ((5 : ℝ) + 1)) ≤
        (1 + 2 * 0.693148) / (3.1415 * 2.449) := by
      refine div_le_div₀ (by norm_num) (by linarith) (by norm_num) ?_
      rw [show (5 : ℝ) + 1 = 6 by norm_num]
      exact mul_le_mul hpi.le hsqrt6 (by norm_num) Real.pi_pos.le
    norm_num at *; linarith
  · have hN6 : (6 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 6 ≤ N)
    have h1 : (23 / 5 : ℝ) / Real.sqrt (N : ℝ) ≤ (23 / 5 : ℝ) / 2.449 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (hsqrt6.trans (Real.sqrt_le_sqrt hN6))
    set x : ℝ := (N : ℝ) + 1; set q : ℝ := x ^ ((1 : ℝ) / 4)
    have hx_pos : 0 < x := by linarith
    have hq_pos : 0 < q := Real.rpow_pos_of_pos hx_pos _
    have hq4 : q ^ 4 = x := by
      dsimp [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hq2 : q ^ 2 = Real.sqrt x := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ q ^ 2), show (q ^ 2) ^ 2 = q ^ 4 by ring, hq4]
    have hq_lo : (50 / 31 : ℝ) ≤ q :=
      le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hq_pos.le (by rw [hq4]; norm_num; linarith)
    have hlog_le : Real.log ((N : ℝ) - 1) ≤ 4 * (q - 1) := by
      have hle1 : Real.log ((N : ℝ) - 1) ≤ Real.log x :=
        Real.log_le_log (by linarith) (by linarith)
      have hlogx : Real.log x = 4 * Real.log q := by rw [← hq4, Real.log_pow]; push_cast; rfl
      linarith [Real.log_le_sub_one_of_pos hq_pos]
    have hquad : 4 * q - 3 ≤ 1.3268 * q ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ 0.62 * q - 1 by linarith)
        (show 0 ≤ 2.14 * q - 3 by linarith)]
    have h2 : (1 + Real.log ((N : ℝ) - 1)) / (Real.pi * Real.sqrt x) ≤ 1.3268 / 3.1415 := by
      rw [← hq2, div_le_div_iff₀ (mul_pos Real.pi_pos (sq_pos_of_pos hq_pos)) (by norm_num)]
      have h3 : (1 + Real.log ((N : ℝ) - 1)) * 3.1415 ≤ (4 * q - 3) * 3.1415 := by linarith
      have h4 : (4 * q - 3) * 3.1415 ≤ 1.3268 * (3.1415 * q ^ 2) := by linarith
      have h5' : 1.3268 * (3.1415 * q ^ 2) ≤ 1.3268 * (Real.pi * q ^ 2) := by
        nlinarith [sq_nonneg q]
      linarith
    linarith

private lemma log_115_ge : (4.7448 : ℝ) ≤ Real.log 115 := by
  have hfac : (115 : ℝ) = 2 ^ 5 * (3 / 2) ^ 3 * ((1 + 7 / 223) / (1 - 7 / 223)) := by norm_num
  have hdiv : 2 * (7 / 223 : ℝ) ≤ Real.log ((1 + 7 / 223) / (1 - 7 / 223)) :=
    two_mul_le_log_div (by norm_num) (by norm_num)
  rw [hfac, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow]; push_cast
  linarith [Real.log_two_gt_d9, log_three_div_two_gt, hdiv]

private lemma linear_le_log_on_Icc {u : ℝ} (hu1 : (1.52 : ℝ) ≤ u) (hu2 : u ≤ 6) :
    (4 / 1.583 : ℝ) * u ≤ 9.24 * Real.log u := by
  have hu0 : 0 < u := by linarith
  set w : ℝ := (6 - u) / (6 - 1.52); set v : ℝ := (u - 1.52) / (6 - 1.52)
  have hw0 : 0 ≤ w := div_nonneg (by linarith) (by norm_num)
  have hv0 : 0 ≤ v := div_nonneg (by linarith) (by norm_num)
  have hwv : w + v = 1 := by dsimp [w, v]; ring
  have hcomb : w * 1.52 + v * 6 = u := by dsimp [w, v]; ring
  have hlog_conc : w * Real.log 1.52 + v * Real.log 6 ≤ Real.log u := by
    have ha := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1.52) hu0)
    have hb := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 6) hu0)
    rw [Real.log_div (by norm_num) hu0.ne'] at ha; rw [Real.log_div (by norm_num) hu0.ne'] at hb
    have hmul := add_le_add (mul_le_mul_of_nonneg_left ha hw0) (mul_le_mul_of_nonneg_left hb hv0)
    have hrhs : w * (1.52 / u - 1) + v * (6 / u - 1) = 0 := by
      rw [show w * (1.52 / u - 1) + v * (6 / u - 1) = (w * 1.52 + v * 6) / u - (w + v) by ring,
        hcomb, hwv, div_self hu0.ne', sub_self]
    have hlhs : w * (Real.log 1.52 - Real.log u) + v * (Real.log 6 - Real.log u) =
        w * Real.log 1.52 + v * Real.log 6 - (w + v) * Real.log u := by ring
    rw [hlhs, hwv, one_mul, hrhs] at hmul; linarith
  have hlog_a : (0.40546 : ℝ) + 2 / 151 ≤ Real.log 1.52 := by
    have hdiv := two_mul_le_log_div (u := (1 / 151 : ℝ)) (by norm_num) (by norm_num)
    rw [show (1.52 : ℝ) = (3 / 2) * ((1 + 1 / 151) / (1 - 1 / 151)) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_three_div_two_gt, hdiv]
  have hlog_b : (1.7917 : ℝ) ≤ Real.log 6 := by
    rw [show (6 : ℝ) = (3 / 2) * 2 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; push_cast
    linarith [log_three_div_two_gt, Real.log_two_gt_d9]
  calc (4 / 1.583 : ℝ) * u
      = w * ((4 / 1.583 : ℝ) * 1.52) + v * ((4 / 1.583 : ℝ) * 6) := by rw [← hcomb]; ring
    _ ≤ w * (9.24 * Real.log 1.52) + v * (9.24 * Real.log 6) :=
        add_le_add (mul_le_mul_of_nonneg_left (by linarith) hw0)
          (mul_le_mul_of_nonneg_left (by linarith) hv0)
    _ = 9.24 * (w * Real.log 1.52 + v * Real.log 6) := by ring
    _ ≤ 9.24 * Real.log u := by linarith

/-- Explicit critical-line bound for `115 ≤ t ≤ 10^9`. -/
theorem zeta_bound_range2 {t : ℝ} (ht1 : 115 ≤ t) (ht2 : t ≤ (10 : ℝ) ^ 9) :
    ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤ 0.77 * t ^ ((1 : ℝ) / 6) * Real.log t := by
  have ht0 : 0 < t := by linarith
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hafe := approx_func_eq_half_line (by linarith : 114 ≤ t)
  dsimp only at hafe
  set N : ℕ := Nat.floor (Real.sqrt (t / (2 * Real.pi)))
  have hN4 : 4 ≤ N := by
    refine Nat.le_floor ?_
    rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
    norm_num; linarith [ht1, Real.pi_lt_d4]
  have hsum : ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 / 2 : ℂ) - t * Complex.I)‖ ≤
      2 * Real.sqrt (N : ℝ) - 1.21 := (norm_dirichlet_sum_le t N).trans (sum_inv_sqrt_le hN4)
  by_cases hN_eq : N = 4
  · have hsqrt4 : Real.sqrt (N : ℝ) = 2 := by
      rw [hN_eq, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hpow6 : (t ^ ((1 : ℝ) / 6)) ^ 6 = t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
    have herr2 : (1 + Real.log ((N : ℝ) - 1)) / (Real.pi * Real.sqrt ((N : ℝ) + 1)) ≤ 0.3004 := by
      rw [hN_eq, show ((4 : ℕ) : ℝ) - 1 = 3 by norm_num, show ((4 : ℕ) : ℝ) + 1 = 5 by norm_num]
      have hlog3 : Real.log 3 < 1.11 := by
        have h1 : Real.log ((3 : ℝ) ^ 5) < Real.log ((2 : ℝ) ^ 8) :=
          Real.log_lt_log (by norm_num) (by norm_num)
        rw [Real.log_pow, Real.log_pow] at h1; push_cast at h1; linarith [Real.log_two_lt_d9]
      calc (1 + Real.log 3) / (Real.pi * Real.sqrt 5)
          ≤ (1 + 1.11) / (3.1415 * 2.236) :=
            div_le_div₀ (by norm_num) (by linarith) (by norm_num)
              (mul_le_mul hpi_lo.le (Real.le_sqrt_of_sq_le (by norm_num)) (by norm_num)
                Real.pi_pos.le)
        _ ≤ 0.3004 := by norm_num
    split_ifs at hafe with hA
    · have hlhs : ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤ 8.0054 := by
        rw [hsqrt4] at hafe hsum; linarith
      have ht16 : (2.205 : ℝ) ≤ t ^ ((1 : ℝ) / 6) :=
        le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) (Real.rpow_nonneg ht0.le _)
          (by rw [hpow6]; norm_num; linarith)
      have hlogt : (4.7448 : ℝ) ≤ Real.log t := log_115_ge.trans (Real.log_le_log (by norm_num) ht1)
      nlinarith
    · have ht128 : (128 : ℝ) ≤ t := by
        have hgt : 2 * Real.pi * ((N : ℝ) + 11 / 20) ^ 2 < t := lt_of_not_ge hA
        rw [hN_eq] at hgt; push_cast at hgt; nlinarith [hpi_lo]
      have hlhs : ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤ 8.1804 := by
        rw [hsqrt4] at hafe hsum; linarith
      have ht16 : (2.24 : ℝ) ≤ t ^ ((1 : ℝ) / 6) :=
        le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) (Real.rpow_nonneg ht0.le _)
          (by rw [hpow6]; norm_num; linarith)
      have hlogt : (7 * 0.69314 : ℝ) ≤ Real.log t := by
        have h128 : (7 * 0.69314 : ℝ) ≤ Real.log 128 := by
          rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; push_cast
          linarith [Real.log_two_gt_d9]
        exact h128.trans (Real.log_le_log (by norm_num) ht128)
      nlinarith
  · have hN5 : 5 ≤ N := by omega
    have hif : (if t ≤ 2 * Real.pi * ((N : ℝ) + 11 / 20) ^ 2 then (17 / 4 : ℝ) else (23 / 5 : ℝ)) /
        Real.sqrt (N : ℝ) ≤ (23 / 5 : ℝ) / Real.sqrt (N : ℝ) :=
      div_le_div_of_nonneg_right (by split_ifs <;> norm_num) (Real.sqrt_nonneg _)
    have hzeta_le : ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤ 4 * Real.sqrt (N : ℝ) := by
      linarith [hafe, hsum, hif, err_tail_le hN5]
    have hN_sq : (N : ℝ) ^ 2 ≤ t / (2 * Real.pi) := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg N) (Nat.floor_le (Real.sqrt_nonneg _)) 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have ht157 : (157 : ℝ) ≤ t := by
      have h5 : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN5
      have h25 : 2 * Real.pi * (N : ℝ) ^ 2 ≤ t := by
        have h := mul_le_mul_of_nonneg_left hN_sq (by positivity : 0 ≤ 2 * Real.pi)
        rwa [mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)] at h
      nlinarith [hpi_lo]
    set u : ℝ := t ^ ((1 : ℝ) / 12)
    have hu12 : u ^ 12 = t := by
      dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
    have hu2 : u ^ 2 = t ^ ((1 : ℝ) / 6) := by
      dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
    have hu_lo : (1.52 : ℝ) ≤ u :=
      le_of_pow_le_pow_left₀ (by norm_num : 12 ≠ 0) (Real.rpow_nonneg ht0.le _)
        (by rw [hu12]; norm_num; linarith)
    have hu_hi : u ≤ 6 :=
      le_of_pow_le_pow_left₀ (by norm_num : 12 ≠ 0) (by norm_num)
        (by rw [hu12]; norm_num at ht2 ⊢; linarith)
    have hsqrt_le : Real.sqrt (N : ℝ) ≤ u ^ 3 / 1.583 := by
      refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
      rw [show (Real.sqrt (N : ℝ)) ^ 4 = ((Real.sqrt (N : ℝ)) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (Nat.cast_nonneg N)]
      calc (N : ℝ) ^ 2 ≤ t / (2 * Real.pi) := hN_sq
        _ ≤ t / (1.583 : ℝ) ^ 4 :=
            div_le_div_of_nonneg_left ht0.le (by positivity) (by norm_num; linarith)
        _ = (u ^ 3 / 1.583) ^ 4 := by rw [← hu12]; ring
    have hlogt : Real.log t = 12 * Real.log u := by rw [← hu12, Real.log_pow]; push_cast; rfl
    calc ‖riemannZeta (1 / 2 + t * Complex.I)‖
        ≤ 4 * Real.sqrt (N : ℝ) := hzeta_le
      _ ≤ 4 * (u ^ 3 / 1.583) := by linarith
      _ = u ^ 2 * ((4 / 1.583 : ℝ) * u) := by ring
      _ ≤ u ^ 2 * (9.24 * Real.log u) :=
          mul_le_mul_of_nonneg_left (linear_le_log_on_Icc hu_lo hu_hi) (sq_nonneg u)
      _ = 0.77 * t ^ ((1 : ℝ) / 6) * Real.log t := by rw [← hu2, hlogt]; ring

end Hiary
