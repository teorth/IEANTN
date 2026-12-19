/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenzhuo Zhao
-/
import Hiary.Basic
import Hiary.ApproxFuncEq
import Hiary.WeylBlock

/-!
# Explicit Riemann zeta bound on `10^9 ≤ t`

Proves `Hiary.zeta_bound_range3`:
`‖riemannZeta (1 / 2 + t * I)‖ ≤ 0.77 * t ^ (1 / 6) * Real.log t` for `10^9 ≤ t`.
-/

namespace Hiary

open Complex Real
open scoped BigOperators

private noncomputable def zterm (t : ℝ) (n : ℕ) : ℂ :=
  (n : ℂ) ^ (-(1 / 2 : ℂ) - t * Complex.I)

private lemma norm_sum_Icc_split {a b c : ℕ} (hab : a ≤ b + 1) (hbc : b ≤ c) (f : ℕ → ℂ) :
    ‖∑ n ∈ Finset.Icc a c, f n‖ ≤
      ‖∑ n ∈ Finset.Icc a b, f n‖ + ‖∑ n ∈ Finset.Icc (b + 1) c, f n‖ := by
  have hIcc : Finset.Icc a c = Finset.Icc a b ∪ Finset.Icc (b + 1) c := by
    ext n; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc a b) (Finset.Icc (b + 1) c) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hIcc, Finset.sum_union hdisj]; exact norm_add_le _ _

private lemma rpow_one_third_ge {t : ℝ} (ht : (10 : ℝ) ^ 9 ≤ t) :
    (1000 : ℝ) ≤ t ^ ((1 : ℝ) / 3) := by
  have h1 : (1000 : ℝ) = ((10 : ℝ) ^ 9) ^ ((1 : ℝ) / 3) := by
    rw [show (10 : ℝ) ^ 9 = (1000 : ℝ) ^ (3 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  exact h1 ▸ Real.rpow_le_rpow (by norm_num) ht (by norm_num)

private lemma norm_dirichlet_prefix_le (M : ℕ) (t : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 M, zterm t n‖ ≤ 2 * Real.sqrt (M : ℝ) := by
  have hsum : ∑ n ∈ Finset.Icc 1 M, (Real.sqrt (n : ℝ))⁻¹ ≤ 2 * Real.sqrt (M : ℝ) := by
    induction M with
    | zero => simp
    | succ m ih =>
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hm1 : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.2 (Nat.succ_pos m)
      have hsq1 : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 hm1
      have hprod_sq : (2 * Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 ≤
          (2 * (m : ℝ) + 1) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hm0, Real.sq_sqrt hm1.le]; push_cast; nlinarith
      have hprod := le_of_sq_le_sq hprod_sq (by positivity)
      have hstep : 2 * Real.sqrt (m : ℝ) + (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ ≤
          2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
        rw [← mul_le_mul_iff_left₀ hsq1, add_mul, inv_mul_cancel₀ hsq1.ne']
        have hsq_eq : 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) =
            2 * (m : ℝ) + 2 := by rw [mul_assoc, Real.mul_self_sqrt hm1.le]; push_cast; ring
        linarith
      linarith
  refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) hsum)
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    rw [Finset.mem_Icc] at hn; exact_mod_cast (by omega : 0 < n)
  rw [zterm, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
    show (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I).re = -(1 / 2 : ℝ) by simp,
    Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]

private lemma floor_sqrt_le {t : ℝ} (ht0 : 0 < t) :
    (Nat.floor (Real.sqrt (t / (2 * Real.pi))) : ℝ) ≤ (2 / 5 : ℝ) * Real.sqrt t := by
  have h1 := Nat.floor_le (Real.sqrt_nonneg (t / (2 * Real.pi)))
  have h2 : (5 / 2 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
    (Real.le_sqrt (by norm_num) (by positivity)).2 (by linarith [Real.pi_gt_d4])
  have h3 : Real.sqrt (t / (2 * Real.pi)) ≤ (2 / 5 : ℝ) * Real.sqrt t := by
    rw [Real.sqrt_div ht0.le]
    linarith [div_le_div_of_nonneg_left (Real.sqrt_nonneg t) (by norm_num) h2]
  linarith

private lemma weyl_block_le {t : ℝ} (ht : (10 : ℝ) ^ 9 ≤ t) {M L : ℕ}
    (hM1 : 4 * t ^ ((1 : ℝ) / 3) ≤ ((M + 1 : ℕ) : ℝ))
    (hMN : M < Nat.floor (Real.sqrt (t / (2 * Real.pi)))) (hL : 5 * L ≤ M + 1) :
    ‖∑ n ∈ Finset.Icc (M + 1) (M + L), zterm t n‖ ≤
      (382 / 1000 : ℝ) * t ^ ((1 : ℝ) / 6) + 36 / 10 := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hbase : ‖∑ n ∈ Finset.Icc (M + 1) (M + L), zterm t n‖ ≤
      (382 / 1000 : ℝ) * t ^ ((1 : ℝ) / 6) + 9 * ((M + 1 : ℕ) : ℝ) * t ^ (-(1 : ℝ) / 2) :=
    weyl_block_dyadic ht hM1 hL
  have hMN1 : ((M + 1 : ℕ) : ℝ) ≤ (Nat.floor (Real.sqrt (t / (2 * Real.pi))) : ℝ) := by
    exact_mod_cast hMN
  have hM_le : ((M + 1 : ℕ) : ℝ) ≤ (2 / 5 : ℝ) * Real.sqrt t := hMN1.trans (floor_sqrt_le ht0)
  have hsq_inv : Real.sqrt t * t ^ (-(1 : ℝ) / 2) = 1 := by
    rw [Real.sqrt_eq_rpow, show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg ht0.le]
    exact mul_inv_cancel₀ (Real.rpow_pos_of_pos ht0 _).ne'
  have herr : 9 * ((M + 1 : ℕ) : ℝ) * t ^ (-(1 : ℝ) / 2) ≤ 36 / 10 := by
    have h1 := mul_le_mul_of_nonneg_left hM_le (by norm_num : (0 : ℝ) ≤ 9)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht0.le (-(1 : ℝ) / 2))
    rw [show 9 * (2 / 5 * Real.sqrt t) * t ^ (-(1 : ℝ) / 2) =
        9 * (2 / 5 : ℝ) * (Real.sqrt t * t ^ (-(1 : ℝ) / 2)) by ring, hsq_inv] at h2
    linarith
  linarith

private lemma weyl_tail_bound {t : ℝ} (ht : (10 : ℝ) ^ 9 ≤ t) :
    ∀ k M : ℕ, Nat.floor (Real.sqrt (t / (2 * Real.pi))) - M = k →
      M ≤ Nat.floor (Real.sqrt (t / (2 * Real.pi))) →
      4 * t ^ ((1 : ℝ) / 3) ≤ ((M + 1 : ℕ) : ℝ) →
      ‖∑ n ∈ Finset.Icc (M + 1) (Nat.floor (Real.sqrt (t / (2 * Real.pi)))), zterm t n‖ ≤
        ((382 / 1000 : ℝ) * t ^ ((1 : ℝ) / 6) + 36 / 10) *
          (Real.log (((Nat.floor (Real.sqrt (t / (2 * Real.pi))) + 1 : ℕ) : ℝ) /
            ((M + 1 : ℕ) : ℝ)) / Real.log (1199 / 1000) + 1) := by
  let N : ℕ := Nat.floor (Real.sqrt (t / (2 * Real.pi)))
  change ∀ k M : ℕ, N - M = k → M ≤ N → 4 * t ^ ((1 : ℝ) / 3) ≤ ((M + 1 : ℕ) : ℝ) → _
  have ht13 := rpow_one_third_ge ht
  have hlogc_pos : 0 < Real.log (1199 / 1000) := Real.log_pos (by norm_num)
  let B : ℝ := (382 / 1000 : ℝ) * t ^ ((1 : ℝ) / 6) + 36 / 10
  have hB0 : 0 ≤ B := by positivity
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
    intro M hk hMN hM1
    by_cases hk0 : k = 0
    · have heq : M = N := by omega
      rw [Finset.Icc_eq_empty_of_lt (by omega : N < M + 1), Finset.sum_empty, norm_zero]
      have hlog : 0 ≤ Real.log (((N + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) :=
        Real.log_nonneg (by rw [heq, div_self (by positivity)])
      exact mul_nonneg hB0 (by positivity)
    · have hMN_lt : M < N := by omega
      have hM4000 : 4000 ≤ M + 1 := by
        exact_mod_cast (show (4000 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) by linarith)
      let L : ℕ := min (N - M) ((M + 1) / 5)
      have hL5 : 5 * L ≤ M + 1 := by have := min_le_right (N - M) ((M + 1) / 5); omega
      have hL_le : M + L ≤ N := by have := min_le_left (N - M) ((M + 1) / 5); omega
      have htri := norm_sum_Icc_split (by omega : M + 1 ≤ M + L + 1) hL_le (zterm t)
      have hblk : ‖∑ n ∈ Finset.Icc (M + 1) (M + L), zterm t n‖ ≤ B :=
        weyl_block_le ht hM1 hMN_lt hL5
      by_cases hlast : N - M ≤ (M + 1) / 5
      · have hML_eq : M + L = N := by dsimp [L]; omega
        rw [Finset.Icc_eq_empty_of_lt (by omega : N < M + L + 1),
          Finset.sum_empty, norm_zero, add_zero] at htri
        have hrat : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) :=
          (one_le_div (by positivity)).2 (by exact_mod_cast (by omega : M + 1 ≤ N + 1))
        have hfac : 1 ≤ Real.log (((N + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) /
            Real.log (1199 / 1000) + 1 := by
          linarith [div_nonneg (Real.log_nonneg hrat) hlogc_pos.le]
        exact (htri.trans hblk).trans (le_mul_of_one_le_right hB0 hfac)
      · have hL_eq : L = (M + 1) / 5 := by dsimp [L]; omega
        let M' : ℕ := M + L
        have hM'1 : 4 * t ^ ((1 : ℝ) / 3) ≤ ((M' + 1 : ℕ) : ℝ) :=
          hM1.trans (by exact_mod_cast (by omega : M + 1 ≤ M' + 1))
        have htail : ‖∑ n ∈ Finset.Icc (M' + 1) N, zterm t n‖ ≤ B *
            (Real.log (((N + 1 : ℕ) : ℝ) / ((M' + 1 : ℕ) : ℝ)) / Real.log (1199 / 1000) + 1) :=
          ih (N - M') (by dsimp [M']; omega) M' rfl hL_le hM'1
        have hratio_real : (1199 / 1000 : ℝ) ≤ ((M' + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          exact_mod_cast (by dsimp [M']; rw [hL_eq]; omega : 1199 * (M + 1) ≤ (M' + 1) * 1000)
        have hlog_sub : Real.log (((M' + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) =
            Real.log (((N + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) -
              Real.log (((N + 1 : ℕ) : ℝ) / ((M' + 1 : ℕ) : ℝ)) := by
          rw [Real.log_div (by positivity) (by positivity),
            Real.log_div (by positivity) (by positivity),
            Real.log_div (by positivity) (by positivity)]; ring
        have hdiv : 1 ≤ (Real.log (((N + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) -
            Real.log (((N + 1 : ℕ) : ℝ) / ((M' + 1 : ℕ) : ℝ))) / Real.log (1199 / 1000) := by
          rw [one_le_div hlogc_pos, ← hlog_sub]; exact Real.log_le_log (by norm_num) hratio_real
        rw [sub_div] at hdiv
        calc ‖∑ n ∈ Finset.Icc (M + 1) N, zterm t n‖
            ≤ B * (1 + (Real.log (((N + 1 : ℕ) : ℝ) / ((M' + 1 : ℕ) : ℝ)) /
                Real.log (1199 / 1000) + 1)) := by linarith [add_le_add hblk htail]
          _ ≤ B * (Real.log (((N + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) /
                Real.log (1199 / 1000) + 1) := mul_le_mul_of_nonneg_left (by linarith) hB0

private lemma log_ten_pow_nine_bounds :
    (20.722 : ℝ) ≤ Real.log ((10 : ℝ) ^ 9) ∧ Real.log ((10 : ℝ) ^ 9) ≤ 20.726 := by
  have h10 : Real.log (10 : ℝ) = Real.log (10 / 9) + 2 * Real.log 3 := by
    rw [show (10 : ℝ) = (10 / 9) * (3 : ℝ) ^ (2 : ℕ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have hq : (1 + (1 / 19 : ℝ)) / (1 - 1 / 19) = 10 / 9 := by norm_num
  have hlo := two_mul_le_log_div (u := 1 / 19) (by norm_num) (by norm_num)
  have hhi := log_div_le_two_mul_div (u := 1 / 19) (by norm_num) (by norm_num)
  rw [hq] at hlo hhi
  have hpow : Real.log ((10 : ℝ) ^ 9) = 9 * Real.log 10 := by rw [Real.log_pow]; norm_num
  rw [hpow, h10]; constructor <;> linarith [Real.log_three_gt_d9, Real.log_three_lt_d9]

private lemma final_algebra_range3 {t : ℝ} (ht : (10 : ℝ) ^ 9 ≤ t) :
    8 * t ^ ((1 : ℝ) / 6) + 2 * ((382 / 1000 : ℝ) * t ^ ((1 : ℝ) / 6) + 36 / 10) *
        (((1 / 6 : ℝ) * Real.log t - 2.197) / (398 / 2199) + 1) + 1 / 2 ≤
      0.77 * t ^ ((1 : ℝ) / 6) * Real.log t := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  let s : ℝ := t ^ ((1 : ℝ) / 6); let u : ℝ := Real.log t
  let s₀ : ℝ := ((10 : ℝ) ^ 9) ^ ((1 : ℝ) / 6); let u₀ : ℝ := Real.log ((10 : ℝ) ^ 9)
  have hs₀_pos : 0 < s₀ := Real.rpow_pos_of_pos (by norm_num) _
  have hs_pos : 0 < s := Real.rpow_pos_of_pos ht0 _
  have hs₀_ge : (31.6 : ℝ) ≤ s₀ := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) hs₀_pos.le ?_
    have hs6 : s₀ ^ (6 : ℕ) = (10 : ℝ) ^ 9 := by
      dsimp [s₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hs6]; norm_num
  have hu_ge : (20.722 : ℝ) ≤ u :=
    log_ten_pow_nine_bounds.1.trans (Real.log_le_log (by norm_num) ht)
  have hs_lb1 : s₀ * (1 + (u - u₀) / 6) ≤ s := by
    have h1 := Real.add_one_le_exp (Real.log (s / s₀))
    rw [Real.exp_log (div_pos hs_pos hs₀_pos)] at h1
    have h2 : Real.log (s / s₀) = (u - u₀) / 6 := by
      rw [Real.log_div hs_pos.ne' hs₀_pos.ne']
      dsimp [s, s₀, u, u₀]; rw [Real.log_rpow ht0, Real.log_rpow (by norm_num)]; ring
    have h3 : 1 + (u - u₀) / 6 ≤ s / s₀ := by linarith
    rwa [le_div_iff₀ hs₀_pos, mul_comm] at h3
  have hu₀_hi : u₀ ≤ 20.726 := log_ten_pow_nine_bounds.2
  let s_lb : ℝ := (31.6 : ℝ) * (1 + (u - 20.726) / 6)
  have hs_lb : s_lb ≤ s :=
    (mul_le_mul hs₀_ge (by linarith) (by linarith) hs₀_pos.le).trans hs_lb1
  let L : ℝ := ((1 / 6 : ℝ) * u - 2.197) / (398 / 2199) + 1
  let A : ℝ := 0.77 * u - (8 + 2 * (382 / 1000 : ℝ) * L)
  have hA_mul : A * s_lb ≤ A * s := mul_le_mul_of_nonneg_left hs_lb (by dsimp [A, L]; linarith)
  let v : ℝ := u - 20.722
  have hv0 : 0 ≤ v := by dsimp [v]; linarith
  have hid : A * s_lb - (2 * (36 / 10 : ℝ) * L + 1 / 2) =
      (348311 / 995000 : ℝ) * v ^ 2 + (4036180007 / 746250000 : ℝ) * v +
        (4448819807 / 2332031250 : ℝ) := by
    dsimp [A, L, s_lb]; rw [show u = 20.722 + v by dsimp [v]; ring]; ring
  have hquad : 0 ≤ A * s_lb - (2 * (36 / 10 : ℝ) * L + 1 / 2) := by rw [hid]; positivity
  have hgoal : 2 * (36 / 10 : ℝ) * L + 1 / 2 ≤ A * s := by linarith
  dsimp [A] at hgoal
  change 8 * s + 2 * ((382 / 1000 : ℝ) * s + 36 / 10) * L + 1 / 2 ≤ 0.77 * s * u; linarith

/-- Explicit Riemann zeta bound `‖ζ(1/2 + it)‖ ≤ 0.77 * t^(1/6) * log t` for `10^9 ≤ t`. -/
theorem zeta_bound_range3 {t : ℝ} (ht : (10 : ℝ) ^ 9 ≤ t) :
    ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤ 0.77 * t ^ ((1 : ℝ) / 6) * Real.log t := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hafe := approx_func_eq_large ht; dsimp only at hafe
  let N : ℕ := Nat.floor (Real.sqrt (t / (2 * Real.pi)))
  let M₀ : ℕ := Nat.ceil (4 * t ^ ((1 : ℝ) / 3)) - 1
  have ht13 := rpow_one_third_ge ht
  have hceil_ge : 4000 ≤ Nat.ceil (4 * t ^ ((1 : ℝ) / 3)) := by
    exact_mod_cast (show (4000 : ℝ) ≤ (Nat.ceil (4 * t ^ ((1 : ℝ) / 3)) : ℕ) from
      (by linarith : (4000 : ℝ) ≤ 4 * t ^ ((1 : ℝ) / 3)).trans (Nat.le_ceil _))
  have hM0_add : M₀ + 1 = Nat.ceil (4 * t ^ ((1 : ℝ) / 3)) := by dsimp [M₀]; omega
  have hM0_ge : 4 * t ^ ((1 : ℝ) / 3) ≤ ((M₀ + 1 : ℕ) : ℝ) := by rw [hM0_add]; exact Nat.le_ceil _
  have hM0_lt : (M₀ : ℝ) < 4 * t ^ ((1 : ℝ) / 3) := by
    by_contra hge; push Not at hge
    have hc : Nat.ceil (4 * t ^ ((1 : ℝ) / 3)) ≤ M₀ := Nat.ceil_le.2 hge; omega
  have h4_lt_sqrt : 4 * t ^ ((1 : ℝ) / 3) < Real.sqrt (t / (2 * Real.pi)) := by
    rw [Real.lt_sqrt (by positivity), mul_pow, ← Real.rpow_natCast (t ^ ((1 : ℝ) / 3)),
      ← Real.rpow_mul ht0.le, lt_div_iff₀ (by positivity)]
    have hmul : t ^ ((1 : ℝ) / 3) * t ^ ((1 : ℝ) / 3 * (2 : ℕ)) = t := by
      rw [← Real.rpow_add ht0]; norm_num
    have h2pi_lt : (4 : ℝ) ^ 2 * (2 * Real.pi) < t ^ ((1 : ℝ) / 3) := by
      linarith [Real.pi_lt_d4, ht13]
    calc (4 : ℝ) ^ 2 * t ^ ((1 : ℝ) / 3 * (2 : ℕ)) * (2 * Real.pi)
        = ((4 : ℝ) ^ 2 * (2 * Real.pi)) * t ^ ((1 : ℝ) / 3 * (2 : ℕ)) := by ring
      _ < t ^ ((1 : ℝ) / 3) * t ^ ((1 : ℝ) / 3 * (2 : ℕ)) :=
          mul_lt_mul_of_pos_right h2pi_lt (Real.rpow_pos_of_pos ht0 _)
      _ = t := hmul
  have hM0_le_N : M₀ ≤ N := Nat.le_floor (hM0_lt.trans h4_lt_sqrt).le
  have htri := norm_sum_Icc_split (by omega : 1 ≤ M₀ + 1) hM0_le_N (zterm t)
  have hpre : 2 * ‖∑ n ∈ Finset.Icc 1 M₀, zterm t n‖ ≤ 8 * t ^ ((1 : ℝ) / 6) := by
    have h1 := norm_dirichlet_prefix_le M₀ t
    have h2 : Real.sqrt (M₀ : ℝ) ≤ 2 * t ^ ((1 : ℝ) / 6) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow,
        ← Real.rpow_natCast (t ^ ((1 : ℝ) / 6)), ← Real.rpow_mul ht0.le]; norm_num; linarith
    linarith
  have htail := weyl_tail_bound ht (N - M₀) M₀ rfl hM0_le_N hM0_ge
  have hN_le : (N : ℝ) ≤ (2 / 5 : ℝ) * Real.sqrt t := floor_sqrt_le ht0
  have hsqrt_t : (100 : ℝ) ≤ Real.sqrt t := (Real.le_sqrt (by norm_num) ht0.le).2 (by linarith)
  have hrat_le : ((N + 1 : ℕ) : ℝ) / ((M₀ + 1 : ℕ) : ℝ) ≤ t ^ ((1 : ℝ) / 6) / 9 := by
    have hnum : 9 * ((N + 1 : ℕ) : ℝ) ≤ 4 * Real.sqrt t := by push_cast; linarith
    have hsq_split : Real.sqrt t = t ^ ((1 : ℝ) / 3) * t ^ ((1 : ℝ) / 6) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht0]; norm_num
    have hden : 4 * Real.sqrt t ≤ ((M₀ + 1 : ℕ) : ℝ) * t ^ ((1 : ℝ) / 6) := by
      rw [hsq_split, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hM0_ge (Real.rpow_nonneg ht0.le _)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hlog9 : (2.197 : ℝ) ≤ Real.log 9 := by
    rw [show (9 : ℝ) = (9 / 2) * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_nine_div_two_gt, Real.log_two_gt_d9]
  have hlog_num : Real.log (((N + 1 : ℕ) : ℝ) / ((M₀ + 1 : ℕ) : ℝ)) ≤
      (1 / 6 : ℝ) * Real.log t - 2.197 := by
    have h1 := Real.log_le_log (by positivity) hrat_le
    rw [Real.log_div (Real.rpow_pos_of_pos ht0 _).ne' (by norm_num), Real.log_rpow ht0] at h1
    linarith
  have hlog_den : (398 / 2199 : ℝ) ≤ Real.log (1199 / 1000) := by
    have h1 := two_mul_le_log_div (u := 199 / 2199) (by norm_num) (by norm_num)
    rw [show (1 + (199 / 2199 : ℝ)) / (1 - 199 / 2199) = 1199 / 1000 by norm_num] at h1
    linarith
  have hlog_num0 : 0 ≤ (1 / 6 : ℝ) * Real.log t - 2.197 := by
    linarith [log_ten_pow_nine_bounds.1.trans (Real.log_le_log (by norm_num) ht)]
  have hquot : Real.log (((N + 1 : ℕ) : ℝ) / ((M₀ + 1 : ℕ) : ℝ)) / Real.log (1199 / 1000) + 1 ≤
      ((1 / 6 : ℝ) * Real.log t - 2.197) / (398 / 2199) + 1 := by
    linarith [div_le_div₀ hlog_num0 hlog_num (by norm_num) hlog_den]
  have htail2 : ‖∑ n ∈ Finset.Icc (M₀ + 1) N, zterm t n‖ ≤
      ((382 / 1000 : ℝ) * t ^ ((1 : ℝ) / 6) + 36 / 10) *
        (((1 / 6 : ℝ) * Real.log t - 2.197) / (398 / 2199) + 1) :=
    htail.trans (mul_le_mul_of_nonneg_left hquot (by positivity))
  have hafe' : ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤
      2 * ‖∑ n ∈ Finset.Icc 1 N, zterm t n‖ + 1 / 2 := hafe
  linarith [final_algebra_range3 ht]

end Hiary
