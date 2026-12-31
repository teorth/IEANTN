/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import JYDefs

/-! Transfer the Vinogradov estimate for ψ to θ above exp 40. -/

namespace JY

open Real IEANTN

private lemma f_le {y : ℝ} (hy : 1 ≤ y) (hn : ⌊log y / log 2⌋₊ ≤ 11) :
    BKLNW.v1.f y ≤ 9 := by
  let n := ⌊log y / log 2⌋₊
  have hc : (Finset.Icc 3 n).card ≤ 9 := by
    change n ≤ 11 at hn
    rw [Nat.card_Icc]
    omega
  calc
    BKLNW.v1.f y ≤ ∑ _k ∈ Finset.Icc 3 n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : (3 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      exact rpow_le_one_of_one_le_of_nonpos hy
        (sub_nonpos.mpr (one_div_le_one_div_of_le (by norm_num) hk'))
    _ ≤ 9 := by simpa using (show ((Finset.Icc 3 n).card : ℝ) ≤ 9 by exact_mod_cast hc)

private lemma a₂_seven_le : BKLNW.v1.a₂ 7 ≤ 20 := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hn : ⌊7 / log 2⌋₊ < 11 := by
    rw [Nat.floor_lt (by positivity), div_lt_iff₀ h₂]
    push_cast
    linarith [log_two_gt_d9]
  unfold BKLNW.v1.a₂
  refine le_trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_ : _ ≤ (9 : ℝ))
    (by norm_num)) (by norm_num)
  · apply f_le (one_le_exp_iff.mpr (by norm_num))
    rw [log_exp]
    exact hn.le
  · apply f_le (one_le_pow₀ (by norm_num))
    rw [log_pow, mul_div_cancel_right₀ _ h₂.ne', Nat.floor_natCast]
    exact hn

private lemma rpow_three_tenths_lower {x : ℝ} (hx : 40 ≤ log x) (hx₀ : 0 < x) :
    22000 ≤ x ^ (0.3 : ℝ) := by
  calc
    (22000 : ℝ) ≤ 2.5 ^ (12 : ℕ) := by norm_num
    _ ≤ exp 1 ^ (12 : ℕ) := by gcongr; linarith [exp_one_gt_d9]
    _ ≤ x ^ (0.3 : ℝ) := by
      rw [← exp_nat_mul, rpow_def_of_pos hx₀, exp_le_exp]
      push_cast
      linarith

private lemma gap_le (hb : BKLNW.v1.corollary_5_1) {x : ℝ} (hx : exp 40 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 0.001 * x ^ (-0.2 : ℝ) * x := by
  have hx₁ : 1 ≤ x := (one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 40)).trans hx
  have hx₀ : 0 < x := zero_lt_one.trans_le hx₁
  have h₁₀ : 1 ≤ log 10 := (le_log_iff_exp_le (by norm_num)).mpr (by linarith [exp_one_lt_three])
  have h := hb 7 le_rfl (by linarith) x ((exp_le_exp.mpr (by norm_num)).trans hx)
  have hc := rpow_three_tenths_lower ((le_log_iff_exp_le hx₀).mpr hx) hx₀
  calc
    Chebyshev.psi x - Chebyshev.theta x ≤
        2 * x ^ ((1 : ℝ) / 2) + 20 * x ^ ((1 : ℝ) / 2) := by
      refine h.le.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) ?_)
      exact mul_le_mul a₂_seven_le (rpow_le_rpow_of_exponent_le hx₁ (by norm_num))
        (by positivity) (by norm_num)
    _ = 0.001 * 22000 * x ^ ((1 : ℝ) / 2) := by ring
    _ ≤ 0.001 * x ^ (0.3 : ℝ) * x ^ ((1 : ℝ) / 2) := by gcongr
    _ = 0.001 * x ^ (-0.2 : ℝ) * x := by
      rw [mul_assoc, ← rpow_add hx₀, mul_assoc, ← rpow_add_one hx₀.ne']
      norm_num

private lemma weight_lower {L : ℝ} (hL : 40 ≤ L) :
    exp (L * -0.2) ≤ weight L := by
  have h₁ : 1 ≤ log L := (le_log_iff_exp_le (by linarith)).mpr (by linarith [exp_one_lt_three])
  have hd : 1 ≤ log L ^ ((1 : ℝ) / 5) := one_le_rpow h₁ (by norm_num)
  have hn : L ^ ((3 : ℝ) / 5) ≤ L := rpow_le_self_of_one_le (by linarith) (by norm_num)
  unfold weight
  rw [exp_le_exp, le_div_iff₀ (zero_lt_one.trans_le hd)]
  calc
    L * -0.2 * log L ^ ((1 : ℝ) / 5) ≤ L * -0.2 * 1 :=
      mul_le_mul_of_nonpos_left hd (by linarith)
    _ ≤ -0.1853 * L ^ ((3 : ℝ) / 5) := by linarith

theorem large_theta (hp : JohnstonYang.v1.theorem_1_4_psi) (hb : BKLNW.v1.corollary_5_1)
    {x : ℝ} (hx : exp 40 ≤ x) :
    Eθ x ≤ 0.027 * log x ^ (1.801 : ℝ) * weight (log x) := by
  have hx₂₃ : 23 ≤ x := by linarith [add_one_le_exp (40 : ℝ)]
  have hx₀ : 0 < x := by linarith
  have hL : 40 ≤ log x := (le_log_iff_exp_le hx₀).mpr hx
  have hw : x ^ (-0.2 : ℝ) ≤ weight (log x) := by
    rw [rpow_def_of_pos hx₀]
    exact weight_lower hL
  have hψ : Eψ x ≤ 0.026 * log x ^ (1.801 : ℝ) * weight (log x) := hp x hx₂₃
  have hg : (Chebyshev.psi x - Chebyshev.theta x) / x ≤
      0.001 * log x ^ (1.801 : ℝ) * weight (log x) := by
    refine ((div_le_iff₀ hx₀).mpr (gap_le hb hx)).trans ?_
    exact mul_le_mul (le_mul_of_one_le_right (by norm_num)
      (one_le_rpow (by linarith) (by norm_num))) hw (by positivity) (by positivity)
  calc
    Eθ x ≤ Eψ x + (Chebyshev.psi x - Chebyshev.theta x) / x := by
      unfold Eθ Eψ
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hx₀.le
      have h := abs_sub_le (Chebyshev.theta x) (Chebyshev.psi x) x
      rw [abs_sub_comm (Chebyshev.theta x) (Chebyshev.psi x),
        abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)), add_comm] at h
      exact h
    _ ≤ _ := by linarith only [hψ, hg]

end JY
