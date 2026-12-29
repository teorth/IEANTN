/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant, Joshua Pinckard
-/
import Curve
import Rates
import IEANTN.Nodes.BKLNW.v1.Conclusions

/-!
# From the ψ estimate to the θ estimate

The estimate for `a₂ 40` and the transfer via Corollary 5.1 are adapted from
Joshua Pinckard's `Solutions/FKS2Cor23Mid.v1/Solution.lean`, using BKLNW.v1 here.
-/

namespace Mid22
open Real IEANTN

private lemma f_le_58 {z : ℝ} (hz : 1 ≤ z) (hn : ⌊log z / log 2⌋₊ ≤ 58) :
    BKLNW.v1.f z ≤ 58 := by
  unfold BKLNW.v1.f
  calc
    _ ≤ ∑ _k ∈ Finset.Icc 3 ⌊log z / log 2⌋₊, (1 : ℝ) := by
      refine Finset.sum_le_sum fun k hk => rpow_le_one_of_one_le_of_nonpos hz ?_
      have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      exact sub_nonpos.mpr (one_div_le_one_div_of_le (by norm_num) hk3)
    _ ≤ 58 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
      exact_mod_cast show ⌊log z / log 2⌋₊ + 1 - 3 ≤ 58 by omega

private lemma a₂_le_60 : BKLNW.v1.a₂ 40 ≤ 60 := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hn : ⌊(40 : ℝ) / log 2⌋₊ < 58 := by
    rw [Nat.floor_lt (by positivity), div_lt_iff₀ h2]
    push_cast
    linarith [log_two_gt_d9]
  unfold BKLNW.v1.a₂
  refine (mul_le_mul_of_nonneg_left (max_le (f_le_58 (one_le_exp (by norm_num)) ?_)
    (f_le_58 (one_le_pow₀ (by norm_num)) ?_)) (by norm_num)).trans (by norm_num)
  · rw [log_exp]; exact hn.le
  · rw [log_pow, mul_div_cancel_right₀ _ h2.ne', Nat.floor_natCast]
    exact hn

private lemma theta_le_psi_gap (hgap : BKLNW.v1.corollary_5_1) {x : ℝ} (hx : exp 40 ≤ x) :
    Eθ x ≤ Eψ x + (1 + 1.93378e-8) * exp (-log x / 2) + 60 * exp (-2 * log x / 3) := by
  have hx0 := (exp_pos 40).trans_le hx
  have h40 : (40 : ℝ) ≤ 38 * log 10 := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 2) (by norm_num : (2 : ℝ) ^ 2 ≤ 10)
    rw [log_pow] at h
    push_cast at h
    linarith [log_two_gt_d9]
  have htri := abs_sub_le (Chebyshev.theta x) (Chebyshev.psi x) x
  rw [abs_sub_comm (Chebyshev.theta x) (Chebyshev.psi x),
    abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)), add_comm] at htri
  have hdiff := (hgap 40 (by norm_num) h40 x hx).le.trans
    (add_le_add_right (mul_le_mul_of_nonneg_right a₂_le_60 (rpow_nonneg hx0.le _)) _)
  have hdiv (r : ℝ) : x ^ r / x = exp (log x * r - log x) := by
    rw [rpow_def_of_pos hx0, exp_sub, exp_log hx0]
  unfold Eθ Eψ
  refine (div_le_div_of_nonneg_right (htri.trans (add_le_add (le_refl _) hdiff)) hx0.le).trans_eq ?_
  rw [← add_assoc, add_div, add_div, mul_div_assoc, mul_div_assoc, hdiv, hdiv]
  ring_nf

lemma theta (hgap : BKLNW.v1.corollary_5_1) (htable : BKLNW.v1.table8_psi_bound_above)
    (hpsi : ∀ x ∈ Set.Icc (exp 1000) (exp 20000),
      Eψ x ≤ (if log x ≤ 4000 then 113.91 else 121.0565) * F (log x))
    {x : ℝ} (hx : exp 40 ≤ x) (hu : x ≤ exp 20000) : Eθ x ≤ C (log x) * F (log x) := by
  have hx0 := (exp_pos 40).trans_le hx
  refine (theta_le_psi_gap hgap hx).trans (le_trans ?_ (rates ((le_log_iff_exp_le hx0).mpr hx)))
  gcongr
  by_cases h : log x ≤ 1000
  · rw [ite_eq_left h]
    have hrow : (40, 1.93378e-8) ∈ BKLNW.v1.table8 := by simp [BKLNW.v1.table8]
    apply (div_le_iff₀ hx0).mpr
    exact htable _ hrow x (by simpa using hx) (hu.trans (exp_le_exp.mpr (by norm_num)))
  · rw [ite_eq_right h]
    exact hpsi x ⟨(le_log_iff_exp_le hx0).mp (le_of_not_ge h), hu⟩

end Mid22
