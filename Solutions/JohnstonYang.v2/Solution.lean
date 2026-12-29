/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import JYSmallTheta
import JYSmallBound
import JYSmallPi
import JYMid
import JYLargeTheta
import JYTransfer

/-!
# Johnston and Yang, Theorem 1.4, with the corrected thresholds

Direct checks run up to 599 and 2657 respectively. From there Büthe's bounds
reach exp 40, where we switch to the Vinogradov bound for ψ and partial summation.
-/

open JY Real IEANTN

private lemma exp_above (n : ℕ) : (2.718 : ℝ) ^ n ≤ exp n := by
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.718)
    (show 2.718 ≤ exp 1 by linarith [exp_one_gt_d9]) n
  rwa [← exp_nat_mul, mul_one] at h

private lemma exp_below (n : ℕ) : exp n ≤ (2.719 : ℝ) ^ n := by
  have h := pow_le_pow_left₀ (exp_pos 1).le
    (show exp 1 ≤ 2.719 by linarith [exp_one_lt_d9]) n
  rwa [← exp_nat_mul, mul_one] at h

theorem JohnstonYang.v2.challenge_theorem_1_4_theta
    (hp : JohnstonYang.v1.theorem_1_4_psi) (hr : PlattTrudgian.v1.rh_up_to_exact)
    (ht : Buthe2016.v1.theorem_2_theta) (hb : BKLNW.v1.corollary_5_1) :
    JohnstonYang.v2.theorem_1_4_theta := by
  intro x hx
  rcases le_or_gt (exp 40) x with h | h
  · exact large_theta hp hb h
  rcases lt_or_ge 599 x with h' | h'
  · exact mid_theta hr ht h' h.le
  have hx0 : 0 < x := by linarith
  have l : 4 ≤ log x := by
    rw [le_log_iff_exp_le hx0]
    have := exp_below 4
    norm_num at this
    linarith
  have u : log x ≤ 7 := by
    rw [log_le_iff_le_exp hx0]
    have := exp_above 7
    norm_num at this
    linarith
  exact ((div_le_iff₀ hx0).mpr (small_theta hx h')).trans (theta_factor l u)

theorem JohnstonYang.v2.challenge_theorem_1_4_pi
    (hr : PlattTrudgian.v1.rh_up_to_exact) (ht : Buthe2016.v1.theorem_2_theta)
    (hp : Buthe2016.v1.theorem_2_li_minus_pi) (hθ : JohnstonYang.v2.theorem_1_4_theta) :
    JohnstonYang.v2.theorem_1_4_pi := by
  intro x hx
  change _ ≤ 0.028 * x * log x ^ (0.801 : ℝ) * weight (log x)
  rw [show 0.028 * x * log x ^ (0.801 : ℝ) * weight (log x) = 0.028 * scale x by unfold scale; ring]
  rcases le_or_gt (exp 40) x with h | h
  · exact large_pi hr ht hp hθ h
  rcases lt_or_ge 2657 x with h' | h'
  · exact mid_pi hr hp h' (h.le.trans (exp_le_exp.mpr (by norm_num)))
  have hx0 : 0 < x := by linarith
  have l : 4.25 ≤ log x := by
    have : 17 ≤ log (x ^ 4) := by
      rw [le_log_iff_exp_le (by positivity)]
      have hb := exp_below 17
      simp only [Nat.cast_ofNat] at hb
      exact hb.trans ((show (2.719 : ℝ) ^ 17 ≤ 71 ^ 4 by norm_num).trans
        (pow_le_pow_left₀ (by norm_num) hx 4))
    rw [log_pow] at this
    norm_num at this
    linarith
  have u : log x ≤ 8 := by
    rw [log_le_iff_le_exp hx0]
    have := exp_above 8
    norm_num at this
    linarith
  exact (small_pi hx h').trans ((mul_le_mul_of_nonneg_right (pi_factor l u) hx0.le).trans_eq
    (by unfold scale; ring))
