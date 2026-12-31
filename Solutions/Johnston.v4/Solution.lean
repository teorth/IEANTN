/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Initial
import MainTerm
import Height
import Range
import Strict
import Transfer
import PiMid
import PiCells
import PiTransfer
import IEANTN.Nodes.ButheTheorem2RiemannPi.v1.Conclusions
import IEANTN.Nodes.Johnston.v4.Conclusions
import IEANTN.Nodes.ButheTheorem2.v1.Conclusions
import IEANTN.Nodes.Buthe.v4.Conclusions
import IEANTN.Nodes.RosserSchoenfeld1962.v4.Conclusions

/-!
# Johnston's Theorem 3.2

Chirre and Helfgott give a saving of `0.424 log x` in the main term.
The height costs at most `3.2 * 0.065 log x`. This leaves room to
subtract the prime powers and still pay for partial summation.
-/

namespace Johnston.v4
open IEANTN Real

private lemma large_log {x : ℝ} (hx : 10 ^ (19 : ℕ) ≤ x) : 43 ≤ log x := by
  rw [← Real.exp_le_exp, Real.exp_log (by linarith)]
  rw [show (43 : ℝ) = (43 : ℕ) * (1 : ℝ) by norm_num, exp_nat_mul]
  exact le_trans (b := (2.719 : ℝ) ^ 43) (by gcongr; linarith [Real.exp_one_lt_d9]) (by linarith)

private lemma mid_log {x : ℝ} (hx : 1427 ≤ x) : 7.1 ≤ log x := by
  rw [← Real.exp_le_exp, Real.exp_log (by linarith)]
  rw [show (7.1 : ℝ) = (7 : ℕ) * (1 : ℝ) + 0.1 by norm_num, exp_add, exp_nat_mul]
  apply le_trans (b := (2.719 : ℝ) ^ 7 * 1.2) _ (by linarith)
  have h : exp 0.1 ≤ 1.2 := by
    have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-0.1)) (exp_pos 0.1).le
    rw [exp_neg, inv_mul_cancel₀ (exp_pos _).ne'] at this
    linarith
  gcongr
  linarith [Real.exp_one_lt_d9]

private lemma mid_bound {x : ℝ} (hx : 1427 ≤ x) :
    1.94 * √x < √x * log x ^ 2 / (8 * π) := by
  rw [lt_div_iff₀ (by positivity), mul_comm (1.94 : ℝ), mul_assoc]
  have hx' : 0 < x := by linarith
  exact mul_lt_mul_of_pos_left (by nlinarith [mid_log hx, pi_lt_d4]) (by positivity)

private lemma big_psi (h : CH2.v1.corollary_1_2_psi) {T x : ℝ}
    (hr : RiemannHypothesisUpTo T) (hx : 10 ^ (19 : ℕ) ≤ x) (hw : Johnston.v1.withinRange T x) :
    |Chebyshev.psi x - x| ≤ √x * (log x ^ 2 / (8 * π) - 0.216 * log x) := by
  have hl := large_log hx
  obtain ⟨H, hH, hr', hu, hv⟩ := height hx hl hr hw
  refine (ch2_estimate h hH hr' hl (by linarith) hu).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hv (sqrt_nonneg x)]

private lemma big_theta (h : CH2.v1.corollary_1_2_psi)
    (hp : RosserSchoenfeld1962.v4.equation_3_36) {T x : ℝ}
    (hr : RiemannHypothesisUpTo T) (hx : 10 ^ (19 : ℕ) ≤ x) (hw : Johnston.v1.withinRange T x) :
    |Chebyshev.theta x - x| ≤ √x * (log x ^ 2 / (8 * π) - 0.17 * log x) := by
  have h1 := abs_le.mp (big_psi h hr hx hw)
  have h2 := mul_le_mul_of_nonneg_left (large_log hx) (sqrt_nonneg x)
  apply abs_le.mpr
  constructor <;> linarith [sqrt_nonneg x, hp x (by linarith), Chebyshev.theta_le_psi x]

private lemma strict {x c : ℝ} (hx : 1 < x) (hc : 0 < c) :
    √x * (log x ^ 2 / (8 * π) - c * log x) < √x * log x ^ 2 / (8 * π) := by
  rw [mul_sub, ← mul_div_assoc]
  have := log_pos hx
  have hx' : 0 < x := by linarith
  linarith [show 0 < √x * (c * log x) by positivity]

private lemma narrow {x : ℝ} (hx : 1 < x) :
    √x * log x ^ 2 / (8 * 3.1416) < √x * log x ^ 2 / (8 * π) := by
  have hx' : 0 < x := by linarith
  have := log_pos hx
  exact div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith [pi_lt_d4])

theorem challenge_theorem_3_2_psi
    (buthetheorem2_v1_theorem_2_psi : ButheTheorem2.v1.theorem_2_psi)
    (ch2_v1_corollary_1_2_psi : CH2.v1.corollary_1_2_psi) :
    Johnston.v4.theorem_3_2_psi := by
  intro T hr x hx hw
  rcases lt_or_ge x 5000 with hu | h
  · exact (psi_initial hx hu).trans_lt (narrow (by linarith))
  rcases le_or_gt x (10 ^ (19 : ℕ)) with hu | hu
  · rw [abs_sub_comm]
    exact (buthetheorem2_v1_theorem_2_psi x (by linarith) hu).trans_lt
      (lt_of_le_of_lt (by gcongr; norm_num) (mid_bound (by linarith : 1427 ≤ x)))
  exact (big_psi ch2_v1_corollary_1_2_psi hr hu.le hw).trans_lt (strict (by linarith) (by norm_num))

theorem challenge_theorem_3_2_theta
    (buthetheorem2_v1_theorem_2_psi : ButheTheorem2.v1.theorem_2_psi)
    (ch2_v1_corollary_1_2_psi : CH2.v1.corollary_1_2_psi)
    (buthe_v4_theorem_2_theta : Buthe.v4.theorem_2_theta)
    (rosserschoenfeld1962_v4_equation_3_36 : RosserSchoenfeld1962.v4.equation_3_36) :
    Johnston.v4.theorem_3_2_theta := by
  intro T hr x hx hw
  rcases le_or_gt x 1427 with hu | h
  · exact (theta_initial hx hu).trans_lt (narrow (by linarith))
  rcases le_or_gt x (10 ^ (19 : ℕ)) with hu | hu
  · refine lt_of_le_of_lt (abs_le.mpr ?_) (mid_bound h.le)
    have h1 := abs_le.mp (buthetheorem2_v1_theorem_2_psi x (by linarith) hu)
    constructor <;> linarith [buthe_v4_theorem_2_theta x h hu, Chebyshev.theta_le_psi x, sqrt_nonneg x]
  exact (big_theta ch2_v1_corollary_1_2_psi rosserschoenfeld1962_v4_equation_3_36 hr hu.le hw).trans_lt
    (strict (by linarith) (by norm_num))

theorem challenge_theorem_3_2_li_minus_riemann_pi
    (buthetheorem2_v1_theorem_2_psi : ButheTheorem2.v1.theorem_2_psi)
    (ch2_v1_corollary_1_2_psi : CH2.v1.corollary_1_2_psi) :
    Johnston.v4.theorem_3_2_li_minus_riemann_pi := by
  intro T hr x hx hw
  rcases le_or_gt x 3000 with hu | h
  · exact interval x hx hu
  have hl := mid_log (by linarith : 1427 ≤ x)
  have hx' : 0 < x := by linarith
  refine lt_of_le_of_lt (Buthe2016Repair.v1.transfer h.le ?_) ?_
  · intro t ht
    have h0 : 0 < t := by linarith [ht.1]
    have hl' := mid_log (by linarith [ht.1] : 1427 ≤ t)
    rcases le_or_gt t (10 ^ (19 : ℕ)) with hu | hu
    · refine (buthetheorem2_v1_theorem_2_psi t (by linarith [ht.1]) hu).trans ?_
      rw [le_div_iff₀ (by positivity), mul_comm (0.94 : ℝ), mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith [pi_lt_d4]) (sqrt_nonneg t)
    rw [abs_sub_comm]
    refine (big_psi ch2_v1_corollary_1_2_psi hr hu.le (mono (by linarith) ht.2 hw)).trans ?_
    rw [mul_assoc, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg t)
    field_simp
    linarith [pi_gt_three]
  · apply div_lt_div_of_pos_right _ (by positivity)
    have hd : 0 < 6 / (log x - 2) := div_pos (by norm_num) (by linarith)
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

theorem challenge_theorem_3_2_li_minus_pi
    (buthetheorem2_v1_theorem_2_psi : ButheTheorem2.v1.theorem_2_psi)
    (ch2_v1_corollary_1_2_psi : CH2.v1.corollary_1_2_psi)
    (buthe_v4_theorem_2_theta : Buthe.v4.theorem_2_theta)
    (rosserschoenfeld1962_v4_equation_3_36 : RosserSchoenfeld1962.v4.equation_3_36)
    (buthetheorem2pi_v1_theorem_2_li_minus_pi : ButheTheorem2Pi.v1.theorem_2_li_minus_pi)
    (buthetheorem2riemannpi_v1_theorem_2_li_minus_riemann_pi :
      ButheTheorem2RiemannPi.v1.theorem_2_li_minus_riemann_pi) :
    Johnston.v4.theorem_3_2_li_minus_pi := by
  intro T hr x hx hw
  have hpi := buthetheorem2pi_v1_theorem_2_li_minus_pi
  have hs := buthetheorem2riemannpi_v1_theorem_2_li_minus_riemann_pi
  rcases le_or_gt x (10 ^ (19 : ℕ)) with hu | hu
  · apply abs_lt.mpr
    constructor
    · rw [neg_lt, neg_sub]
      rcases le_or_gt x 5000 with h | h
      · exact pi_cells hx h
      exact (pi_mid hpi h.le hu).1
    · have h := challenge_theorem_3_2_li_minus_riemann_pi buthetheorem2_v1_theorem_2_psi
        ch2_v1_corollary_1_2_psi T hr x (by linarith) hw
      exact lt_of_le_of_lt (sub_le_sub (pi_le_star (by linarith : 2 ≤ x)) le_rfl) (abs_lt.mp h).2
  set b := (10 : ℝ) ^ (19 : ℕ) with heq
  have hb : 5000 ≤ b := by rw [heq]; norm_num
  have hp : 0 < b := by linarith
  refine pi_transfer hu.le ?_ ?_ ?_
  · have hl := large_log (x := b) heq.ge
    have h0 : 0 < log b := by linarith
    have h1 := (pi_mid hpi hb heq.le).2
    have h2 := (abs_lt.mp (hs b (by linarith) heq.le)).1
    have h3 : 3 * √b / log b ≤ 0.08 * √b := by
      rw [div_le_iff₀ h0]
      rw [mul_comm (0.08 : ℝ), mul_assoc, mul_comm (3 : ℝ)]
      exact mul_le_mul_of_nonneg_left ((show (3 : ℝ) ≤ 0.08 * 43 by norm_num).trans
        (mul_le_mul_of_nonneg_left hl (by norm_num))) (sqrt_nonneg b)
    have h4 := div_le_div_of_nonneg_right (show √b ≤ 3 * √b by linarith [sqrt_nonneg b]) h0.le
    rw [← heq]
    apply abs_le.mpr
    constructor
    · rw [neg_le, neg_sub]; exact h1.trans h3
    · apply le_trans (sub_le_sub (pi_le_star (by linarith : 2 ≤ b)) le_rfl)
      rw [← neg_sub]
      exact (neg_le.mp h2.le).trans (h4.trans h3)
  · have h1 := abs_le.mp (buthetheorem2_v1_theorem_2_psi b (by linarith) heq.le)
    rw [← heq]
    apply abs_le.mpr
    constructor
    · rw [neg_le, neg_sub]; exact (buthe_v4_theorem_2_theta b (by linarith) heq.le).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (sqrt_nonneg b))
    · apply le_trans (sub_le_sub (Chebyshev.theta_le_psi b) le_rfl)
      rw [← neg_sub]
      exact (neg_le.mp h1.1).trans (mul_le_mul_of_nonneg_right (by norm_num) (sqrt_nonneg b))
  · intro t ht
    exact big_theta ch2_v1_corollary_1_2_psi rosserschoenfeld1962_v4_equation_3_36 hr ht.1
      (mono (by linarith [ht.1]) ht.2 hw)

end Johnston.v4
