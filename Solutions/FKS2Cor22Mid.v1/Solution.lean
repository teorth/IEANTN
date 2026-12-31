/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.FKSNumerics.v2.Conclusions
import IEANTN.Nodes.FKS2Cor22Mid.v1.Conclusions
import Small
import Transfer
import Theta

/-!
# Table 6, row 1 below exp 20000

At exp 40 switch from the second row to partial summation. The cost of the
integral and boundary together drops to at most 192 / log x times F(log x)
by log x = 4000, just before the larger coefficient for ψ takes over.
-/

open IEANTN Real Mid22

private lemma normalize_row_one {x : ℝ} (hx : 2 ≤ x) :
    121.107 * F (log x) ≤ margin 0 * admissibleBound 9.2211 (3 / 2) 0.84768363 1 x := by
  have ht := log_pos (show 1 < x by linarith)
  have hr : (0 : ℝ) < 5.5666305 := by norm_num
  have hr' := sqrt_pos.mpr hr
  have ha : (121.107 : ℝ) ≤ 9.2211 * 5.5666305 ^ ((3 : ℝ) / 2) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, rpow_add hr, rpow_one, ← sqrt_eq_rpow]
    nlinarith [sq_sqrt hr.le]
  have hb : (0.84768363 : ℝ) * √5.5666305 ≤ 2 := by nlinarith [sq_sqrt hr.le]
  unfold F admissibleBound
  rw [show margin 0 = 1 by simp [margin], one_mul, div_one, ← sqrt_eq_rpow,
    div_rpow ht.le hr.le, sqrt_div ht.le, ← mul_assoc]
  apply mul_le_mul _ _ (exp_pos _).le (by positivity)
  · rw [← mul_div_assoc, mul_comm (121.107 : ℝ), mul_div_assoc, mul_comm (log x ^ _)]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr ha) (by positivity)
  · apply exp_le_exp.mpr
    rw [← mul_div_assoc, div_le_iff₀ hr']
    nlinarith [mul_le_mul_of_nonneg_right hb (sqrt_nonneg (log x))]

theorem FKS2Cor22Mid.v1.challenge_corollary_22_mid_range
    (fksnumerics_v2_psi_two_ranges : FKSNumerics.v2.psi_two_ranges)
    (bklnw_v1_corollary_5_1 : BKLNW.v1.corollary_5_1)
    (bklnw_v1_table8_psi_bound_above : BKLNW.v1.table8_psi_bound_above)
    (fks2numerics_v1_table6_row2_floor : FKS2Numerics.v1.table6_row2_floor)
    (fks2numerics_v1_corollary_23_mid_range : FKS2Numerics.v1.corollary_23_mid_range) :
    FKS2Cor22Mid.v1.corollary_22_mid_range := by
  intro x hx
  have hrow := fks2numerics_v1_corollary_23_mid_range
  have hfloor := fks2numerics_v1_table6_row2_floor
  have htable := bklnw_v1_table8_psi_bound_above
  have hgap := bklnw_v1_corollary_5_1
  have hψ := fksnumerics_v2_psi_two_ranges
  refine le_trans ?_ (normalize_row_one hx.1)
  rcases le_total x (exp 40) with h | h
  · exact (small hfloor hrow hx.1 h).trans (target_small hx.1 h)
  refine transfer h hx.2 ?_ (small hfloor hrow (by linarith [add_one_le_exp (40 : ℝ)]) le_rfl) F40
  intro y hy
  refine Mid22.theta hgap htable ?_ hy.1 (hy.2.trans hx.2)
  intro z hz
  simpa only [margin, pow_zero, one_mul, admissibleBound, F, sqrt_eq_rpow, mul_assoc] using hψ z hz
