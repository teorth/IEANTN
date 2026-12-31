/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Bridges.FKS.ClassicalToAllX
import IEANTN.Bridges.Platt.P2017ToP2015
import IEANTN.Nodes.Buthe2016.v1.Conclusions
import IEANTN.Nodes.FKS.v4.Conclusions
import IEANTN.Nodes.FKSNumerics.v1.Conclusions
import IEANTN.Nodes.PlattTrudgian.v1.Conclusions

/-!
# FKS via a single row of Büthe's Table 2

As in Marcos Adriano's `FKS.v3`, we splice at `log x = 2100` and `200000`.
Below `2100` we need just two lower bounds on the classical envelope,
besides the one already proved in `ThresholdTwo`. In the variable
`s = √(log x / R)` the envelope is decreasing from `3/2` onwards. The
argument with `exp t ≥ 1 + t` adapts Robert Sneiderman's `tail_bound` in
`IEANTN.Bridges.PlattTrudgian2021.FromFKS`, in the opposite direction.
-/

open IEANTN IEANTN.Bridges.FKS Real

namespace FKS.v4

/-- Round `2s` up to `n` and evaluate the decreasing envelope there. -/
private lemma envelope {x : ℝ} (n : ℕ) (hl : 30 ≤ log x)
    (hu : log x ≤ 5.5666305 * ((n : ℝ) / 2) ^ 2) :
    121.096 * ((n : ℝ) / 2) ^ 3 / 2.72 ^ n ≤ admissibleBound 121.096 (3 / 2) 2 5.5666305 x := by
  let s := (log x / 5.5666305) ^ ((1 : ℝ) / 2)
  have hp : 0 ≤ log x / 5.5666305 := div_nonneg (by linarith) (by norm_num)
  have hs : 0 ≤ s := rpow_nonneg hp _
  have hs2 : s ^ 2 = log x / 5.5666305 := by
    unfold s
    rw [← rpow_natCast, ← rpow_mul hp]
    norm_num
  have hs3 : (log x / 5.5666305) ^ ((3 : ℝ) / 2) = s ^ 3 := by
    unfold s
    rw [← rpow_natCast, ← rpow_mul hp]
    norm_num
  rw [eq_div_iff (by norm_num : (5.5666305 : ℝ) ≠ 0)] at hs2
  norm_num at hu hs2
  have hlo : 3 ≤ 2 * s := by nlinarith
  have hhi : 2 * s ≤ n := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  let t := ((n : ℝ) - 2 * s) / 3
  have ht : 0 ≤ t := by unfold t; linarith
  have h : (n : ℝ) / 2 ≤ s * exp t := by
    have he : (n : ℝ) = 3 * t + 2 * s := by unfold t; ring
    linarith [mul_le_mul_of_nonneg_right hlo ht, mul_le_mul_of_nonneg_left (add_one_le_exp t) hs]
  have he : exp (n : ℝ) ≤ 2.72 ^ n := by
    rw [← exp_one_pow]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) n
  unfold admissibleBound
  rw [hs3]
  calc
    _ ≤ 121.096 * ((n : ℝ) / 2) ^ 3 / exp n :=
      div_le_div_of_nonneg_left (by positivity) (exp_pos _) he
    _ ≤ 121.096 * (s * exp t) ^ 3 / exp n := by gcongr
    _ = 121.096 * s ^ 3 * exp (-2 * s) := by
      rw [mul_pow, ← mul_assoc, div_eq_mul_inv, ← exp_neg, mul_assoc, ← exp_nat_mul, ← exp_add]
      congr 2
      unfold t
      push_cast
      ring

private lemma initial (b : Buthe2016.v1.theorem_1_table2) (rh : PlattTrudgian.v1.rh_up_to)
    {x : ℝ} (hx : 2 ≤ x) (hu : x ≤ exp 2100) :
    Eψ x ≤ admissibleBound 121.096 (3 / 2) 2 5.5666305 x := by
  have hp : 0 < x := by linarith
  rcases le_or_gt x (exp 30) with h | h
  · exact (Eψ_le_two hx).trans (two_le_admissibleBound hx h)
  have hl := (le_log_iff_exp_le hp).mpr h.le
  rcases le_or_gt x (exp 75) with h75 | h75
  · refine (Eψ_le_two hx).trans (le_trans ?_ (envelope 8 hl ?_))
    · norm_num
    · exact ((log_le_iff_le_exp hp).mpr h75).trans (by norm_num)
  have hrh : RiemannHypothesisUpTo 2.445e12 :=
    IEANTN.Bridges.Platt.riemannHypothesisUpTo_mono (by norm_num) rh
  have hb := b (75, 2.445e12, 2.70358e-12) (by simp [Buthe2016.v1.table2]) hrh x
    (by simpa using h75.le)
  have hE : Eψ x ≤ 2.70358e-12 := (div_le_iff₀ hp).mpr (by simpa [margin] using hb)
  refine hE.trans (le_trans ?_ (envelope 39 hl ?_))
  · norm_num
  · exact ((log_le_iff_le_exp hp).mpr hu).trans (by norm_num)

theorem challenge_psi_classical_bound
    (buthe2016_v1_theorem_1_table2 : Buthe2016.v1.theorem_1_table2)
    (platttrudgian_v1_rh_up_to : PlattTrudgian.v1.rh_up_to)
    (fksnumerics_v1_psi_classical_mid_range : FKSNumerics.v1.psi_classical_mid_range)
    (fksnumerics_v1_psi_classical_above_e200000 : FKSNumerics.v1.psi_classical_above_e200000) :
    FKS.v4.psi_classical_bound := by
  intro x hx
  rcases le_or_gt x (exp 2100) with hu | hl
  · exact initial buthe2016_v1_theorem_1_table2 platttrudgian_v1_rh_up_to hx hu
  rcases le_or_gt x (exp 200000) with hu | hu
  · simpa [margin] using fksnumerics_v1_psi_classical_mid_range x ⟨hl.le, hu⟩
  have h := fksnumerics_v1_psi_classical_above_e200000 x hu.le
  simp only [margin, pow_zero, one_mul] at h
  apply h.trans
  have ht : 0 ≤ log x / 5.5666305 := div_nonneg (log_nonneg (by linarith)) (by norm_num)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num : (121.0360 : ℝ) ≤
    121.096) (rpow_nonneg ht _)) (exp_pos _).le

theorem challenge_psi_bound_all_x
    (buthe2016_v1_theorem_1_table2 : Buthe2016.v1.theorem_1_table2)
    (platttrudgian_v1_rh_up_to : PlattTrudgian.v1.rh_up_to)
    (fksnumerics_v1_psi_classical_mid_range : FKSNumerics.v1.psi_classical_mid_range)
    (fksnumerics_v1_psi_classical_above_e200000 : FKSNumerics.v1.psi_classical_above_e200000) :
    FKS.v4.psi_bound_all_x := by
  intro x hx
  have h := challenge_psi_classical_bound buthe2016_v1_theorem_1_table2 platttrudgian_v1_rh_up_to
    fksnumerics_v1_psi_classical_mid_range fksnumerics_v1_psi_classical_above_e200000 x hx.le
  exact h.trans_lt (admissibleBound_lt_all_x (by linarith))

end FKS.v4
