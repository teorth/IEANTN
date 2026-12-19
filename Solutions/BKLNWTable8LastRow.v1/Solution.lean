/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Nodes.BKLNWTable8LastRow.v1.Conclusions
import IEANTN.Nodes.FKSNumerics.v1.Conclusions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Solution: `BKLNWTable8LastRow.v1`

Derives the final row (`b = 25000`, `x ∈ [e²⁵⁰⁰⁰, e²⁶⁰⁰⁰]`) of Broadbent–Kadiri–Lumley–Ng–Wilk
Table 8 from `FKSNumerics.v1.psi_classical_mid_range`.
-/

namespace BKLNWTable8LastRowSol

open Real IEANTN

private lemma antitoneOn_cube_mul_exp_neg_two :
    AntitoneOn (fun u : ℝ ↦ u ^ 3 * exp (-2 * u)) (Set.Ici (3 / 2 : ℝ)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
  · fun_prop
  · intro u _
    exact (by fun_prop : DifferentiableAt ℝ (fun t : ℝ ↦ t ^ 3 * exp (-2 * t)) u).differentiableWithinAt
  · intro u hu
    have hu' : (3 / 2 : ℝ) ≤ u := Set.mem_Ici.mp (interior_subset hu)
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * u ^ 2) u := by
      simpa using hasDerivAt_pow 3 u
    have h2 : HasDerivAt (fun t : ℝ ↦ exp (-2 * t)) (exp (-2 * u) * (-2)) u := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_exp (-2 * u)).comp u ((hasDerivAt_id u).const_mul (-2))
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 3 * exp (-2 * t))
        (u ^ 2 * (3 - 2 * u) * exp (-2 * u)) u := by
      refine (h1.mul h2).congr_deriv ?_
      ring
    rw [hd.deriv]
    have hnonpos : 3 - 2 * u ≤ 0 := by linarith
    have hexp : 0 ≤ exp (-2 * u) := (exp_pos _).le
    have hsq : 0 ≤ u ^ 2 := sq_nonneg u
    nlinarith [mul_nonneg hsq hexp]

private lemma rpow_three_halves_eq_sqrt_cube {y : ℝ} (hy : 0 ≤ y) :
    y ^ ((3 : ℝ) / 2) = (√y) ^ 3 := by
  have h1 : y ^ ((3 : ℝ) / 2) = y ^ ((1 : ℝ) + 1 / 2) := by norm_num
  rcases eq_or_lt_of_le hy with rfl | hypos
  · simp [Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0)]
  · rw [h1, Real.rpow_add hypos, Real.rpow_one, ← Real.sqrt_eq_rpow]
    calc y * √y = (√y) ^ 2 * √y := by rw [Real.sq_sqrt hy]
      _ = (√y) ^ 3 := by ring

private lemma num_bound_67 :
    (121.096 : ℝ) * ((67 : ℝ) ^ 3 * exp (-2 * 67)) ≤ 7.57240e-50 := by
  have hexp_pos : (0 : ℝ) < exp 134 := exp_pos 134
  have hpow : (2.718 : ℝ) ^ (134 : ℕ) ≤ exp 134 := by
    have he1 : (2.718 : ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
    have hnat : exp (134 : ℝ) = exp 1 ^ (134 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hnat]
    exact pow_le_pow_left₀ (by norm_num) he1 134
  have hnum : (121.096 : ℝ) * 67 ^ 3 ≤ 7.57240e-50 * (2.718 : ℝ) ^ (134 : ℕ) := by norm_num
  have hmain : (121.096 : ℝ) * 67 ^ 3 ≤ 7.57240e-50 * exp 134 :=
    hnum.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
  have hinv : exp (-2 * (67 : ℝ)) = (exp 134)⁻¹ := by
    rw [← Real.exp_neg]; norm_num
  rw [hinv]
  have : (121.096 : ℝ) * (67 ^ 3 * (exp 134)⁻¹) = ((121.096 : ℝ) * 67 ^ 3) / exp 134 := by
    ring
  rw [this, div_le_iff₀ hexp_pos]
  exact hmain

end BKLNWTable8LastRowSol

theorem BKLNWTable8LastRow.v1.challenge_table8_last_row
    (fksnumerics_v1_psi_classical_mid_range : FKSNumerics.v1.psi_classical_mid_range) :
    BKLNWTable8LastRow.v1.table8_last_row := by
  intro x hx_lo hx_hi
  have hx_mem : x ∈ Set.Icc (Real.exp 2100) (Real.exp 200000) :=
    ⟨(Real.exp_le_exp.mpr (by norm_num)).trans hx_lo,
      hx_hi.trans (Real.exp_le_exp.mpr (by norm_num))⟩
  have hmid := fksnumerics_v1_psi_classical_mid_range x hx_mem
  simp only [IEANTN.margin, pow_zero, one_mul, IEANTN.Eψ, IEANTN.admissibleBound] at hmid
  have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos 25000) hx_lo
  have hlog : (25000 : ℝ) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 25000) hx_lo
    rwa [Real.log_exp] at this
  set y : ℝ := Real.log x / 5.5666305 with hy_def
  have hy_nonneg : 0 ≤ y := div_nonneg (by linarith) (by norm_num)
  set u : ℝ := Real.sqrt y with hu_def
  have hu_ge : (67 : ℝ) ≤ u := by
    rw [hu_def, Real.le_sqrt (by norm_num) hy_nonneg, hy_def]
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hadm_eq : (121.096 : ℝ) * y ^ ((3 : ℝ) / 2) * Real.exp (-2 * y ^ ((1 : ℝ) / 2)) =
      121.096 * (u ^ 3 * Real.exp (-2 * u)) := by
    rw [BKLNWTable8LastRowSol.rpow_three_halves_eq_sqrt_cube hy_nonneg,
      ← Real.sqrt_eq_rpow, ← hu_def]
    ring
  have hmono : u ^ 3 * Real.exp (-2 * u) ≤ (67 : ℝ) ^ 3 * Real.exp (-2 * 67) :=
    BKLNWTable8LastRowSol.antitoneOn_cube_mul_exp_neg_two
      (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by linarith)) hu_ge
  have hbound : |Chebyshev.psi x - x| / x ≤ 7.57240e-50 := by
    calc |Chebyshev.psi x - x| / x
        ≤ 121.096 * y ^ ((3 : ℝ) / 2) * Real.exp (-2 * y ^ ((1 : ℝ) / 2)) := hmid
      _ = 121.096 * (u ^ 3 * Real.exp (-2 * u)) := hadm_eq
      _ ≤ 121.096 * ((67 : ℝ) ^ 3 * Real.exp (-2 * 67)) :=
          mul_le_mul_of_nonneg_left hmono (by norm_num)
      _ ≤ 7.57240e-50 := BKLNWTable8LastRowSol.num_bound_67
  exact (div_le_iff₀ hx_pos).mp hbound
