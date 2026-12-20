/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Support
import IEANTN.Bridges.FKS.ThresholdTwo

/-!
# Corollary 14

`Eθ` obeys the classical bound with `A = 121.0961`, `B = 3/2`, `C = 2`, `R = 5.5666305`, for all
`x ≥ 2`.

Rather than applying Proposition 13, move the cutoff to `exp 50`. Below it, the
right hand side is still at least one. Above it, Mathlib's elementary bound on
`ψ - θ` fits in the difference between `121.096` and `121.0961`.
-/

namespace FKS2Sol

open Real IEANTN IEANTN.Bridges.FKS

/-- From `exp 50` on, the extra `0.0001` in Corollary 14 absorbs `2 √x log x / x`. -/
private lemma theta_tail (h : FKS.v1.psi_classical_bound) {x : ℝ} (hx : exp 50 ≤ x) :
    Eθ x ≤ admissibleBound 121.0961 (3 / 2) 2 5.5666305 x := by
  have hx0 := (exp_pos _).trans_le hx
  have hx1 : 1 ≤ x := (one_le_exp (by norm_num : (0 : ℝ) ≤ 50)).trans hx
  have ht : 50 ≤ log x := (le_log_iff_exp_le hx0).mpr hx
  let u := log x / 5.5666305
  have hu_log : u * 5.5666305 = log x := div_mul_cancel₀ _ (by norm_num)
  have hu : 1 ≤ u := by linarith
  have hpow : 2 * log x ≤ 12 * u ^ ((3 : ℝ) / 2) := by
    have hp := rpow_le_rpow_of_exponent_le hu (by norm_num : (1 : ℝ) ≤ 3 / 2)
    rw [rpow_one] at hp
    linarith
  have hs : 2 * √u ≤ log x / 6 := by
    rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 2), sqrt_le_iff]
    constructor <;> linarith only [ht, hu_log, sq_nonneg (log x - 50)]
  have he : exp (-(log x / 2)) ≤ 1 / 2.7 ^ 16 * exp (-2 * √u) := by
    calc
      exp (-(log x / 2)) ≤ exp (-16 + -2 * √u) := exp_le_exp.mpr (by linarith)
      _ = 1 / exp 1 ^ 16 * exp (-2 * √u) := by
        rw [exp_add, exp_neg, one_div, ← exp_nat_mul]; norm_num
      _ ≤ _ := by gcongr; linarith [exp_one_gt_d9]
  calc
    Eθ x ≤ Eψ x + 2 * √x * log x / x := by
      unfold Eθ Eψ
      rw [← add_div, div_le_div_iff_of_pos_right hx0]
      have htri := abs_sub_le (Chebyshev.theta x) (Chebyshev.psi x) x
      rw [abs_of_nonpos (sub_nonpos.mpr (Chebyshev.theta_le_psi x))] at htri
      linarith [Chebyshev.psi_sub_theta_le hx1]
    _ = Eψ x + 2 * log x * exp (-(log x / 2)) := by
      rw [exp_neg, ← log_sqrt hx0.le, exp_log (sqrt_pos.mpr hx0)]
      congr 1
      field_simp
      rw [sq_sqrt hx0.le]
    _ ≤ admissibleBound 121.096 (3 / 2) 2 5.5666305 x +
        12 * u ^ ((3 : ℝ) / 2) * (1 / 2.7 ^ 16 * exp (-2 * √u)) := by
      gcongr
      exact h x ((exp_le_exp.mpr (by norm_num : (30 : ℝ) ≤ 50)).trans hx)
    _ ≤ _ := by
      unfold admissibleBound
      rw [← sqrt_eq_rpow]
      have hpos : 0 ≤ u ^ ((3 : ℝ) / 2) * exp (-2 * √u) := by positivity
      have hnum : (12 : ℝ) * (1 / 2.7 ^ 16) ≤ 0.0001 := by norm_num
      unfold u at hpos ⊢
      linarith only [mul_le_mul_of_nonneg_right hnum hpos]

/-- Past the range of `two_le_admissibleBound`, `5 ≤ log x / R ≤ 9` still
leaves the classical bound above one. -/
private lemma one_le_bound {x : ℝ} (hx : 2 ≤ x) (hx50 : x ≤ exp 50) :
    1 ≤ admissibleBound 121.096 (3 / 2) 2 5.5666305 x := by
  rcases le_or_gt x (exp 30) with hx30 | hx30
  · exact (by norm_num : (1 : ℝ) ≤ 2).trans (two_le_admissibleBound hx hx30)
  have hx0 : 0 < x := by linarith
  let u := log x / 5.5666305
  have hu : 5 ≤ u := by
    unfold u
    rw [le_div_iff₀ (by norm_num)]
    linarith [(le_log_iff_exp_le hx0).mpr hx30.le]
  have hs : √u ≤ 3 := by
    rw [sqrt_le_iff]
    unfold u
    refine ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ (by norm_num)]
    linarith [(log_le_iff_le_exp hx0).mpr hx50]
  have hpow : 10 ≤ u ^ ((3 : ℝ) / 2) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, rpow_add (by linarith : 0 < u),
      rpow_one, ← sqrt_eq_rpow]
    have : 2 ≤ √u := by rw [le_sqrt (by norm_num) (by linarith)]; linarith
    nlinarith
  have he : exp 6 ≤ 3 ^ 6 := by
    simpa using (show exp (↑(6 : ℕ) * 1) ≤ 3 ^ 6 by
      rw [exp_nat_mul]; gcongr; exact exp_one_lt_three.le)
  unfold admissibleBound
  rw [← sqrt_eq_rpow]
  change 1 ≤ 121.096 * u ^ ((3 : ℝ) / 2) * exp (-2 * √u)
  calc
    (1 : ℝ) ≤ 121.096 * 10 * (1 / 3 ^ 6) := by norm_num
    _ ≤ 121.096 * u ^ ((3 : ℝ) / 2) * exp (-6) := by
      rw [exp_neg, one_div]
      gcongr
    _ ≤ _ := by gcongr; linarith

/-- **Corollary 14** from the FKS bound on `ψ` alone. -/
theorem corollary_14 (hpsi : FKS.v1.psi_classical_bound) : FKS2.v1.corollary_14 := by
  intro x hx
  rcases le_or_gt x (exp 50) with hx50 | hx50
  · have hx0 : 0 < x := by linarith
    have hθ : Eθ x ≤ 1 := by
      have hlog : log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
        linarith [log_two_lt_d9]
      have hle := (Chebyshev.theta_le_log4_mul_x hx0.le).trans
        (mul_le_mul_of_nonneg_right hlog hx0.le)
      unfold Eθ
      rw [div_le_iff₀ hx0, abs_le]
      constructor <;> linarith [Chebyshev.theta_nonneg x]
    exact (hθ.trans (one_le_bound hx hx50)).trans
      (admissibleBound_mono_A (by norm_num) (by linarith) (by norm_num))
  · exact theta_tail hpsi hx50.le

end FKS2Sol
