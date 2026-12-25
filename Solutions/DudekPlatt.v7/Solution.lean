/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant (AI-assisted)
-/
import IEANTN.Nodes.DudekPlatt.v7.Conclusions
import IEANTN.Nodes.FKSNumerics.v1.Conclusions
import FksEnvelope
import Gap
import Sharpness

/-!
# Ramanujan's gap from the tail of the FKS bound on ψ

Instead of bounds tailored to a sign criterion, work in units of `x / log x ^ 8`.
This gives a decaying error after the cancellation in the difference, and allows
one polynomial comparison to treat both the endpoint and arbitrarily large `x`.
-/

open IEANTN Real

namespace Ramanujan

/-- Combine the Li comparison with a bound for the discrepancy of the prime count. -/
private lemma enclose {x a A : ℝ} (hx : exp 3156.89 ≤ x)
    (h : |primeCounting x - Li x| ≤ a * x / log x ^ 8) (ha : 100000 + a ≤ A) :
    x * series (log x) (-A) ≤ primeCounting x ∧ primeCounting x ≤ x * series (log x) A := by
  have hx0 := (exp_pos _).trans_le hx
  have h' := mul_le_mul_of_nonneg_right ha (show 0 ≤ x / log x ^ 8 by positivity)
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have h₁ := liLower hx
  have h₂ := liUpper hx
  unfold series at h₁ h₂ ⊢
  simp only [div_eq_mul_inv] at hl hu h₁ h₂ h' ⊢
  constructor <;> linarith only [hl, hu, h₁, h₂, h']

private lemma lo_nonneg {L : ℝ} (h : 3157.9 ≤ L) : 0 ≤ series L (-10515485000) := by
  have hl : 0 < L := by linarith
  have hh : (3000 : ℝ) ^ 7 ≤ L ^ 7 := by gcongr; linarith
  have hn : 0 ≤ 1 / L + -10515485000 / L ^ 8 := by
    field_simp
    linarith
  unfold series
  linarith only [hn, show 0 ≤ 1 / L ^ 2 + 2 / L ^ 3 + 6 / L ^ 4 + 24 / L ^ 5 +
    120 / L ^ 6 + 720 / L ^ 7 by positivity]

private lemma compare {x : ℝ} (h : PsiTail) (hx : exp 3157.9 ≤ x)
    (hl : 3157.9 ≤ log x) :
    let D := exp 1 * x / log x * primeCounting (x / exp 1) - primeCounting x ^ 2
    x ^ 2 * model (log x) (-31631600000) ≤ D ∧ D ≤ x ^ 2 * model (log x) 31631600000 := by
  have hx0 := (exp_pos _).trans_le hx
  have hl0 : 0 < log x := by linarith
  have hy : exp 3156.9 ≤ x / exp 1 := by
    rw [le_div_iff₀ (exp_pos _), ← exp_add, show (3156.9 : ℝ) + 1 = 3157.9 by norm_num]; exact hx
  have hx' : exp 3156.89 ≤ x := (exp_le_exp.mpr (by norm_num)).trans hx
  obtain ⟨lx, ux⟩ := enclose (A := 10515485000) hx' (fksUpper h hx) (by norm_num)
  obtain ⟨ly, uy⟩ := enclose (A := 10566617000) ((exp_le_exp.mpr (by norm_num)).trans hy) (fksLower h hy) (by norm_num)
  rw [log_div hx0.ne' (exp_pos _).ne', log_exp] at ly uy
  have hid (A B : ℝ) : x ^ 2 * (B / log x - A ^ 2) =
      exp 1 * x / log x * (x / exp 1 * B) - (x * A) ^ 2 := by field_simp
  have hg₁ := mul_le_mul_of_nonneg_left (lowerGap hl) (sq_nonneg x)
  have hg₂ := mul_le_mul_of_nonneg_left (upperGap hl) (sq_nonneg x)
  rw [hid] at hg₁ hg₂
  have hp : 0 ≤ primeCounting x := by unfold primeCounting; positivity
  have hn := mul_nonneg hx0.le (lo_nonneg hl)
  exact ⟨hg₁.trans (sub_le_sub (mul_le_mul_of_nonneg_left ly (by positivity))
    (pow_le_pow_left₀ hp ux _)), (sub_le_sub (mul_le_mul_of_nonneg_left uy (by positivity))
    (pow_le_pow_left₀ hn lx _)).trans hg₂⟩

/-- The quantitative bound requires the classical estimate only above `exp 2100`. -/
theorem gap_of_tail (h : PsiTail) : DudekPlatt.v7.ramanujan_gap := by
  intro x hx
  have hx0 := (exp_pos _).trans_le hx
  have hl := (le_log_iff_exp_le hx0).mpr hx
  have hl0 : 0 < log x := by linarith
  obtain ⟨lo, hi⟩ := compare h hx hl
  unfold model at lo hi
  rw [abs_le]
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at lo
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at hi
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    linarith only [lo]
  · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    linarith only [hi]

/-- In particular, the single classical FKS bound suffices. -/
theorem gap_of_psi (h : FKS.v3.psi_classical_bound) : DudekPlatt.v7.ramanujan_gap := by
  apply gap_of_tail
  exact fun x hx => h x ((show 2 ≤ exp 2100 by linarith [add_one_le_exp 2100]).trans hx)

/-- Strict positivity holds even at the left endpoint. -/
theorem positive_gap (h : DudekPlatt.v7.ramanujan_gap) {x : ℝ} (hx : exp 3157.9 ≤ x) :
    primeCounting x ^ 2 < exp 1 * x / log x * primeCounting (x / exp 1) := by
  have hx0 := (exp_pos _).trans_le hx
  have hl := (le_log_iff_exp_le hx0).mpr hx
  have hl0 : 0 < log x := by linarith
  have hpos : 31631600000 < log x ^ 3 + 14 * log x ^ 2 + 145 * log x := calc
    _ < (3157.9 : ℝ) ^ 3 + 14 * 3157.9 ^ 2 + 145 * 3157.9 := by norm_num
    _ ≤ _ := by gcongr
  have hp := (abs_le.mp (h x hx)).1
  by_contra! hneg
  have hnon := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hneg) (pow_nonneg hl0.le 9)) (sq_nonneg x)
  linarith only [hp, hnon, hpos]

end Ramanujan

theorem DudekPlatt.v7.challenge_ramanujan_gap
    (fksnumerics_v1_psi_classical_mid_range : FKSNumerics.v1.psi_classical_mid_range)
    (fksnumerics_v1_psi_classical_above_e200000 : FKSNumerics.v1.psi_classical_above_e200000) :
    DudekPlatt.v7.ramanujan_gap := by
  apply Ramanujan.gap_of_tail
  intro x hx
  rcases le_total x (exp 200000) with h | h
  · simpa only [margin, pow_zero, one_mul] using fksnumerics_v1_psi_classical_mid_range x ⟨hx, h⟩
  · have ht := fksnumerics_v1_psi_classical_above_e200000 x h
    rw [margin, pow_zero, one_mul] at ht
    have hx1 : 1 ≤ x := (one_le_exp (by norm_num)).trans hx
    have := log_nonneg hx1
    refine ht.trans ?_
    unfold admissibleBound
    gcongr
    norm_num

theorem DudekPlatt.v7.challenge_ramanujan_inequality_3158_442
    (dudekplatt_v7_ramanujan_gap : DudekPlatt.v7.ramanujan_gap) :
    DudekPlatt.v7.ramanujan_inequality_3158_442 := by
  intro x hx
  exact Ramanujan.positive_gap dudekplatt_v7_ramanujan_gap ((exp_le_exp.mpr (by norm_num)).trans hx)
