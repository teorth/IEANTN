/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import SmallRange
import IEANTN.Nodes.Buthe2016.v2.Conclusions
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds

/-!
## From the strengthened ψ estimate to (7.1)

Start at 3000, not the paper's 5000, to reuse Joshua Pinckard's certified boundary
term. Keep the saving of 3 in the integrand. The derivative of `budget` exceeds
`(1 - 3/log t) / (8π √t)` by exactly `12 / (8π √t log t (log t - 2)²)`.
-/

open Real MeasureTheory Set IEANTN ButheNumericsRiemannPi.v1.Dev
namespace Buthe2016Repair.v1

private lemma log_lower {t : ℝ} (ht : 3000 ≤ t) : 7 ≤ log t := by
  rw [← Real.exp_le_exp, Real.exp_log (by linarith)]
  rw [show (7 : ℝ) = (7 : ℕ) * (1 : ℝ) by norm_num, exp_nat_mul]
  exact le_trans (b := (3 : ℝ) ^ 7) (by gcongr; linarith [Real.exp_one_lt_d9]) (by linarith)

lemma within_mono {t x T : ℝ} (ht : 3000 ≤ t) (htx : t ≤ x)
    (hx : Buthe2016.v1.withinRange T x) : Buthe2016.v1.withinRange T t := by
  have ht0 : 0 < t := by linarith
  have hx0 : 0 < x := by linarith
  have hlog : 1 ≤ log t := by linarith [log_lower ht]
  have hlog' := log_lower (ht.trans htx)
  have h := Real.log_le_sub_one_of_pos (div_pos hx0 ht0)
  rw [Real.log_div hx0.ne' ht0.ne', le_sub_iff_add_le] at h
  have htx' : t / log t ≤ x / log x := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [(le_div_iff₀ ht0).mp h, mul_nonneg (sub_nonneg.mpr htx) (sub_nonneg.mpr hlog)]
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htx') (by norm_num : (0 : ℝ) ≤ 4.92)).trans hx

private noncomputable def budget (t : ℝ) := √t * (2 - 6 / (log t - 2)) / (8 * π)

private lemma integral_bound {x : ℝ} (hx : 3000 ≤ x)
    (h : ∀ t ∈ Icc (3000 : ℝ) x, |t - Chebyshev.psi t| ≤ √t * log t * (log t - 3) / (8 * π)) :
    |∫ t in (3000 : ℝ)..x, (t - Chebyshev.psi t) / (t * log t ^ 2)| ≤
      budget x - budget 3000 := by
  let g : ℝ → ℝ := fun t ↦ ((1 - 3 / log t) + 12 / (log t * (log t - 2)^2)) / (8 * π * √t)
  have hg : IntervalIntegrable g volume 3000 x := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [uIcc_of_le hx] at ht
    have h0 : 0 < t := by linarith [ht.1]
    have hl := log_lower ht.1
    have h1 : 0 < log t := by linarith
    have h2 : 0 < log t - 2 := by linarith
    unfold g
    fun_prop (disch := first | positivity | linarith)
  have hc : ∫ t in (3000 : ℝ)..x, g t = budget x - budget 3000 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ hg
    intro t ht
    rw [uIcc_of_le hx] at ht
    have h0 : 0 < t := by linarith [ht.1]
    have hl := log_lower ht.1
    have h1 : 0 < log t := by linarith
    have h2 : 0 < log t - 2 := by linarith
    have hd := ((hasDerivAt_sqrt h0.ne').mul (((hasDerivAt_const t (6 : ℝ)).div
      ((hasDerivAt_log h0.ne').sub_const 2) h2.ne').const_sub 2)).div_const (8 * π)
    convert hd using 1 <;> try rfl
    unfold g
    simp only [Pi.div_apply]
    field_simp
    rw [sq_sqrt h0.le]
    ring
  rw [← hc]
  refine (intervalIntegral.abs_integral_le_integral_abs hx).trans
    (intervalIntegral.integral_mono_on hx (intervalIntegrable_t_sub_psi_div (by norm_num) hx).abs hg ?_)
  intro t ht
  have ht0 : 0 < t := by linarith [ht.1]
  have hs : 0 < √t := Real.sqrt_pos.mpr ht0
  have hl : 0 < log t := by linarith [log_lower ht.1]
  rw [abs_div, abs_of_pos (by positivity : 0 < t * log t ^ 2)]
  refine (div_le_div_of_nonneg_right (h t ht) (by positivity : 0 ≤ t * log t ^ 2)).trans ?_
  calc
    _ = (1 - 3 / log t) / (8 * π * √t) := by field_simp; rw [sq_sqrt ht0.le]; ring
    _ ≤ g t := by unfold g; gcongr; exact le_add_of_nonneg_right (by positivity)

lemma transfer {x : ℝ} (hx : 3000 ≤ x)
    (h : ∀ t ∈ Icc (3000 : ℝ) x, |t - Chebyshev.psi t| ≤ √t * log t * (log t - 3) / (8 * π)) :
    |riemannPrimeCounting x - li x| ≤ √x * (log x - 1 - 6 / (log x - 2)) / (8 * π) := by
  have hl : 0 < log x := by linarith [log_lower hx]
  have hbase := small_range_and_C3000.2
  have hc : |li 3000 - riemannPrimeCounting 3000 - (3000 - Chebyshev.psi 3000) / log 3000| ≤
      budget 3000 := by
    rw [abs_of_nonneg hbase.1]
    refine hbase.2.trans ?_
    unfold budget
    rw [le_div_iff₀ (by positivity)]
    have h0 : (50 : ℝ) ≤ √3000 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h1 : 6 / (log 3000 - 2) ≤ 1.2 := by
      have := log_lower (t := 3000) le_rfl
      rw [div_le_iff₀ (by linarith)]; linarith
    exact le_trans (b := (50 : ℝ) * 0.8) (by linarith [Real.pi_lt_four]) (by gcongr; linarith)
  have he : |(x - Chebyshev.psi x) / log x| ≤ √x * (log x - 3) / (8 * π) := by
    rw [abs_div, abs_of_pos hl, div_le_iff₀ hl]
    exact (h x ⟨hx, le_rfl⟩).trans_eq (by ring)
  rw [abs_sub_comm, li_sub_riemannPrimeCounting_eq (by norm_num) hx]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hc he))
    (integral_bound hx h)).trans_eq ?_)
  unfold budget
  ring

lemma weaken {x : ℝ} (hx : 3000 ≤ x)
    (h : |riemannPrimeCounting x - li x| ≤ √x * (log x - 1 - 6 / (log x - 2)) / (8 * π)) :
    |riemannPrimeCounting x - li x| ≤ √x * log x / (8 * π) := by
  refine h.trans ?_
  have h2 : 0 < log x - 2 := by linarith [log_lower hx]
  gcongr
  linarith [show 0 < 6 / (log x - 2) by positivity]

end Buthe2016Repair.v1
