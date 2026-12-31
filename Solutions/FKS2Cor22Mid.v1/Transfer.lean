/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Curve
import Deriv

/-! Transfer from `Eθ` to `Eπ` via the partial summation inequality of Terence Tao
in `FKS2.v2/Stieltjes.lean`. -/

namespace Mid22
open Real IEANTN MeasureTheory

private noncomputable def slopeFactor (t : ℝ) : ℝ := 128 * (1 - 1 / (2 * t) - 1 / √(5.5666305 * t))

private lemma factor_lower {t : ℝ} (ht : 40 ≤ t) :
    64 ≤ slopeFactor t ∧ C t ≤ slopeFactor t := by
  have hs : 14 ≤ √(5.5666305 * t) := Real.le_sqrt_of_sq_le (by linarith)
  have h1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 80)
    (show 80 ≤ 2 * t by linarith)
  unfold slopeFactor C
  by_cases he : t ≤ 1000
  · simp only [he, ↓reduceIte]
    have h2 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 14) hs
    constructor <;> linarith
  · simp only [he, ↓reduceIte]
    have h2 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 70)
      (show 70 ≤ √(5.5666305 * t) from Real.le_sqrt_of_sq_le (by linarith))
    split <;> constructor <;> linarith

private lemma log_ge {y : ℝ} (hy : exp 40 ≤ y) : 40 ≤ log y := by
  simpa only [log_exp] using log_le_log (exp_pos _) hy

private noncomputable def slope (y : ℝ) : ℝ := slopeFactor (log y) * F (log y) / (log y)^2

private lemma deriv_slope {y : ℝ} (hy : exp 40 ≤ y) : HasDerivAt G (slope y) y :=
  G_deriv hy

private lemma G_nonneg {y : ℝ} (hy : exp 40 ≤ y) : 0 ≤ G y := by
  have hy' := (exp_pos _).trans_le hy
  have hf := F_pos (show 0 < log y by linarith [log_ge hy])
  unfold G
  positivity

private lemma slope_ge {y : ℝ} (hy : exp 40 ≤ y) : G y / 2 * y⁻¹ ≤ slope y := by
  have hy' := (exp_pos _).trans_le hy
  have hf := F_pos (show 0 < log y by linarith [log_ge hy])
  calc
    _ = 64 * F (log y) / (log y)^2 := by unfold G; field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (factor_lower (log_ge hy)).1 hf.le) (sq_nonneg _)

/-- Growth over the interval makes the initial error negligible by `log x = 4000`. -/
private lemma G_growth {x : ℝ} (hx : exp 40 ≤ x) :
    G (exp 40) ≤ G x ∧ (4000 ≤ log x → 4 * G (exp 40) ≤ G x) := by
  have hm : MonotoneOn G (Set.Ici (exp 40)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) (f' := slope)
      (fun y hy => (deriv_slope hy).continuousAt.continuousWithinAt)
      (fun y hy => (deriv_slope (interior_subset hy)).hasDerivWithinAt) ?_
    intro y hy
    have h : exp 40 ≤ y := interior_subset hy
    have hy' := (exp_pos _).trans_le h
    have hg := G_nonneg h
    exact le_trans (by positivity) (slope_ge h)
  refine ⟨hm Set.self_mem_Ici hx hx, fun ht => ?_⟩
  have hd : ∀ y ∈ Set.Ici (exp 40), HasDerivAt (fun z => G z - G (exp 40) / 2 * log z)
      (slope y - G (exp 40) / 2 * y⁻¹) y := by
    intro y hy
    exact (deriv_slope hy).sub ((hasDerivAt_log ((exp_pos _).trans_le hy).ne').const_mul _)
  have hm' : MonotoneOn (fun z => G z - G (exp 40) / 2 * log z) (Set.Ici (exp 40)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (f' := fun y => slope y - G (exp 40) / 2 * y⁻¹)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt) ?_
    intro y hy
    have h : exp 40 ≤ y := interior_subset hy
    have hy' := (exp_pos _).trans_le h
    exact sub_nonneg.mpr (le_trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hm Set.self_mem_Ici h h) (by norm_num))
      (by positivity)) (slope_ge h))
  have h := hm' Set.self_mem_Ici hx hx
  dsimp only at h
  rw [log_exp] at h
  have hg := G_nonneg (le_refl (exp 40))
  linarith [mul_le_mul_of_nonneg_left ht hg]

private lemma abs_integral_bound {x : ℝ} (hx : exp 40 ≤ x)
    (hθ : ∀ y ∈ Set.Icc (exp 40) x, Eθ y ≤ C (log y) * F (log y)) :
    |∫ t in exp 40..x, (Chebyshev.theta t - t) / (t * (log t) ^ 2)| ≤ G x - G (exp 40) := by
  have h0 : 1 < exp 40 := one_lt_exp_iff.mpr (by norm_num)
  have hi := (FKS2Sol.intervalIntegrable_sub_div h0 hx).abs
  refine (intervalIntegral.abs_integral_le_integral_abs hx).trans
    (intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hx (g' := slope)
      (fun y hy => (deriv_slope hy.1).continuousAt.continuousWithinAt)
      (fun y hy => (deriv_slope hy.1.le).hasDerivWithinAt)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hx).mp hi) ?_)
  intro y hy
  have hy' := (exp_pos _).trans hy.1
  have hl := log_ge hy.1.le
  have hf := F_pos (show 0 < log y by linarith)
  have hb := (hθ y ⟨hy.1.le, hy.2.le⟩).trans
    (mul_le_mul_of_nonneg_right (factor_lower hl).2 hf.le)
  rw [abs_div, abs_of_nonneg (mul_nonneg hy'.le (sq_nonneg _)), ← div_div]
  exact div_le_div_of_nonneg_right hb (sq_nonneg _)

private lemma boundary_bound (hp : Eπ (exp 40) ≤ 0.4298) (hf : 0.09 ≤ F 40)
    (hθ : Eθ (exp 40) ≤ C (log (exp 40)) * F (log (exp 40))) :
    |primeCounting (exp 40) - Li (exp 40) -
      (Chebyshev.theta (exp 40) - exp 40) / log (exp 40)| ≤ 3 * G (exp 40) := by
  unfold Eπ at hp
  unfold Eθ at hθ
  unfold G
  rw [log_exp] at hp hθ ⊢
  norm_num [C] at hθ
  have h1 := (div_le_iff₀ (by positivity)).mp hp
  have h2 := (div_le_iff₀ (exp_pos _)).mp hθ
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 40)]
  linarith [exp_pos 40, mul_le_mul_of_nonneg_left hf (exp_pos 40).le]

/-- The integral costs `G x - G (exp 40)` and the boundary costs at most `3 * G (exp 40)`.
Once `G x` has quadrupled, their sum is at most `1.5 * G x` instead of `3 * G x`. -/
private noncomputable def allowance (t : ℝ) : ℝ := if t ≤ 4000 then 3 else 1.5

private lemma final_coeff {t : ℝ} (ht : t ∈ Set.Icc (40 : ℝ) 20000) :
    C t + allowance t * 128 / t ≤ 121.107 := by
  have ht0 : 0 < t := by linarith [ht.1]
  rw [← le_sub_iff_add_le', div_le_iff₀ ht0]
  unfold C allowance
  split_ifs <;> linarith [ht.1]

lemma transfer {x : ℝ} (hx : exp 40 ≤ x) (hu : x ≤ exp 20000)
    (hθ : ∀ y ∈ Set.Icc (exp 40) x, Eθ y ≤ C (log y) * F (log y))
    (hp : Eπ (exp 40) ≤ 0.4298) (hf : 0.09 ≤ F 40) : Eπ x ≤ 121.107 * F (log x) := by
  have hx' := (exp_pos _).trans_le hx
  have hl : 0 < log x := by linarith [log_ge hx]
  have h0 : 2 ≤ exp 40 := by linarith [add_one_le_exp (40 : ℝ)]
  have hb := boundary_bound hp hf (hθ _ ⟨le_rfl, hx⟩)
  have hi := abs_integral_bound hx hθ
  have hg : 3 * G (exp 40) + (G x - G (exp 40)) ≤ allowance (log x) * G x := by
    obtain ⟨hg1, hg2⟩ := G_growth hx
    unfold allowance
    split
    · linarith only [hg1]
    · next h => linarith only [hg2 (le_of_not_ge h)]
  calc
    Eπ x ≤ _ := FKS2Sol.Epi_le h0 hx
    _ ≤ C (log x) * F (log x) + (log x / x) * (allowance (log x) * G x) := by
      have h := mul_le_mul_of_nonneg_left ((add_le_add hb hi).trans hg)
        (div_pos hl hx').le
      linarith only [h, hθ x ⟨hx, le_rfl⟩]
    _ = (C (log x) + allowance (log x) * 128 / log x) * F (log x) := by
      unfold G
      field_simp
    _ ≤ 121.107 * F (log x) := by
      have ht : log x ≤ 20000 := by simpa only [log_exp] using log_le_log hx' hu
      exact mul_le_mul_of_nonneg_right (final_coeff ⟨log_ge hx, ht⟩) (F_pos hl).le

end Mid22
