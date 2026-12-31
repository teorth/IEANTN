/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import Mathlib
import LeanLab.Dudek2014.Display

/-!
# One zero in the zero sum of Dudek's Theorem 2

A. W. Dudek, *On the Riemann hypothesis and the difference between primes*, arXiv:1402.6417v2,
section 2.2, page 5. For `ρ = 1/2 + iγ` the second difference of `t^(ρ+1)/(ρ(ρ+1))` at `x` with
step `h` is at most `h²(x - h)^(-1/2)`, and at most `4(x + h)^(3/2)/γ²`. The split is at
`T = 2x/h`, which is at least `70` for `x ≥ 65000`.
-/

namespace LeanLab.Dudek2014.OneZero
open MeasureTheory Set Filter Topology Real
open LeanLab.Dudek2014.Section22 (hD hD_small)

variable {ι : Type*}

/-! ### Elementary bounds -/

/-- `1.8 ≤ log 2π`. -/
lemma c_lower : 1.8 ≤ log (2 * π) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h9 : exp 1.8 ^ 5 = exp 1 ^ 9 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h1 : exp 1 ^ 9 < 2.7182818286 ^ 9 := by
    gcongr; exact (Real.exp_one_lt_d9.trans_le (by norm_num))
  have h2 : (2.7182818286 : ℝ) ^ 9 < 6.28 ^ 5 := by norm_num
  have hp : (6.28 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_d2]
  by_contra hc
  push Not at hc
  have : (2 * π) ^ 5 < exp 1.8 ^ 5 := by gcongr
  have : (6.28 : ℝ) ^ 5 ≤ (2 * π) ^ 5 := by gcongr
  linarith

/-- `log 2π ≤ 2`. -/
lemma c_upper : log (2 * π) ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have := Real.exp_one_gt_d9
  have h : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h]; nlinarith [Real.pi_lt_d2]

lemma tendsto_log_pow_div (n : ℕ) : Tendsto (fun x => log x ^ n / x) atTop (𝓝 0) := by
  have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero
  simpa using this

lemma tendsto_log_pow_div_sq (n : ℕ) : Tendsto (fun x => log x ^ n / x ^ 2) atTop (𝓝 0) := by
  have h := (tendsto_log_pow_div n).mul tendsto_inv_atTop_zero
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  field_simp

lemma log_le_half {y : ℝ} (hy : 0 < y) : log y ≤ y / 2 := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy)
  have e : log y = 2 * log (√y) := by
    rw [← Real.log_rpow (Real.sqrt_pos.mpr hy), Real.rpow_two, Real.sq_sqrt hy.le]
    
  have hs := Real.sq_sqrt hy.le
  nlinarith [sq_nonneg (√y - 2)]

lemma log_70 : log 70 ≤ 4.3 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h2 : (1.3 : ℝ) ≤ exp 0.3 := by linarith [Real.add_one_le_exp (0.3 : ℝ)]
  have e : exp 4.3 = exp 1 ^ 4 * exp 0.3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  rw [e]
  have : (2.7182818283 : ℝ) ^ 4 ≤ exp 1 ^ 4 := by gcongr
  nlinarith

lemma log_le_tenth {T : ℝ} (hT : 70 ≤ T) : log T ≤ T / 10 := by
  have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < T / 70)
  rw [Real.log_div (by linarith) (by norm_num)] at h
  linarith [log_70]

lemma log_ge_four {T : ℝ} (hT : 70 ≤ T) : 4 ≤ log T := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  have e : exp 4 = exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  have : exp 1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 := by gcongr
  nlinarith

/-- `2/t³ = (d/dt)(-1/t²)`. -/
lemma hasDerivAt_inv_sq {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => -(1 / x ^ 2)) (2 / t ^ 3) t := by
  have h : HasDerivAt (fun x : ℝ => -(x ^ 2)⁻¹) _ t :=
    ((hasDerivAt_pow 2 t).fun_inv (by positivity)).fun_neg
  simp only [one_div]
  refine h.congr_deriv ?_
  field_simp; norm_num; ring

lemma tendsto_inv_sq : Tendsto (fun x : ℝ => -(1 / x ^ 2)) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => (x ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  simpa [one_div] using h.neg

lemma integral_two_div_cube {g : ℝ} (hg : 0 < g) : ∫ t in Ioi g, 2 / t ^ 3 = 1 / g ^ 2 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (hasDerivAt_inv_sq hg).continuousAt.continuousWithinAt
    (fun x hx => hasDerivAt_inv_sq (by simp at hx; linarith))
    (fun x hx => by simp at hx; have : 0 < x := by linarith
                    positivity) tendsto_inv_sq]
  ring

lemma integrableOn_two_div_cube {g : ℝ} (hg : 0 < g) : IntegrableOn (fun t => 2 / t ^ 3) (Ioi g) :=
  integrableOn_Ioi_deriv_of_nonneg (hasDerivAt_inv_sq hg).continuousAt.continuousWithinAt
    (fun x hx => hasDerivAt_inv_sq (by simp at hx; linarith))
    (fun x hx => by simp at hx; have : 0 < x := by linarith
                    positivity) tendsto_inv_sq

/-! ### One zero: the second difference of `t^{ρ+1}/(ρ(ρ+1))` -/

/-- `ρ = 1/2 + iγ`. -/
noncomputable def rhoF (g : ℝ) : ℂ := 1 / 2 + g * Complex.I

/-- `t^{ρ+1}/(ρ(ρ+1))`. -/
noncomputable def fz (ρ : ℂ) (t : ℝ) : ℂ := (t : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))

/-- `t^ρ/ρ`. -/
noncomputable def f1 (ρ : ℂ) (t : ℝ) : ℂ := (t : ℂ) ^ ρ / ρ

lemma rhoF_re (g : ℝ) : (rhoF g).re = 1 / 2 := by simp [rhoF]

lemma rhoF_ne (g : ℝ) : rhoF g ≠ 0 := fun h => by
  have := congrArg Complex.re h; rw [rhoF_re] at this; simp at this

lemma rhoF_ne' (g : ℝ) : rhoF g ≠ -1 := fun h => by
  have := congrArg Complex.re h; rw [rhoF_re] at this; simp at this; norm_num at this

lemma hasDerivAt_fz (g : ℝ) {t : ℝ} (ht : 0 < t) : HasDerivAt (fz (rhoF g)) (f1 (rhoF g) t) t := by
  have h0 := rhoF_ne g
  have h1 : rhoF g + 1 ≠ 0 := fun h => rhoF_ne' g (by linear_combination h)
  have := (hasDerivAt_ofReal_cpow_const' ht.ne' (rhoF_ne' g)).div_const (rhoF g)
  have e : fz (rhoF g) =
      fun y : ℝ => (y : ℂ) ^ (rhoF g + 1) / (rhoF g + 1) / rhoF g := by
    funext y; unfold fz; field_simp
  rw [e]
  exact this

lemma hasDerivAt_f1 (g : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (f1 (rhoF g)) ((t : ℂ) ^ (rhoF g - 1)) t := by
  have h0 := rhoF_ne g
  have := hasDerivAt_ofReal_cpow_const' ht.ne' (r := rhoF g - 1) (by
    intro h; exact h0 (by linear_combination h))
  simp only [sub_add_cancel] at this
  exact this

lemma norm_cpow_rhoF {g t : ℝ} (ht : 0 < t) (w : ℂ) :
    ‖(t : ℂ) ^ (rhoF g + w)‖ = t ^ (1 / 2 + w.re) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp [rhoF_re]

/-- `|Δ²| ≤ h² (x - h)^{-1/2}`. -/
lemma second_diff_small (g : ℝ) {x h : ℝ} (hh : 0 < h) (hhx : h < x) :
    ‖fz (rhoF g) (x + h) - 2 * fz (rhoF g) x + fz (rhoF g) (x - h)‖
      ≤ h ^ 2 * (x - h) ^ (-1 / 2 : ℝ) := by
  set K := (x - h) ^ (-1 / 2 : ℝ)
  have hxh : 0 < x - h := by linarith
  -- the first derivative moves by at most `K h`
  have step1 : ∀ u ∈ Icc (0 : ℝ) h,
      ‖f1 (rhoF g) (x + u) - f1 (rhoF g) (x - h + u)‖ ≤ K * h := by
    intro u hu
    have hm := norm_image_sub_le_of_norm_deriv_le_segment' (f := f1 (rhoF g))
      (a := x - h + u) (b := x + u) (C := K)
      (fun v hv => (hasDerivAt_f1 g (by linarith [hv.1, hu.1])).hasDerivWithinAt)
      (fun v hv => by
        have hv0 : 0 < v := by linarith [hv.1, hu.1]
        have e : (v : ℂ) ^ (rhoF g - 1) = (v : ℂ) ^ (rhoF g + (-1 : ℂ)) := by ring_nf
        rw [e, norm_cpow_rhoF hv0]
        have e2 : (1 / 2 : ℝ) + (-1 : ℂ).re = -1 / 2 := by norm_num
        rw [e2]
        exact Real.rpow_le_rpow_of_nonpos hxh (by linarith [hv.1, hu.1]) (by norm_num))
      (x + u) ⟨by linarith, le_rfl⟩
    calc _ ≤ K * (x + u - (x - h + u)) := hm
      _ = K * h := by ring
  have hK : 0 ≤ K := Real.rpow_nonneg hxh.le _
  set G : ℝ → ℂ := fun u => fz (rhoF g) (x + u) - fz (rhoF g) (x - h + u)
  have hG : ∀ u ∈ Icc (0 : ℝ) h, HasDerivWithinAt G
      (f1 (rhoF g) (x + u) - f1 (rhoF g) (x - h + u)) (Icc 0 h) u := by
    intro u hu
    have a1 := (hasDerivAt_fz g (by linarith [hu.1] : 0 < x + u)).comp_const_add x u
    have a2 := (hasDerivAt_fz g (by linarith [hu.1] : 0 < x - h + u)).comp_const_add (x - h) u
    exact (a1.sub a2).hasDerivWithinAt
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' hG
    (fun u hu => step1 u (Ico_subset_Icc_self hu)) h ⟨hh.le, le_rfl⟩
  have e : G h - G 0 = fz (rhoF g) (x + h) - 2 * fz (rhoF g) x + fz (rhoF g) (x - h) := by
    simp only [G, add_zero, sub_add_cancel]; ring
  rw [← e]
  calc ‖G h - G 0‖ ≤ K * h * (h - 0) := hm
    _ = h ^ 2 * K := by ring

lemma norm_rho_mul_ge (g : ℝ) : g ^ 2 ≤ ‖rhoF g * (rhoF g + 1)‖ := by
  rw [norm_mul]
  have h1 : |g| ≤ ‖rhoF g‖ := by
    have := Complex.abs_im_le_norm (rhoF g); simpa [rhoF] using this
  have h2 : |g| ≤ ‖rhoF g + 1‖ := by
    have := Complex.abs_im_le_norm (rhoF g + 1); simpa [rhoF] using this
  calc g ^ 2 = |g| * |g| := by rw [← sq, sq_abs]
    _ ≤ ‖rhoF g‖ * ‖rhoF g + 1‖ := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)

lemma norm_rho_mul_ge' (g : ℝ) : 3 / 4 ≤ ‖rhoF g * (rhoF g + 1)‖ := by
  rw [norm_mul]
  have h1 : 1 / 2 ≤ ‖rhoF g‖ := by
    have := Complex.abs_re_le_norm (rhoF g); rw [rhoF_re] at this; simpa using this
  have h2 : 3 / 2 ≤ ‖rhoF g + 1‖ := by
    have := Complex.abs_re_le_norm (rhoF g + 1); simp [rhoF_re] at this; norm_num at this
    simpa using this
  nlinarith

lemma norm_fz_le (g : ℝ) {t B : ℝ} (ht : 0 < t) (htB : t ≤ B) :
    ‖fz (rhoF g) t‖ * ‖rhoF g * (rhoF g + 1)‖ ≤ B ^ (3 / 2 : ℝ) := by
  have hn : 0 < ‖rhoF g * (rhoF g + 1)‖ := lt_of_lt_of_le (by norm_num) (norm_rho_mul_ge' g)
  unfold fz
  rw [norm_div, div_mul_cancel₀ _ hn.ne', show rhoF g + 1 = rhoF g + (1 : ℂ) from rfl,
    norm_cpow_rhoF ht]
  norm_num
  exact Real.rpow_le_rpow ht.le htB (by norm_num)

/-- `|Δ²| ≤ 4 (x + h)^{3/2}/|ρ(ρ+1)|`. -/
lemma second_diff_large (g : ℝ) {x h : ℝ} (hh : 0 < h) (hhx : h < x) :
    ‖fz (rhoF g) (x + h) - 2 * fz (rhoF g) x + fz (rhoF g) (x - h)‖
      ≤ 4 * (x + h) ^ (3 / 2 : ℝ) / ‖rhoF g * (rhoF g + 1)‖ := by
  have hn : 0 < ‖rhoF g * (rhoF g + 1)‖ := lt_of_lt_of_le (by norm_num) (norm_rho_mul_ge' g)
  have a := norm_fz_le g (by linarith : 0 < x + h) le_rfl
  have b := norm_fz_le g (by linarith : 0 < x) (by linarith : x ≤ x + h)
  have c := norm_fz_le g (by linarith : 0 < x - h) (by linarith : x - h ≤ x + h)
  rw [le_div_iff₀ hn]
  calc ‖fz (rhoF g) (x + h) - 2 * fz (rhoF g) x + fz (rhoF g) (x - h)‖ * ‖rhoF g * (rhoF g + 1)‖
      ≤ (‖fz (rhoF g) (x + h)‖ + 2 * ‖fz (rhoF g) x‖ + ‖fz (rhoF g) (x - h)‖)
          * ‖rhoF g * (rhoF g + 1)‖ := by
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul]; norm_num
    _ ≤ 4 * (x + h) ^ (3 / 2 : ℝ) := by nlinarith

/-! ### The zero sum -/

/-- `Z(y) = Re Σ_i y^{ρ_i+1}/(ρ_i(ρ_i+1))`, `ρ_i = 1/2 + iγ_i`. -/
noncomputable def Zr (γ : ι → ℝ) (y : ℝ) : ℝ := (∑' i, fz (rhoF (γ i)) y).re

/-- `1/|ρ(ρ+1)|`. -/
noncomputable def wgt (γ : ι → ℝ) (i : ι) : ℝ := 1 / ‖rhoF (γ i) * (rhoF (γ i) + 1)‖

lemma wgt_le (γ : ι → ℝ) (i : ι) : wgt γ i ≤ 4 / 3 := by
  unfold wgt
  rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) (norm_rho_mul_ge' _))]
  linarith [norm_rho_mul_ge' (γ i)]

lemma wgt_le_inv_sq (γ : ι → ℝ) {i : ι} (hi : γ i ≠ 0) : wgt γ i ≤ 1 / γ i ^ 2 := by
  unfold wgt
  exact one_div_le_one_div_of_le (by positivity) (norm_rho_mul_ge _)

lemma wgt_nonneg (γ : ι → ℝ) (i : ι) : 0 ≤ wgt γ i := by unfold wgt; positivity

lemma ne_of_large {γ : ι → ℝ} {T : ℝ} (hT : 70 ≤ T) {i : ι} (h : ¬ |γ i| ≤ T) : γ i ≠ 0 := by
  intro h0; rw [h0, abs_zero] at h; exact h (by linarith)

lemma norm_fz_le' (g : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖fz (rhoF g) y‖ ≤ y ^ (3 / 2 : ℝ) * (1 / ‖rhoF g * (rhoF g + 1)‖) := by
  have hn : 0 < ‖rhoF g * (rhoF g + 1)‖ := lt_of_lt_of_le (by norm_num) (norm_rho_mul_ge' g)
  rw [mul_one_div, le_div_iff₀ hn]; exact norm_fz_le g hy le_rfl

lemma log_65000_le : log 65000 ≤ 11.1 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h2 : (1.1 : ℝ) ≤ exp 0.1 := by linarith [Real.add_one_le_exp (0.1 : ℝ)]
  have e : exp 11.1 = exp 1 ^ 11 * exp 0.1 := by rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  rw [e]
  have : (2.7182818283 : ℝ) ^ 11 ≤ exp 1 ^ 11 := by gcongr
  nlinarith

/-- `T = 2x/h ≥ 70` for `x ≥ 65000`, `h = (2/π)√x log x`. -/
lemma T_ge {x : ℝ} (hx : 65000 ≤ x) : 70 ≤ 2 * x / hD x := by
  have hx0 : 0 < x := by linarith
  obtain ⟨hh0, _⟩ := hD_small hx
  set s := √(x / 65000)
  have hs1 : 1 ≤ s := by rw [Real.le_sqrt (by norm_num) (by positivity)]; rw [le_div_iff₀ (by norm_num)]; linarith
  have hxs : x = 65000 * s ^ 2 := by rw [Real.sq_sqrt (by positivity)]; field_simp
  have hsq : √x = √65000 * s := by
    rw [hxs, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]
  have h65 : (254.9 : ℝ) ≤ √65000 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hlog : log x ≤ 11.1 + 2 * (s - 1) := by
    rw [hxs, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < s)
    push_cast; linarith [log_65000_le]
  have hL : 0 < log x := Real.log_pos (by linarith)
  have hπ := Real.pi_gt_d2
  have h1 : 3.14 * 254.9 ≤ π * √65000 := mul_le_mul hπ.le h65 (by norm_num) (by positivity)
  have key : 70 * log x ≤ π * √x := by
    rw [hsq, ← mul_assoc]
    have : 3.14 * 254.9 * s ≤ π * √65000 * s := mul_le_mul_of_nonneg_right h1 (by linarith)
    nlinarith
  unfold hD
  rw [le_div_iff₀ (by positivity)]
  have hsx : √x * √x = x := Real.mul_self_sqrt hx0.le
  have : 70 * (2 / π * √x * log x) = 2 * √x * (70 * log x) / π := by field_simp
  rw [this, div_le_iff₀ (by positivity)]
  nlinarith [Real.sqrt_nonneg x]

end LeanLab.Dudek2014.OneZero
