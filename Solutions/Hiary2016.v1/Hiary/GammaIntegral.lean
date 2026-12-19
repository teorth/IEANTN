/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenzhuo Zhao
-/
import Hiary.Basic
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Functional equation on `Re s = 0` and the universal stationary-phase Gamma integral

Provides:
1. `norm_riemannZeta_pure_imag_le`: `‖ζ(it)‖ ≤ √(t / (2π)) * ‖ζ(1 + it)‖` for `t > 0`,
   via `riemannZeta_one_sub`, `Gamma_mul_Gamma_one_sub`, and Schwarz reflection on `0 < Im z`.
2. `norm_Gamma_half_sub_I_le`: `‖Γ(1/2 - it)‖ ≤ √(2π) * exp(-πt / 2)` for `t ≥ 0`.
3. `universalOscConst`, `norm_universalOscConst_le_one`, and `tendsto_universalOscIntegral`:
   convergence of the universal oscillatory integral `√(t/(2π)) e^{-it} ∫ u^{-1/2-it} e^{itu} du`
   to `universalOscConst t` (`‖·‖ ≤ 1`) via Cauchy's theorem on `[-L, L] × [0, π/2]`.
-/

open Complex Real MeasureTheory intervalIntegral Filter
open scoped ComplexConjugate Topology Interval

namespace Hiary

/-! ### Schwarz reflection on `0 < Im z` and `Re s = 0` zeta bound -/

private def UHP : Set ℂ := {z : ℂ | 0 < z.im}

private lemma isOpen_UHP : IsOpen UHP :=
  isOpen_lt continuous_const Complex.continuous_im

private lemma convex_UHP : Convex ℝ UHP := by
  have him : IsLinearMap ℝ (fun z : ℂ => z.im) :=
    ⟨fun x y => Complex.add_im x y, fun c x => by simp [Complex.real_smul, Complex.mul_im]⟩
  exact convex_halfSpace_gt him 0

private lemma riemannZeta_conj_of_one_lt_re {z : ℂ} (hz : 1 < z.re) :
    riemannZeta (conj z) = conj (riemannZeta z) := by
  have hcz : 1 < (conj z).re := by simpa using hz
  rw [zeta_eq_tsum_one_div_nat_cpow hcz, zeta_eq_tsum_one_div_nat_cpow hz]
  rw [Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  rw [map_div₀, map_one]
  congr 1
  rcases eq_or_ne n 0 with rfl | hn
  · have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
    have hcz0 : conj z ≠ 0 := by simpa using hz0
    simp [Complex.zero_cpow hz0, Complex.zero_cpow hcz0]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [Complex.cpow_def_of_ne_zero hn0, Complex.cpow_def_of_ne_zero hn0, ← Complex.exp_conj,
      map_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le, Complex.conj_ofReal]

lemma riemannZeta_conj_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    riemannZeta (conj z) = conj (riemannZeta z) := by
  have h1 : DifferentiableOn ℂ riemannZeta UHP := fun w hw =>
    (differentiableAt_riemannZeta (by rintro rfl; simp [UHP] at hw)).differentiableWithinAt
  have h2 : DifferentiableOn ℂ (fun w => conj (riemannZeta (conj w))) UHP := fun w hw => by
    have hcw : conj w ≠ 1 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      linarith [show 0 < w.im from hw]
    exact by
      simpa [Function.comp_def, Complex.conj_conj] using
        (differentiableAt_riemannZeta hcw).conj_conj.differentiableWithinAt
  have ha1 : AnalyticOnNhd ℂ riemannZeta UHP := h1.analyticOnNhd isOpen_UHP
  have ha2 : AnalyticOnNhd ℂ (fun w => conj (riemannZeta (conj w))) UHP :=
    h2.analyticOnNhd isOpen_UHP
  have hmem : (2 + I : ℂ) ∈ UHP := by simp [UHP]
  have hev : riemannZeta =ᶠ[nhds (2 + I : ℂ)] (fun w => conj (riemannZeta (conj w))) := by
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    refine Filter.eventuallyEq_of_mem (hopen.mem_nhds (by simp)) fun w hw => ?_
    rw [riemannZeta_conj_of_one_lt_re hw, Complex.conj_conj]
  have heq := ha1.eqOn_of_preconnected_of_eventuallyEq ha2 convex_UHP.isPreconnected hmem hev hz
  have := congrArg conj heq
  simpa [Complex.conj_conj] using this.symm

/-- Exact functional-equation modulus bound on `Re s = 0`:
`‖ζ(it)‖ ≤ √(t / (2π)) * ‖ζ(1 + it)‖` for `t > 0`. -/
theorem norm_riemannZeta_pure_imag_le {t : ℝ} (ht : 0 < t) :
    ‖riemannZeta (t * Complex.I)‖ ≤
      Real.sqrt (t / (2 * Real.pi)) * ‖riemannZeta (1 + t * Complex.I)‖ := by
  let w : ℂ := 1 - (t : ℂ) * I
  have hw_nat : ∀ n : ℕ, w ≠ -n := fun n h => by
    have := congrArg Complex.im h
    simp [w] at this
    linarith
  have hw1 : w ≠ 1 := fun h => by
    have := congrArg Complex.im h
    simp [w] at this
    linarith
  have hfe := riemannZeta_one_sub hw_nat hw1
  have h1w : 1 - w = (t : ℂ) * I := by dsimp [w]; ring
  rw [h1w] at hfe
  have hconj : conj (1 + (t : ℂ) * I) = w := by
    dsimp [w]
    simp [Complex.conj_ofReal]
    ring
  have hzeta_norm : ‖riemannZeta w‖ = ‖riemannZeta (1 + (t : ℂ) * I)‖ := by
    rw [← hconj, riemannZeta_conj_of_im_pos (by simp [ht]), Complex.norm_conj]
  have hpow_norm : ‖(2 : ℂ) * (2 * π : ℂ) ^ (-w)‖ = 1 / π := by
    have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
    rw [norm_mul, Complex.norm_ofNat, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos]
    have hre : (-w).re = -1 := by simp [w]
    rw [hre, Real.rpow_neg_one]
    field_simp [Real.pi_ne_zero]
  have hcos_norm : ‖Complex.cos (π * w / 2)‖ = Real.sinh (π * t / 2) := by
    have harg : π * w / 2 = (π / 2 : ℂ) - ((π * t / 2 : ℝ) : ℂ) * I := by
      dsimp [w]; push_cast; ring
    rw [harg, Complex.cos_pi_div_two_sub, Complex.sin_mul_I, norm_mul, Complex.norm_I, mul_one,
      ← Complex.ofReal_sinh, Complex.norm_real,
      Real.norm_of_nonneg (Real.sinh_nonneg_iff.2 (by positivity))]
  have hgamma_norm : ‖Complex.Gamma w‖ = Real.sqrt (π * t / Real.sinh (π * t)) := by
    have hti : (-(t : ℂ) * I) ≠ 0 := by simp [ht.ne']
    have hgw : Complex.Gamma w = (-(t : ℂ) * I) * Complex.Gamma (-(t : ℂ) * I) := by
      have hw_eq : w = (-(t : ℂ) * I) + 1 := by dsimp [w]; ring
      rw [hw_eq, Complex.Gamma_add_one _ hti]
    have hconj_g : Complex.Gamma (-(t : ℂ) * I) = conj (Complex.Gamma ((t : ℂ) * I)) := by
      rw [← Complex.Gamma_conj]
      congr 1
      simp [Complex.conj_ofReal]
    have hrefl := Complex.Gamma_mul_Gamma_one_sub ((t : ℂ) * I)
    have h1ti : 1 - (t : ℂ) * I = w := rfl
    rw [h1ti] at hrefl
    have hsq : ‖Complex.Gamma w‖ ^ 2 = π * t / Real.sinh (π * t) := by
      have hng : ‖Complex.Gamma w‖ = t * ‖Complex.Gamma ((t : ℂ) * I)‖ := by
        rw [hgw, hconj_g, norm_mul, norm_mul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg ht.le, Complex.norm_I, mul_one, Complex.norm_conj]
      have hprod : ‖Complex.Gamma ((t : ℂ) * I)‖ * ‖Complex.Gamma w‖ =
          π / Real.sinh (π * t) := by
        rw [← norm_mul, hrefl, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          show (π : ℂ) * ((t : ℂ) * I) = ((π * t : ℝ) : ℂ) * I by push_cast; ring,
          Complex.sin_mul_I, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sinh,
          Complex.norm_real, Real.norm_of_nonneg (Real.sinh_nonneg_iff.2 (by positivity))]
      calc ‖Complex.Gamma w‖ ^ 2
          = t * (‖Complex.Gamma ((t : ℂ) * I)‖ * ‖Complex.Gamma w‖) := by rw [hng]; ring
        _ = π * t / Real.sinh (π * t) := by rw [hprod]; ring
    rw [← Real.sqrt_sq (norm_nonneg (Complex.Gamma w)), hsq]
  have hcoeff : (1 / π) * Real.sqrt (π * t / Real.sinh (π * t)) * Real.sinh (π * t / 2) ≤
      Real.sqrt (t / (2 * π)) := by
    have hsh_pos : 0 < Real.sinh (π * t) := Real.sinh_pos_iff.2 (by positivity)
    have hsh2_nn : 0 ≤ Real.sinh (π * t / 2) := Real.sinh_nonneg_iff.2 (by positivity)
    have hch2_pos : 0 < Real.cosh (π * t / 2) := Real.cosh_pos _
    have hdup : Real.sinh (π * t) = 2 * Real.sinh (π * t / 2) * Real.cosh (π * t / 2) := by
      have := Real.sinh_two_mul (π * t / 2)
      rwa [show 2 * (π * t / 2) = π * t by ring] at this
    have hlt_ch : Real.sinh (π * t / 2) < Real.cosh (π * t / 2) := Real.sinh_lt_cosh _
    have hsq_le : ((1 / π) ^ 2 * (π * t / Real.sinh (π * t)) * Real.sinh (π * t / 2) ^ 2) ≤
        t / (2 * π) := by
      rw [hdup]
      have h1 : (1 / π) ^ 2 * (π * t / (2 * Real.sinh (π * t / 2) * Real.cosh (π * t / 2))) *
          Real.sinh (π * t / 2) ^ 2 =
          (t / (2 * π)) * (Real.sinh (π * t / 2) / Real.cosh (π * t / 2)) := by
        have hsh2_pos : 0 < Real.sinh (π * t / 2) := Real.sinh_pos_iff.2 (by positivity)
        field_simp [Real.pi_ne_zero, hsh2_pos.ne', hch2_pos.ne']
      rw [h1]
      have hle1 : Real.sinh (π * t / 2) / Real.cosh (π * t / 2) ≤ 1 :=
        (div_le_one hch2_pos).2 hlt_ch.le
      exact mul_le_of_le_one_right (by positivity) hle1
    calc (1 / π) * Real.sqrt (π * t / Real.sinh (π * t)) * Real.sinh (π * t / 2)
        = Real.sqrt ((1 / π) ^ 2) * Real.sqrt (π * t / Real.sinh (π * t)) *
            Real.sqrt (Real.sinh (π * t / 2) ^ 2) := by
          rw [Real.sqrt_sq (by positivity), Real.sqrt_sq hsh2_nn]
      _ = Real.sqrt ((1 / π) ^ 2 * (π * t / Real.sinh (π * t)) * Real.sinh (π * t / 2) ^ 2) := by
          rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      _ ≤ Real.sqrt (t / (2 * π)) := Real.sqrt_le_sqrt hsq_le
  rw [hfe, norm_mul, norm_mul, norm_mul, hpow_norm, hgamma_norm, hcos_norm, hzeta_norm]
  exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)

/-! ### `Γ(1 / 2 - it)` norm bound and universal oscillatory integral -/

/-- Exact reflection bound: `‖Γ(1 / 2 - it)‖ ≤ √(2π) * exp (-πt / 2)`. -/
theorem norm_Gamma_half_sub_I_le {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.Gamma (1 / 2 - t * Complex.I)‖ ≤
      Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * t / 2)) := by
  have _ := ht
  let z : ℂ := 1 / 2 - (t : ℂ) * I
  have hconj : 1 - z = conj z := by
    apply Complex.ext
    · simp [z]; norm_num
    · simp [z]
  have hrefl := Complex.Gamma_mul_Gamma_one_sub z
  rw [hconj, Complex.Gamma_conj] at hrefl
  have hsin : Complex.sin (π * z) = (Real.cosh (π * t) : ℂ) := by
    have harg : (π : ℂ) * z = (π / 2 : ℂ) - ((π * t : ℝ) : ℂ) * I := by
      dsimp [z]; push_cast; ring
    rw [harg, Complex.sin_pi_div_two_sub, Complex.cos_mul_I, ← Complex.ofReal_cosh]
  have hsq : ‖Complex.Gamma z‖ ^ 2 = π / Real.cosh (π * t) := by
    have h1 : ‖Complex.Gamma z * conj (Complex.Gamma z)‖ = ‖Complex.Gamma z‖ ^ 2 := by
      rw [norm_mul, Complex.norm_conj, sq]
    rw [← h1, hrefl, hsin, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg (Real.cosh_pos _).le]
  have hch : Real.exp (π * t) / 2 ≤ Real.cosh (π * t) := by
    rw [Real.cosh_eq]
    have := Real.exp_pos (-(π * t))
    linarith
  have hle : π / Real.cosh (π * t) ≤ 2 * π * Real.exp (-(π * t)) := by
    have hch_pos : 0 < Real.cosh (π * t) := Real.cosh_pos _
    rw [div_le_iff₀ hch_pos, Real.exp_neg]
    have hexp_pos : 0 < Real.exp (π * t) := Real.exp_pos _
    calc π ≤ 2 * π * (Real.exp (π * t))⁻¹ * (Real.exp (π * t) / 2) := by
          field_simp [hexp_pos.ne']
          exact le_rfl
      _ ≤ 2 * π * (Real.exp (π * t))⁻¹ * Real.cosh (π * t) := by
          gcongr
  rw [← Real.sqrt_sq (norm_nonneg (Complex.Gamma z)), hsq]
  refine (Real.sqrt_le_sqrt hle).trans_eq ?_
  have hsq_exp : Real.sqrt (Real.exp (π * t))⁻¹ = Real.exp (-(π * t / 2)) := by
    rw [Real.sqrt_inv, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
      ← Real.exp_neg]
    congr 1
    ring
  rw [Real.sqrt_mul (by positivity), Real.exp_neg, hsq_exp]

/-- The universal stationary-phase oscillatory integral limit `C(t)`. -/
noncomputable def universalOscConst (t : ℝ) : ℂ :=
  ((Real.sqrt (t / (2 * Real.pi)) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (Real.pi / 4 - t) + Real.pi * t / 2) *
    ((t : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)) *
    Complex.Gamma (1 / 2 - (t : ℂ) * Complex.I)

/-- `‖universalOscConst t‖ ≤ 1` for `t > 0`. -/
theorem norm_universalOscConst_le_one {t : ℝ} (ht : 0 < t) :
    ‖universalOscConst t‖ ≤ 1 := by
  unfold universalOscConst
  rw [norm_mul, norm_mul, norm_mul]
  have h1 : ‖((Real.sqrt (t / (2 * π)) : ℝ) : ℂ)‖ = Real.sqrt t / Real.sqrt (2 * π) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_div ht.le]
  have h2 : ‖Complex.exp (I * (π / 4 - t) + π * t / 2)‖ = Real.exp (π * t / 2) := by
    rw [Complex.norm_exp]
    have hre : (I * ((π / 4 - t : ℝ) : ℂ) + ((π * t / 2 : ℝ) : ℂ)).re = π * t / 2 := by
      simp
    have harg : I * (↑π / 4 - ↑t) + ↑π * ↑t / 2 =
        I * ((π / 4 - t : ℝ) : ℂ) + ((π * t / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, hre]
  have h3 : ‖(t : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * I)‖ = (Real.sqrt t)⁻¹ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]
    have hre : (-(1 / 2 : ℂ) + (t : ℂ) * I).re = -(1 / 2 : ℝ) := by simp
    rw [hre, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
  have h4 := norm_Gamma_half_sub_I_le ht.le
  rw [h1, h2, h3]
  have hmul : (Real.sqrt t / Real.sqrt (2 * π)) * Real.exp (π * t / 2) * (Real.sqrt t)⁻¹ *
      (Real.sqrt (2 * π) * Real.exp (-(π * t / 2))) = 1 := by
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
    have hsp : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    rw [Real.exp_neg]
    field_simp [hst, hsp, (Real.exp_pos (π * t / 2)).ne']
  calc (Real.sqrt t / Real.sqrt (2 * π)) * Real.exp (π * t / 2) * (Real.sqrt t)⁻¹ *
        ‖Complex.Gamma (1 / 2 - t * I)‖
      ≤ (Real.sqrt t / Real.sqrt (2 * π)) * Real.exp (π * t / 2) * (Real.sqrt t)⁻¹ *
          (Real.sqrt (2 * π) * Real.exp (-(π * t / 2))) := by gcongr
    _ = 1 := hmul

private noncomputable def oscIntegrand (t : ℝ) (w : ℂ) : ℂ :=
  Complex.exp ((1 / 2 - (t : ℂ) * I) * w + (t : ℂ) * I * Complex.exp w)

private lemma differentiable_oscIntegrand (t : ℝ) : Differentiable ℂ (oscIntegrand t) := by
  intro w
  exact (((differentiableAt_const _).mul differentiableAt_id).add
    ((differentiableAt_const _).mul differentiableAt_id.cexp)).cexp

private lemma norm_oscIntegrand_left {t : ℝ} (ht : 0 < t) (L y : ℝ) (hy0 : 0 ≤ y)
    (hy1 : y ≤ π / 2) :
    ‖oscIntegrand t (-L + y * I)‖ ≤ Real.exp (π * t / 2) * Real.exp (-L / 2) := by
  unfold oscIntegrand
  rw [Complex.norm_exp]
  have hre : ((1 / 2 - (t : ℂ) * I) * ((-L : ℂ) + (y : ℂ) * I) +
      (t : ℂ) * I * Complex.exp ((-L : ℂ) + (y : ℂ) * I)).re =
      -L / 2 + t * y - t * Real.exp (-L) * Real.sin y := by
    rw [Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.exp_re, Complex.exp_im]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num
    ring
  rw [hre]
  have hsin : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith [Real.pi_pos])
  have hle : -L / 2 + t * y - t * Real.exp (-L) * Real.sin y ≤ π * t / 2 + (-L / 2) := by
    have h1 : t * y ≤ t * (π / 2) := mul_le_mul_of_nonneg_left hy1 ht.le
    have h2 : 0 ≤ t * Real.exp (-L) * Real.sin y := by positivity
    linarith
  calc Real.exp (-L / 2 + t * y - t * Real.exp (-L) * Real.sin y)
      ≤ Real.exp (π * t / 2 + -L / 2) := Real.exp_le_exp.2 hle
    _ = Real.exp (π * t / 2) * Real.exp (-L / 2) := by
        rw [← Real.exp_add]

private lemma norm_oscIntegrand_right {t : ℝ} (ht : 0 < t) {L : ℝ} (hL : 2 ≤ L) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ π / 2) :
    ‖oscIntegrand t (L + y * I)‖ ≤ Real.exp (L / 2 - (t / π) * Real.exp L * y) := by
  unfold oscIntegrand
  rw [Complex.norm_exp]
  have hre : ((1 / 2 - (t : ℂ) * I) * ((L : ℂ) + (y : ℂ) * I) +
      (t : ℂ) * I * Complex.exp ((L : ℂ) + (y : ℂ) * I)).re =
      L / 2 + t * y - t * Real.exp L * Real.sin y := by
    rw [Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.exp_re, Complex.exp_im]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num
    ring
  rw [hre]
  have hsin := Real.mul_le_sin hy0 hy1
  have hexp_ge : π ≤ Real.exp L := by
    have he1 : (2.71828 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : (2.71828 : ℝ) ^ 2 ≤ Real.exp 2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.71828) he1 2
      rwa [← Real.exp_nat_mul, mul_one] at h
    have hexp2 : Real.exp 2 ≤ Real.exp L := Real.exp_le_exp.2 hL
    linarith [Real.pi_lt_four, show (4 : ℝ) ≤ (2.71828 : ℝ) ^ 2 by norm_num]
  have hsin_mul : t * Real.exp L * (2 / π * y) ≤ t * Real.exp L * Real.sin y :=
    mul_le_mul_of_nonneg_left hsin (by positivity)
  have hcoeff : t * y - t * Real.exp L * (2 / π * y) ≤ -((t / π) * Real.exp L * y) := by
    have h1 : t * y ≤ (t / π) * Real.exp L * y := by
      have hdiv : 1 ≤ Real.exp L / π := (one_le_div Real.pi_pos).2 hexp_ge
      calc t * y = t * 1 * y := by ring
        _ ≤ t * (Real.exp L / π) * y := by gcongr
        _ = (t / π) * Real.exp L * y := by ring
    have h2 : t * Real.exp L * (2 / π * y) = 2 * ((t / π) * Real.exp L * y) := by ring
    linarith
  exact Real.exp_le_exp.2 (by linarith)

private lemma bottom_edge_eq (t L : ℝ) :
    (∫ x in -L..L, oscIntegrand t x) =
      ∫ u in Real.exp (-L)..Real.exp L,
        ((u : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I)) * Complex.exp ((t : ℂ) * I * u) := by
  let g : ℝ → ℂ := fun u =>
    ((u : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I)) * Complex.exp ((t : ℂ) * I * u)
  have heq : (fun x : ℝ => oscIntegrand t x) = fun x : ℝ => (Real.exp x) • g (Real.exp x) := by
    funext x
    dsimp [oscIntegrand, g]
    have hex_pos : (0 : ℝ) < Real.exp x := Real.exp_pos x
    have hex_ne : ((Real.exp x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hex_pos.ne'
    rw [Complex.cpow_def_of_ne_zero hex_ne, ← Complex.ofReal_log hex_pos.le, Real.log_exp]
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  rw [heq]
  simpa only [Function.comp_apply] using
    intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
      Real.continuous_exp.continuousOn (fun x _ => Real.hasDerivAt_exp x)
      (fun x _ => (Real.exp_pos x).le)

private lemma top_edge_eq {t : ℝ} (ht : 0 < t) (L : ℝ) :
    (∫ x in -L..L, oscIntegrand t (x + (π / 2) * I)) =
      Complex.exp (I * (π / 4 : ℂ) + π * t / 2) *
        ((t : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * I)) *
        ∫ v in (t * Real.exp (-L))..(t * Real.exp L),
          ((Real.exp (-v) : ℝ) : ℂ) * ((v : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * I - 1)) := by
  let C0 : ℂ := Complex.exp (I * (π / 4 : ℂ) + π * t / 2) *
    ((t : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * I))
  let g : ℝ → ℂ := fun v =>
    ((Real.exp (-v) : ℝ) : ℂ) * ((v : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * I - 1))
  have heq : (fun x : ℝ => oscIntegrand t (x + (π / 2) * I)) =
      fun x : ℝ => C0 * ((t * Real.exp x) • g (t * Real.exp x)) := by
    funext x
    dsimp [oscIntegrand, C0, g]
    have htx_pos : 0 < t * Real.exp x := mul_pos ht (Real.exp_pos x)
    have htx_ne : ((t * Real.exp x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htx_pos.ne'
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    rw [Complex.cpow_def_of_ne_zero htx_ne, Complex.cpow_def_of_ne_zero ht_ne,
      ← Complex.ofReal_log htx_pos.le, ← Complex.ofReal_log ht.le]
    have hlog : Real.log (t * Real.exp x) = Real.log t + x := by
      rw [Real.log_mul ht.ne' (Real.exp_pos x).ne', Real.log_exp]
    rw [hlog]
    have hpi2 : Complex.exp ((x : ℂ) + (π / 2 : ℂ) * I) = (Real.exp x : ℂ) * I := by
      rw [Complex.exp_add, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      simp [Complex.ofReal_exp]
    have hexp_tx : ((t * Real.exp x : ℝ) : ℂ) = Complex.exp ((Real.log t + x : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_add, Real.exp_log ht]
    rw [hpi2, hexp_tx]
    simp only [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hsub : (∫ x in -L..L, (t * Real.exp x) • g (t * Real.exp x)) =
      ∫ v in (t * Real.exp (-L))..(t * Real.exp L), g v := by
    have hcont : Continuous (fun x : ℝ => t * Real.exp x) :=
      continuous_const.mul Real.continuous_exp
    have hderiv : ∀ x ∈ Set.Ioo (min (-L) L) (max (-L) L),
        HasDerivAt (fun y : ℝ => t * Real.exp y) (t * Real.exp x) x := fun x _ =>
      (Real.hasDerivAt_exp x).const_mul t
    have hnn : ∀ x ∈ Set.Ioo (min (-L) L) (max (-L) L), 0 ≤ t * Real.exp x := fun x _ =>
      (mul_pos ht (Real.exp_pos x)).le
    simpa only [Function.comp_apply] using
      intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg hcont.continuousOn hderiv hnn
  rw [heq]
  convert (intervalIntegral.integral_const_mul C0 _).trans (congrArg (C0 * ·) hsub)

private lemma tendsto_left_edge {t : ℝ} (ht : 0 < t) :
    Tendsto (fun L : ℝ => I * ∫ y in (0 : ℝ)..(π / 2), oscIntegrand t (-L + y * I))
      atTop (nhds 0) := by
  have hbound : ∀ L : ℝ,
      ‖I * ∫ y in (0 : ℝ)..(π / 2), oscIntegrand t (-L + y * I)‖ ≤
        (π / 2) * Real.exp (π * t / 2) * Real.exp (-L / 2) := fun L => by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := π / 2)
      (f := fun y => oscIntegrand t (-L + y * I))
      (C := Real.exp (π * t / 2) * Real.exp (-L / 2)) fun y hy => by
        rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ π / 2)] at hy
        exact norm_oscIntegrand_left ht L y hy.1.le hy.2
    rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < π / 2)] at hint
    linarith
  have hzero : Tendsto (fun L : ℝ => (π / 2) * Real.exp (π * t / 2) * Real.exp (-L / 2))
      atTop (nhds 0) := by
    have hdiv : Tendsto (fun L : ℝ => -L / 2) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))).congr
        fun L => by simp [neg_div]
    simpa using (Real.tendsto_exp_atBot.comp hdiv).const_mul ((π / 2) * Real.exp (π * t / 2))
  exact squeeze_zero_norm hbound hzero

private lemma tendsto_right_edge {t : ℝ} (ht : 0 < t) :
    Tendsto (fun L : ℝ => I * ∫ y in (0 : ℝ)..(π / 2), oscIntegrand t (L + y * I))
      atTop (nhds 0) := by
  have hbound : ∀ᶠ L : ℝ in atTop,
      ‖I * ∫ y in (0 : ℝ)..(π / 2), oscIntegrand t (L + y * I)‖ ≤
        (π / t) * Real.exp (-L / 2) := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with L hL
    rw [norm_mul, Complex.norm_I, one_mul]
    have hpi2 : (0 : ℝ) ≤ π / 2 := by positivity
    have hcont1 : Continuous (fun y : ℝ => oscIntegrand t (L + y * I)) :=
      (differentiable_oscIntegrand t).continuous.comp
        (continuous_const.add (continuous_ofReal.mul continuous_const))
    have hcont2 : Continuous (fun y : ℝ => Real.exp (L / 2 - (t / π) * Real.exp L * y)) :=
      (continuous_const.sub (continuous_const.mul continuous_id)).rexp
    have hmono := intervalIntegral.integral_mono_on hpi2
      (hcont1.norm.intervalIntegrable (μ := volume) 0 (π / 2))
      (hcont2.intervalIntegrable (μ := volume) 0 (π / 2)) fun y hy =>
        norm_oscIntegrand_right ht hL hy.1 hy.2
    have hnorm := (intervalIntegral.norm_integral_le_integral_norm hpi2).trans hmono
    let c : ℝ := (t / π) * Real.exp L
    have hc_pos : 0 < c := by dsimp [c]; positivity
    have hQ : ∀ y ∈ Set.uIcc (0 : ℝ) (π / 2), HasDerivAt
        (fun u : ℝ => -Real.exp (L / 2 - c * u) / c) (Real.exp (L / 2 - c * y)) y := fun y _ => by
      have hd : HasDerivAt (fun u : ℝ => L / 2 - c * u) (-c) y := by
        simpa using ((hasDerivAt_id' y).const_mul c).const_sub (L / 2)
      have hderiv : -(Real.exp (L / 2 - c * y) * -c) / c = Real.exp (L / 2 - c * y) := by
        rw [mul_neg, neg_neg, mul_div_cancel_right₀ _ hc_pos.ne']
      exact hderiv ▸ hd.exp.neg.div_const c
    have hint_eq : ∫ y in (0 : ℝ)..(π / 2), Real.exp (L / 2 - c * y) =
        (Real.exp (L / 2) - Real.exp (L / 2 - c * (π / 2))) / c := by
      rw [integral_eq_sub_of_hasDerivAt hQ (hcont2.intervalIntegrable (μ := volume) 0 (π / 2))]
      simp only [mul_zero, sub_zero]
      ring
    have hle_exp : (Real.exp (L / 2) - Real.exp (L / 2 - c * (π / 2))) / c ≤
        Real.exp (L / 2) / c := by
      have hpos : 0 ≤ Real.exp (L / 2 - c * (π / 2)) := (Real.exp_pos _).le
      exact div_le_div_of_nonneg_right (by linarith) hc_pos.le
    have hdiv_eq : Real.exp (L / 2) / c = (π / t) * Real.exp (-L / 2) := by
      dsimp [c]
      rw [show Real.exp (-L / 2) = (Real.exp (L / 2))⁻¹ by rw [← Real.exp_neg]; congr 1; ring]
      have heqL : Real.exp L = Real.exp (L / 2) * Real.exp (L / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [heqL]
      field_simp [ht.ne', Real.pi_ne_zero, (Real.exp_pos (L / 2)).ne']
    exact hnorm.trans (hint_eq ▸ (hle_exp.trans_eq hdiv_eq))
  have hzero : Tendsto (fun L : ℝ => (π / t) * Real.exp (-L / 2)) atTop (nhds 0) := by
    have hdiv : Tendsto (fun L : ℝ => -L / 2) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))).congr
        fun L => by simp [neg_div]
    simpa using (Real.tendsto_exp_atBot.comp hdiv).const_mul (π / t)
  exact squeeze_zero_norm' hbound hzero

private lemma tendsto_top_gamma_integral {t : ℝ} (ht : 0 < t) :
    Tendsto (fun L : ℝ =>
      ∫ v in (t * Real.exp (-L))..(t * Real.exp L),
        ((Real.exp (-v) : ℝ) : ℂ) * ((v : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * I - 1)))
      atTop (nhds (Complex.Gamma (1 / 2 - (t : ℂ) * I))) := by
  let s₀ : ℂ := 1 / 2 - (t : ℂ) * I
  let g : ℝ → ℂ := fun v => ((Real.exp (-v) : ℝ) : ℂ) * ((v : ℂ) ^ (s₀ - 1))
  have hs₀ : 0 < s₀.re := by simp [s₀]
  have hInt : IntegrableOn g (Set.Ioi 0) := Complex.GammaIntegral_convergent hs₀
  have hGamma : Complex.Gamma s₀ = ∫ v in Set.Ioi (0 : ℝ), g v := Complex.Gamma_eq_integral hs₀
  have hhi : Tendsto (fun L : ℝ => ∫ v in (0 : ℝ)..(t * Real.exp L), g v)
      atTop (nhds (Complex.Gamma s₀)) := by
    rw [hGamma]
    have hL : Tendsto (fun L : ℝ => t * Real.exp L) atTop atTop :=
      Tendsto.const_mul_atTop ht Real.tendsto_exp_atTop
    exact (intervalIntegral_tendsto_integral_Ioi 0 hInt tendsto_id).comp hL
  have hlo : Tendsto (fun L : ℝ => ∫ v in (0 : ℝ)..(t * Real.exp (-L)), g v)
      atTop (nhds 0) := by
    have hbound : ∀ L : ℝ,
        ‖∫ v in (0 : ℝ)..(t * Real.exp (-L)), g v‖ ≤ 2 * Real.sqrt (t * Real.exp (-L)) := by
      intro L
      have hb_pos : 0 ≤ t * Real.exp (-L) := (mul_pos ht (Real.exp_pos (-L))).le
      have hint_g : IntervalIntegrable g volume 0 (t * Real.exp (-L)) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hb_pos).2
          (hInt.mono_set Set.Ioc_subset_Ioi_self)
      have hint_rpow : IntervalIntegrable (fun v : ℝ => v ^ (-(1 / 2 : ℝ))) volume 0
          (t * Real.exp (-L)) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
      have hmono : ∫ v in (0 : ℝ)..(t * Real.exp (-L)), ‖g v‖ ≤
          ∫ v in (0 : ℝ)..(t * Real.exp (-L)), v ^ (-(1 / 2 : ℝ)) := by
        refine intervalIntegral.integral_mono_on hb_pos hint_g.norm hint_rpow fun v hv => ?_
        rcases eq_or_lt_of_le hv.1 with rfl | hv0
        · have hs1 : s₀ - 1 ≠ 0 := by
            intro h
            have := congrArg Complex.re h
            simp [s₀] at this
            norm_num at this
          simp [g, Complex.zero_cpow hs1]
        · dsimp [g]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
            Complex.norm_cpow_eq_rpow_re_of_pos hv0]
          have hre : (s₀ - 1).re = -(1 / 2 : ℝ) := by simp [s₀]; norm_num
          have hexp_le : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
          rw [hre]
          exact mul_le_of_le_one_left (Real.rpow_nonneg hv0.le _) hexp_le
      have hrpow_val : ∫ v in (0 : ℝ)..(t * Real.exp (-L)), v ^ (-(1 / 2 : ℝ)) =
          2 * Real.sqrt (t * Real.exp (-L)) := by
        rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))),
          Real.zero_rpow (by norm_num), sub_zero,
          show (-(1 / 2 : ℝ) + 1) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
        ring
      exact (intervalIntegral.norm_integral_le_integral_norm hb_pos).trans
        (hmono.trans_eq hrpow_val)
    have hzero : Tendsto (fun L : ℝ => 2 * Real.sqrt (t * Real.exp (-L))) atTop (nhds 0) := by
      have h0 : Tendsto (fun L : ℝ => t * Real.exp (-L)) atTop (nhds 0) := by
        simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul t
      simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp h0).const_mul 2
    exact squeeze_zero_norm hbound hzero
  have hsplit : ∀ L : ℝ,
      ∫ v in (t * Real.exp (-L))..(t * Real.exp L), g v =
        (∫ v in (0 : ℝ)..(t * Real.exp L), g v) -
          (∫ v in (0 : ℝ)..(t * Real.exp (-L)), g v) := fun L => by
    have ha_pos : 0 ≤ t * Real.exp (-L) := (mul_pos ht (Real.exp_pos (-L))).le
    have hb_pos : 0 ≤ t * Real.exp L := (mul_pos ht (Real.exp_pos L)).le
    have ha_int : IntervalIntegrable g volume 0 (t * Real.exp (-L)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha_pos).2
        (hInt.mono_set Set.Ioc_subset_Ioi_self)
    have hb_int : IntervalIntegrable g volume 0 (t * Real.exp L) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hb_pos).2
        (hInt.mono_set Set.Ioc_subset_Ioi_self)
    have hadd := intervalIntegral.integral_add_adjacent_intervals ha_int
      (ha_int.symm.trans hb_int)
    exact eq_sub_of_add_eq' hadd
  have hsub : Tendsto (fun L : ℝ => ∫ v in (t * Real.exp (-L))..(t * Real.exp L), g v)
      atTop (nhds (Complex.Gamma s₀)) := by
    simpa only [hsplit, sub_zero] using hhi.sub hlo
  exact hsub

/-- Convergence of the universal stationary-phase oscillatory integral to `universalOscConst t`. -/
theorem tendsto_universalOscIntegral {t : ℝ} (ht : 0 < t) :
    Filter.Tendsto
      (fun L : ℝ => ((Real.sqrt (t / (2 * Real.pi)) : ℝ) : ℂ) *
        Complex.exp (-(t : ℂ) * Complex.I) *
        ∫ u in Real.exp (-L)..Real.exp L,
          ((u : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)) * Complex.exp ((t : ℂ) * Complex.I * u))
      Filter.atTop (nhds (universalOscConst t)) := by
  have hrect : ∀ L : ℝ,
      (∫ x in -L..L, oscIntegrand t x) =
        (∫ x in -L..L, oscIntegrand t (x + (π / 2) * I)) -
          I * (∫ y in (0 : ℝ)..(π / 2), oscIntegrand t (L + y * I)) +
          I * (∫ y in (0 : ℝ)..(π / 2), oscIntegrand t (-L + y * I)) := fun L => by
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (oscIntegrand t) (-L : ℂ) ((L : ℂ) + (π / 2 : ℝ) * I)
      (differentiable_oscIntegrand t).differentiableOn
    have hre_l : (-L : ℂ).re = -L := by simp
    have hre_r : ((L : ℂ) + (π / 2 : ℝ) * I).re = L := by simp
    have him_l : (-L : ℂ).im = 0 := by simp
    have him_r : ((L : ℂ) + (π / 2 : ℝ) * I).im = π / 2 := by simp
    rw [hre_l, hre_r, him_l, him_r] at hcauchy
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_neg,
      Complex.ofReal_div, Complex.ofReal_ofNat, smul_eq_mul] at hcauchy
    linear_combination hcauchy
  have htop_lim : Tendsto (fun L : ℝ => ∫ x in -L..L, oscIntegrand t (x + (π / 2) * I))
      atTop (nhds (Complex.exp (I * (π / 4 : ℂ) + π * t / 2) *
        ((t : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * I)) *
        Complex.Gamma (1 / 2 - (t : ℂ) * I))) := by
    have h := (tendsto_top_gamma_integral ht).const_mul
      (Complex.exp (I * (π / 4 : ℂ) + π * t / 2) * ((t : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * I)))
    refine h.congr fun L => ?_
    exact (top_edge_eq ht L).symm
  have hbot_lim : Tendsto (fun L : ℝ => ∫ x in -L..L, oscIntegrand t x)
      atTop (nhds (Complex.exp (I * (π / 4 : ℂ) + π * t / 2) *
        ((t : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * I)) *
        Complex.Gamma (1 / 2 - (t : ℂ) * I))) := by
    have hcomb := (htop_lim.sub (tendsto_right_edge ht)).add (tendsto_left_edge ht)
    simp only [sub_zero, add_zero] at hcomb
    exact hcomb.congr fun L => (hrect L).symm
  have hscaled := hbot_lim.const_mul
    (((Real.sqrt (t / (2 * π)) : ℝ) : ℂ) * Complex.exp (-(t : ℂ) * I))
  have hconst_eq : ((Real.sqrt (t / (2 * π)) : ℝ) : ℂ) * Complex.exp (-(t : ℂ) * I) *
      (Complex.exp (I * (π / 4 : ℂ) + π * t / 2) *
        ((t : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * I)) *
        Complex.Gamma (1 / 2 - (t : ℂ) * I)) = universalOscConst t := by
    unfold universalOscConst
    have hexp : Complex.exp (-(t : ℂ) * I) * Complex.exp (I * (π / 4 : ℂ) + π * t / 2) =
        Complex.exp (I * (π / 4 - t) + π * t / 2) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    calc ((Real.sqrt (t / (2 * π)) : ℝ) : ℂ) * Complex.exp (-(t : ℂ) * I) *
          (Complex.exp (I * (π / 4 : ℂ) + π * t / 2) *
            ((t : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * I)) *
            Complex.Gamma (1 / 2 - (t : ℂ) * I))
        = ((Real.sqrt (t / (2 * π)) : ℝ) : ℂ) *
            (Complex.exp (-(t : ℂ) * I) * Complex.exp (I * (π / 4 : ℂ) + π * t / 2)) *
            ((t : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * I)) *
            Complex.Gamma (1 / 2 - (t : ℂ) * I) := by ring
      _ = ((Real.sqrt (t / (2 * π)) : ℝ) : ℂ) *
            Complex.exp (I * (π / 4 - t) + π * t / 2) *
            ((t : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * I)) *
            Complex.Gamma (1 / 2 - (t : ℂ) * I) := by rw [hexp]
  rw [hconst_eq] at hscaled
  exact hscaled.congr fun L => by rw [bottom_edge_eq]

end Hiary
