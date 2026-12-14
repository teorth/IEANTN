/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Nodes.ZetaLogDeriv.v1.Conclusions
import IEANTN.Nodes.ZetaLogDerivNegOne.v1.Conclusions
import DigammaDeriv
import ZetaTwo

/-!
# Solution: `ZetaLogDerivNegOne.v1`

Proves both `ZetaLogDerivNegOne.v1.challenge_logDeriv_neg_one` and
`ZetaLogDerivNegOne.v1.challenge_deriv_logDeriv_neg_one` solely from
`ZetaLogDeriv.v1.logDeriv_functional_equation`.
-/

namespace ZetaLogDerivNegOneSol

open Complex Real Filter Topology Set

private lemma cos_pi_mul_two_div_two : Complex.cos ((Real.pi : ℂ) * 2 / 2) = -1 := by
  have heq : (Real.pi : ℂ) * 2 / 2 = (Real.pi : ℂ) := by ring
  rw [heq, Complex.cos_pi]

private lemma tan_pi_mul_two_div_two : Complex.tan ((Real.pi : ℂ) * 2 / 2) = 0 := by
  have heq : (Real.pi : ℂ) * 2 / 2 = (Real.pi : ℂ) := by ring
  rw [heq, Complex.tan_eq_sin_div_cos, Complex.sin_pi, zero_div]

private lemma functional_eq_eventuallyEq
    (hfe : ZetaLogDeriv.v1.logDeriv_functional_equation) :
    (fun s : ℂ ↦ deriv riemannZeta (1 - s) / riemannZeta (1 - s)) =ᶠ[nhds (2 : ℂ)]
      fun s : ℂ ↦ -(deriv riemannZeta s / riemannZeta s) + Complex.log (2 * Real.pi) -
        Complex.digamma s + (Real.pi / 2) * Complex.tan (Real.pi * s / 2) := by
  have hopen1 : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem1 : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by simp
  have hcont_cos : Continuous (fun s : ℂ ↦ Complex.cos ((Real.pi : ℂ) * s / 2)) :=
    Complex.continuous_cos.comp ((continuous_const.mul continuous_id).div_const 2)
  have hopen2 : IsOpen {s : ℂ | Complex.cos ((Real.pi : ℂ) * s / 2) ≠ 0} :=
    isOpen_ne.preimage hcont_cos
  have hmem2 : (2 : ℂ) ∈ {s : ℂ | Complex.cos ((Real.pi : ℂ) * s / 2) ≠ 0} := by
    change Complex.cos ((Real.pi : ℂ) * 2 / 2) ≠ 0
    rw [cos_pi_mul_two_div_two]
    norm_num
  filter_upwards [(hopen1.inter hopen2).mem_nhds ⟨hmem1, hmem2⟩] with s ⟨hs1, hscos⟩
  have hre : 1 < s.re := hs1
  have hne_neg : ∀ n : ℕ, s ≠ -n := by
    intro n hn
    have h1 : s.re = -(n : ℝ) := by simpa using congr_arg Complex.re hn
    have h2 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hne1 : s ≠ 1 := by
    intro h1
    have : s.re = 1 := by simpa using congr_arg Complex.re h1
    linarith
  have hzne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hre
  have heq := hfe s hne_neg hne1 hzne hscos
  rw [heq]
  ring

private lemma zeta_two_ne_zero : riemannZeta 2 ≠ 0 := by
  rw [riemannZeta_two]
  exact div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num)

private lemma logDeriv_zeta_two :
    deriv riemannZeta 2 / riemannZeta 2 = ((-S1 / (Real.pi ^ 2 / 6) : ℝ) : ℂ) := by
  rw [hasDerivAt_riemannZeta_two.deriv, riemannZeta_two]
  push_cast
  ring

private lemma hasDerivAt_logDeriv_zeta_two :
    HasDerivAt (fun s : ℂ ↦ deriv riemannZeta s / riemannZeta s)
      (((S2 * (Real.pi ^ 2 / 6) - S1 ^ 2) / (Real.pi ^ 2 / 6) ^ 2 : ℝ) : ℂ) 2 := by
  have hd := hasDerivAt_deriv_riemannZeta_two.div hasDerivAt_riemannZeta_two zeta_two_ne_zero
  refine hd.congr_deriv ?_
  rw [riemannZeta_two, hasDerivAt_riemannZeta_two.deriv]
  push_cast
  ring

private lemma hasDerivAt_tan_term_two :
    HasDerivAt (fun s : ℂ ↦ (Real.pi / 2 : ℂ) * Complex.tan ((Real.pi : ℂ) * s / 2))
      ((Real.pi ^ 2 / 4 : ℝ) : ℂ) 2 := by
  let g : ℂ → ℂ := fun s ↦ (Real.pi : ℂ) * s / 2
  have hlin : HasDerivAt g ((Real.pi : ℂ) / 2) 2 := by
    have := ((hasDerivAt_id (2 : ℂ)).const_mul (Real.pi : ℂ)).div_const 2
    simpa [g] using this
  have htan : HasDerivAt Complex.tan (1 / Complex.cos (g 2) ^ 2) (g 2) :=
    Complex.hasDerivAt_tan (by dsimp [g]; rw [cos_pi_mul_two_div_two]; norm_num)
  have hcomp := (htan.comp (2 : ℂ) hlin).const_mul ((Real.pi : ℂ) / 2)
  refine hcomp.congr_deriv ?_
  dsimp [g]
  rw [cos_pi_mul_two_div_two]
  push_cast
  ring

private lemma pi_tight_bounds :
    (314159265358 : ℝ) / 10 ^ 11 < Real.pi ∧ Real.pi < (314159265359 : ℝ) / 10 ^ 11 :=
  ⟨by linarith [Real.pi_gt_d20], by linarith [Real.pi_lt_d20]⟩

end ZetaLogDerivNegOneSol

theorem ZetaLogDerivNegOne.v1.challenge_logDeriv_neg_one
    (zetalogderiv_v1_logderiv_functional_equation : ZetaLogDeriv.v1.logDeriv_functional_equation) :
    ZetaLogDerivNegOne.v1.logDeriv_neg_one := by
  open ZetaLogDerivNegOneSol in
  let c : ℝ := S1 / (Real.pi ^ 2 / 6) + Real.log (2 * Real.pi) + Real.eulerMascheroniConstant - 1
  refine ⟨c, ?_, ?_⟩
  · have hpi := pi_tight_bounds
    have hz2_lo : (1644934066 : ℝ) / 10 ^ 9 < Real.pi ^ 2 / 6 := by nlinarith [hpi.1]
    have hz2_hi : Real.pi ^ 2 / 6 < (1644934067 : ℝ) / 10 ^ 9 := by nlinarith [hpi.2, Real.pi_pos]
    have hS1 := S1_bounds
    have hl2pi := log_two_pi_bounds
    have hgam := eulerMascheroni_bounds
    have hq_lo : (56996095 : ℝ) / 10 ^ 8 ≤ S1 / (Real.pi ^ 2 / 6) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < Real.pi ^ 2 / 6)]
      nlinarith [hS1.1, hz2_hi]
    have hq_hi : S1 / (Real.pi ^ 2 / 6) ≤ (56996105 : ℝ) / 10 ^ 8 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < Real.pi ^ 2 / 6)]
      nlinarith [hS1.2, hz2_lo]
    simp only [IEANTN.margin, pow_zero, one_mul, abs_le]
    dsimp [c]
    constructor <;> linarith [hl2pi.1, hl2pi.2, hgam.1, hgam.2]
  · have hev := functional_eq_eventuallyEq zetalogderiv_v1_logderiv_functional_equation
    have hat2 := hev.self_of_nhds
    dsimp only at hat2
    have h12 : (1 : ℂ) - 2 = -1 := by norm_num
    rw [h12, logDeriv_zeta_two, digamma_two, tan_pi_mul_two_div_two, mul_zero, add_zero] at hat2
    have hlogc : Complex.log (2 * (Real.pi : ℂ)) = ((Real.log (2 * Real.pi) : ℝ) : ℂ) := by
      rw [show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_log (by positivity)]
    rw [hlogc] at hat2
    rw [hat2]
    dsimp [c]
    push_cast
    ring

theorem ZetaLogDerivNegOne.v1.challenge_deriv_logDeriv_neg_one
    (zetalogderiv_v1_logderiv_functional_equation : ZetaLogDeriv.v1.logDeriv_functional_equation) :
    ZetaLogDerivNegOne.v1.deriv_logDeriv_neg_one := by
  open ZetaLogDerivNegOneSol in
  let c : ℝ := (S2 * (Real.pi ^ 2 / 6) - S1 ^ 2) / (Real.pi ^ 2 / 6) ^ 2 - Real.pi ^ 2 / 12 - 1
  refine ⟨c, ?_, ?_⟩
  · have hpi := pi_tight_bounds
    have hz2_lo : (1644934066 : ℝ) / 10 ^ 9 < Real.pi ^ 2 / 6 := by nlinarith [hpi.1]
    have hz2_hi : Real.pi ^ 2 / 6 < (1644934067 : ℝ) / 10 ^ 9 := by nlinarith [hpi.2, Real.pi_pos]
    have hpi2_lo : (9869604400 : ℝ) / 10 ^ 9 < Real.pi ^ 2 := by nlinarith [hpi.1]
    have hpi2_hi : Real.pi ^ 2 < (9869604402 : ℝ) / 10 ^ 9 := by nlinarith [hpi.2, Real.pi_pos]
    have hS1 := S1_bounds
    have hS2 := S2_bounds
    have hS1sq_lo : ((93754820 : ℝ) / 10 ^ 8) ^ 2 ≤ S1 ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hS1.1 2
    have hS1sq_hi : S1 ^ 2 ≤ ((93754829 : ℝ) / 10 ^ 8) ^ 2 :=
      pow_le_pow_left₀ (by linarith [hS1.1]) hS1.2 2
    have hnum_lo : (23932375 : ℝ) / 10 ^ 7 ≤ S2 * (Real.pi ^ 2 / 6) - S1 ^ 2 := by
      nlinarith [hS2.1, hz2_lo, hS1sq_hi]
    have hnum_hi : S2 * (Real.pi ^ 2 / 6) - S1 ^ 2 ≤ (23932385 : ℝ) / 10 ^ 7 := by
      nlinarith [hS2.2, hz2_hi, hS1sq_lo]
    have hden_lo : ((1644934066 : ℝ) / 10 ^ 9) ^ 2 ≤ (Real.pi ^ 2 / 6) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hz2_lo.le 2
    have hden_hi : (Real.pi ^ 2 / 6) ^ 2 ≤ ((1644934067 : ℝ) / 10 ^ 9) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hz2_hi.le 2
    have hq_lo : (88448165 : ℝ) / 10 ^ 8 ≤
        (S2 * (Real.pi ^ 2 / 6) - S1 ^ 2) / (Real.pi ^ 2 / 6) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [hnum_lo, hden_hi]
    have hq_hi : (S2 * (Real.pi ^ 2 / 6) - S1 ^ 2) / (Real.pi ^ 2 / 6) ^ 2 ≤
        (88448200 : ℝ) / 10 ^ 8 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hnum_hi, hden_lo]
    simp only [IEANTN.margin, pow_zero, one_mul, abs_le]
    dsimp [c]
    constructor <;> linarith
  · have hev := functional_eq_eventuallyEq zetalogderiv_v1_logderiv_functional_equation
    have hrhs : HasDerivAt
        (fun s : ℂ ↦ -(deriv riemannZeta s / riemannZeta s) + Complex.log (2 * Real.pi) -
          Complex.digamma s + (Real.pi / 2) * Complex.tan (Real.pi * s / 2))
        (-((S2 * (Real.pi ^ 2 / 6) - S1 ^ 2) / (Real.pi ^ 2 / 6) ^ 2 : ℝ) + 0 -
          ((Real.pi ^ 2 / 6 - 1 : ℝ) : ℂ) + ((Real.pi ^ 2 / 4 : ℝ) : ℂ)) 2 := by
      have h1 := hasDerivAt_logDeriv_zeta_two.neg
      have h2 := h1.add (hasDerivAt_const (2 : ℂ) (Complex.log (2 * (Real.pi : ℂ))))
      have h3 := h2.sub hasDerivAt_digamma_two
      exact h3.add hasDerivAt_tan_term_two
    have hg : HasDerivAt (fun s : ℂ ↦ deriv riemannZeta (1 - s) / riemannZeta (1 - s))
        (-((S2 * (Real.pi ^ 2 / 6) - S1 ^ 2) / (Real.pi ^ 2 / 6) ^ 2 : ℝ) + 0 -
          ((Real.pi ^ 2 / 6 - 1 : ℝ) : ℂ) + ((Real.pi ^ 2 / 4 : ℝ) : ℂ)) ((1 : ℂ) - (-1)) := by
      rw [show (1 : ℂ) - (-1) = 2 by norm_num]
      exact hrhs.congr_of_eventuallyEq hev
    have hsub : HasDerivAt (fun u : ℂ ↦ (1 : ℂ) - u) (-1) (-1) := by
      simpa using (hasDerivAt_id (-1 : ℂ)).const_sub (1 : ℂ)
    have hcomp := hg.comp (-1 : ℂ) hsub
    have hfun : (fun u : ℂ ↦ deriv riemannZeta (1 - (1 - u)) / riemannZeta (1 - (1 - u))) =
        fun u : ℂ ↦ deriv riemannZeta u / riemannZeta u := by
      ext u; simp [sub_sub_cancel]
    have hcomp' : HasDerivAt (fun u : ℂ ↦ deriv riemannZeta u / riemannZeta u)
        ((-((S2 * (Real.pi ^ 2 / 6) - S1 ^ 2) / (Real.pi ^ 2 / 6) ^ 2 : ℝ) + 0 -
          ((Real.pi ^ 2 / 6 - 1 : ℝ) : ℂ) + ((Real.pi ^ 2 / 4 : ℝ) : ℂ)) * (-1)) (-1) := by
      simpa only [Function.comp_def, hfun] using hcomp
    rw [hcomp'.deriv]
    dsimp [c]
    push_cast
    ring
