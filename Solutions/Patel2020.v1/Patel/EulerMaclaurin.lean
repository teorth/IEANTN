/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenzhuo Zhao
-/
import Patel.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Third-order Euler–Maclaurin formula for `riemannZeta (1 + t * I)`

Implements the `B3` Bernoulli-polynomial antiderivative identity on `[n, n+1]`, sums and sends
`M → ∞` for `1 < s.re`, analytically continues to `s = 1 + t * I` (`t ≠ 0`) via
`continuousOn_of_dominated` and `continuousOn_tsum`, and exports `norm_riemannZeta_sub_sum_le_B3`
and `norm_riemannZeta_le_B3_crude`.
-/

namespace Patel

open Complex Real MeasureTheory Filter
open scoped BigOperators Topology

/-! ### Bernoulli polynomials `B1`, `B2`, `B3` -/

/-- First Bernoulli polynomial `u - 1/2` on `[0, 1]`. -/
noncomputable def B1_poly (u : ℝ) : ℝ := u - 1 / 2

/-- Second Bernoulli polynomial `u^2/2 - u/2 + 1/12` (divided by `2!`). -/
noncomputable def B2_poly (u : ℝ) : ℝ := u ^ 2 / 2 - u / 2 + 1 / 12

/-- Third Bernoulli polynomial `u^3/6 - u^2/4 + u/12` (divided by `3!`). -/
noncomputable def B3_poly (u : ℝ) : ℝ := u ^ 3 / 6 - u ^ 2 / 4 + u / 12

/-- Sharp uniform bound `|B3_poly u| ≤ 1 / 120` on `[0, 1]`. -/
lemma abs_B3_poly_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : |B3_poly u| ≤ 1 / 120 := by
  let v : ℝ := u - 1 / 2
  have hv_sq : v ^ 2 ≤ 1 / 4 := by
    dsimp [v]; nlinarith
  have hB3 : B3_poly u = (1 / 6) * v * (v ^ 2 - 1 / 4) := by
    dsimp [B3_poly, v]; ring
  have hdiff : (1 / 15552 : ℝ) - (B3_poly u) ^ 2 =
      (1 / 15552 : ℝ) * (1 - 12 * v ^ 2) ^ 2 * (1 - 3 * v ^ 2) := by
    rw [hB3]; ring
  have hpos : 0 ≤ (1 / 15552 : ℝ) * (1 - 12 * v ^ 2) ^ 2 * (1 - 3 * v ^ 2) := by
    have h1 : 0 ≤ 1 - 3 * v ^ 2 := by linarith
    positivity
  have hsq : (B3_poly u) ^ 2 ≤ (1 / 120 : ℝ) ^ 2 := by linarith
  exact abs_le.2 (abs_le_of_sq_le_sq' hsq (by norm_num))

private lemma hasDerivAt_B1 (x c : ℝ) :
    HasDerivAt (fun y : ℝ => B1_poly (y - c)) 1 x := by
  have h := ((hasDerivAt_id x).sub_const c).sub_const (1 / 2 : ℝ)
  simpa [B1_poly] using h

private lemma hasDerivAt_B2 (x c : ℝ) :
    HasDerivAt (fun y : ℝ => B2_poly (y - c)) (B1_poly (x - c)) x := by
  have hy : HasDerivAt (fun y : ℝ => y - c) 1 x := by
    simpa using (hasDerivAt_id x).sub_const c
  have h1 : HasDerivAt (fun y : ℝ => (y - c) ^ 2 / 2) (((2 : ℝ) * (x - c) ^ 1 * 1) / 2) x :=
    (hy.pow 2).div_const 2
  have h2 : HasDerivAt (fun y : ℝ => (y - c) / 2) (1 / 2) x := hy.div_const 2
  have h3 := (h1.sub h2).add_const (1 / 12 : ℝ)
  rw [show (fun y : ℝ => B2_poly (y - c)) =
      (fun y : ℝ => (y - c) ^ 2 / 2 - (y - c) / 2 + 1 / 12) from rfl]
  rw [show B1_poly (x - c) = ((2 : ℝ) * (x - c) ^ 1 * 1) / 2 - 1 / 2 by dsimp [B1_poly]; ring]
  exact h3

private lemma hasDerivAt_B3 (x c : ℝ) :
    HasDerivAt (fun y : ℝ => B3_poly (y - c)) (B2_poly (x - c)) x := by
  have hy : HasDerivAt (fun y : ℝ => y - c) 1 x := by
    simpa using (hasDerivAt_id x).sub_const c
  have h1 : HasDerivAt (fun y : ℝ => (y - c) ^ 3 / 6) (((3 : ℝ) * (x - c) ^ 2 * 1) / 6) x :=
    (hy.pow 3).div_const 6
  have h2 : HasDerivAt (fun y : ℝ => (y - c) ^ 2 / 4) (((2 : ℝ) * (x - c) ^ 1 * 1) / 4) x :=
    (hy.pow 2).div_const 4
  have h3 : HasDerivAt (fun y : ℝ => (y - c) / 12) (1 / 12) x := hy.div_const 12
  have h4 := (h1.sub h2).add h3
  rw [show (fun y : ℝ => B3_poly (y - c)) =
      (fun y : ℝ => (y - c) ^ 3 / 6 - (y - c) ^ 2 / 4 + (y - c) / 12) from rfl]
  rw [show B2_poly (x - c) =
      ((3 : ℝ) * (x - c) ^ 2 * 1) / 6 - ((2 : ℝ) * (x - c) ^ 1 * 1) / 4 + 1 / 12 by
    dsimp [B2_poly]; ring]
  exact h4

/-! ### Unit-interval Euler–Maclaurin step and integral bounds -/

/-- Exact 3rd-order Euler–Maclaurin identity on `[n, n + 1]`. -/
lemma euler_maclaurin_step_B3 {n : ℕ} (hn : 1 ≤ n) {s : ℂ}
    (hs1 : s ≠ 1) (hs0 : s ≠ 0) (hsm1 : s ≠ -1) (hsm2 : s ≠ -2) :
    (1 / 2 : ℂ) * ((n + 1 : ℂ) ^ (-s) + (n : ℂ) ^ (-s)) +
        (s / 12) * ((n + 1 : ℂ) ^ (-s - 1) - (n : ℂ) ^ (-s - 1)) =
      ((n + 1 : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s) -
        s * (s + 1) * (s + 2) *
          ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (B3_poly (x - n) : ℂ) * (x : ℂ) ^ (-s - 3) := by
  let a : ℝ := (n : ℝ)
  let b : ℝ := ((n + 1 : ℕ) : ℝ)
  let G : ℝ → ℂ := fun x =>
    (B1_poly (x - a) : ℂ) * (x : ℂ) ^ (-s) +
    s * (B2_poly (x - a) : ℂ) * (x : ℂ) ^ (-s - 1) +
    s * (s + 1) * (B3_poly (x - a) : ℂ) * (x : ℂ) ^ (-s - 2)
  have hab : a ≤ b := by dsimp [a, b]; norm_num
  have hpos_mem : ∀ x ∈ Set.uIcc a b, 0 < x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have ha_pos : (0 : ℝ) < a := by dsimp [a]; positivity
    exact lt_of_lt_of_le ha_pos hx.1
  have hG_deriv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt G
        ((x : ℂ) ^ (-s) - s * (s + 1) * (s + 2) * (B3_poly (x - a) : ℂ) * (x : ℂ) ^ (-s - 3))
        x := by
    intro x hx
    have hx_ne : x ≠ 0 := (hpos_mem x hx).ne'
    have hms : -s ≠ 0 := neg_ne_zero.mpr hs0
    have hms1 : -s - 1 ≠ 0 := by
      intro h; apply hsm1; linear_combination -h
    have hms2 : -s - 2 ≠ 0 := by
      intro h; apply hsm2; linear_combination -h
    have hp0 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s)) ((-s) * (x : ℂ) ^ (-s - 1)) x :=
      hasDerivAt_ofReal_cpow_const hx_ne hms
    have hp1 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s - 1))
        ((-s - 1) * (x : ℂ) ^ (-s - 1 - 1)) x :=
      hasDerivAt_ofReal_cpow_const hx_ne hms1
    have hp2 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s - 2))
        ((-s - 2) * (x : ℂ) ^ (-s - 2 - 1)) x :=
      hasDerivAt_ofReal_cpow_const hx_ne hms2
    have hb1 : HasDerivAt (fun y : ℝ => (B1_poly (y - a) : ℂ)) (1 : ℂ) x := by
      simpa using (hasDerivAt_B1 x a).ofReal_comp
    have hb2 : HasDerivAt (fun y : ℝ => (B2_poly (y - a) : ℂ)) ((B1_poly (x - a) : ℂ)) x :=
      (hasDerivAt_B2 x a).ofReal_comp
    have hb3 : HasDerivAt (fun y : ℝ => (B3_poly (y - a) : ℂ)) ((B2_poly (x - a) : ℂ)) x :=
      (hasDerivAt_B3 x a).ofReal_comp
    have ht1 := hb1.mul hp0
    have ht2 := (hb2.const_mul s).mul hp1
    have ht3 := (hb3.const_mul (s * (s + 1))).mul hp2
    have hsum := (ht1.add ht2).add ht3
    have hpow2 : (-s - 1 - 1 : ℂ) = -s - 2 := by ring
    have hpow3 : (-s - 2 - 1 : ℂ) = -s - 3 := by ring
    refine hsum.congr_deriv ?_
    rw [hpow2, hpow3]
    ring
  have hcont_pow : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s)) (Set.uIcc a b) := by
    intro x hx
    exact (continuousAt_ofReal_cpow_const x (-s) (Or.inr (hpos_mem x hx).ne')).continuousWithinAt
  have hcont_rem : ContinuousOn
      (fun x : ℝ => s * (s + 1) * (s + 2) * (B3_poly (x - a) : ℂ) * (x : ℂ) ^ (-s - 3))
      (Set.uIcc a b) := by
    have hB3_cont : Continuous (fun x : ℝ => (B3_poly (x - a) : ℂ)) :=
      Complex.continuous_ofReal.comp (by dsimp [B3_poly]; fun_prop)
    have hpow_cont : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s - 3)) (Set.uIcc a b) := by
      intro x hx
      exact (continuousAt_ofReal_cpow_const x (-s - 3)
        (Or.inr (hpos_mem x hx).ne')).continuousWithinAt
    have hc : ContinuousOn
        (fun x : ℝ => (s * (s + 1) * (s + 2)) * (B3_poly (x - a) : ℂ) * (x : ℂ) ^ (-s - 3))
        (Set.uIcc a b) :=
      ((continuousOn_const (c := s * (s + 1) * (s + 2))).mul hB3_cont.continuousOn).mul hpow_cont
    exact hc
  have hint_pow : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s)) volume a b :=
    hcont_pow.intervalIntegrable
  have hint_rem : IntervalIntegrable
      (fun x : ℝ => s * (s + 1) * (s + 2) * (B3_poly (x - a) : ℂ) * (x : ℂ) ^ (-s - 3))
      volume a b :=
    hcont_rem.intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hint_pow.sub hint_rem)
  rw [intervalIntegral.integral_sub hint_pow hint_rem] at hFTC
  have hpow_int : ∫ x in a..b, (x : ℂ) ^ (-s) =
      ((n + 1 : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s) := by
    have hprim : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s + 1) / (-s + 1)) ((x : ℂ) ^ (-s)) x := by
      intro x hx
      exact hasDerivAt_ofReal_cpow_const' (hpos_mem x hx).ne'
        (by intro h; apply hs1; linear_combination -h)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint_pow]
    dsimp [a, b]
    push_cast
    rw [show (-s + 1 : ℂ) = 1 - s by ring, sub_div]
  have hrem_int :
      ∫ x in a..b, s * (s + 1) * (s + 2) * (B3_poly (x - a) : ℂ) * (x : ℂ) ^ (-s - 3) =
      s * (s + 1) * (s + 2) *
        ∫ x in a..b, (B3_poly (x - a) : ℂ) * (x : ℂ) ^ (-s - 3) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext x; ring
  have hG_eval : G b - G a =
      (1 / 2 : ℂ) * ((n + 1 : ℂ) ^ (-s) + (n : ℂ) ^ (-s)) +
      (s / 12) * ((n + 1 : ℂ) ^ (-s - 1) - (n : ℂ) ^ (-s - 1)) := by
    have hba : b - a = 1 := by dsimp [a, b]; push_cast; ring
    have haa : a - a = 0 := sub_self a
    have hb1 : B1_poly (b - a) = 1 / 2 := by rw [hba]; norm_num [B1_poly]
    have ha1 : B1_poly (a - a) = -1 / 2 := by rw [haa]; norm_num [B1_poly]
    have hb2 : B2_poly (b - a) = 1 / 12 := by rw [hba]; norm_num [B2_poly]
    have ha2 : B2_poly (a - a) = 1 / 12 := by rw [haa]; norm_num [B2_poly]
    have hb3 : B3_poly (b - a) = 0 := by rw [hba]; norm_num [B3_poly]
    have ha3 : B3_poly (a - a) = 0 := by rw [haa]; norm_num [B3_poly]
    dsimp [G]
    rw [hb1, ha1, hb2, ha2, hb3, ha3]
    dsimp [a, b]
    push_cast
    ring
  rw [hpow_int, hrem_int, hG_eval] at hFTC
  exact hFTC.symm

/-- Tail integral norm bound on `[n, n+1]` for `1 ≤ s.re`. -/
lemma norm_B3_intervalIntegral_le {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hre : 1 ≤ s.re) :
    ‖∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (B3_poly (x - n) : ℂ) * (x : ℂ) ^ (-s - 3)‖ ≤
      (1 / 360 : ℝ) * (((n : ℝ) ^ (3 : ℕ))⁻¹ - (((n + 1 : ℕ) : ℝ) ^ (3 : ℕ))⁻¹) := by
  let a : ℝ := (n : ℝ)
  let b : ℝ := ((n + 1 : ℕ) : ℝ)
  have hab : a ≤ b := by dsimp [a, b]; norm_num
  have ha1 : 1 ≤ a := by dsimp [a]; exact_mod_cast hn
  have hbound : ∀ x ∈ Set.Ioc a b,
      ‖(B3_poly (x - a) : ℂ) * (x : ℂ) ^ (-s - 3)‖ ≤ (1 / 120 : ℝ) * x ^ (-4 : ℝ) := by
    intro x hx
    have hx1 : 1 ≤ x := ha1.trans hx.1.le
    have hx_pos : 0 < x := by linarith
    have hu0 : 0 ≤ x - a := by linarith [hx.1]
    have hu1 : x - a ≤ 1 := by
      dsimp [a, b] at hx ⊢
      push_cast at hx
      linarith [hx.2]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    have hB3 : |B3_poly (x - a)| ≤ 1 / 120 := abs_B3_poly_le hu0 hu1
    have hre_exp : (-s - 3).re ≤ -4 := by
      simp only [sub_re, neg_re]
      change -s.re - 3 ≤ -4
      linarith
    have hrpow : x ^ (-s - 3).re ≤ x ^ (-4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 hre_exp
    exact mul_le_mul hB3 hrpow (by positivity) (by norm_num)
  have hg_cont : ContinuousOn (fun x : ℝ => (1 / 120 : ℝ) * x ^ (-4 : ℝ)) (Set.uIcc a b) := by
    refine continuousOn_const.mul ?_
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx_ne : x ≠ 0 := by linarith [ha1, hx.1]
    exact (Real.continuousAt_rpow_const x (-4) (Or.inl hx_ne)).continuousWithinAt
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hab
    (Eventually.of_forall hbound) hg_cont.intervalIntegrable
  refine hle.trans_eq ?_
  have hprim : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y : ℝ => -(1 / 360 : ℝ) * y ^ (-3 : ℝ))
        ((1 / 120 : ℝ) * x ^ (-4 : ℝ)) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx_ne : x ≠ 0 := by linarith [ha1, hx.1]
    have hd : HasDerivAt (fun y : ℝ => -(1 / 360 : ℝ) * y ^ (-3 : ℝ))
        (-(1 / 360 : ℝ) * ((-3 : ℝ) * x ^ ((-3 : ℝ) - 1))) x :=
      (hasDerivAt_rpow_const (Or.inl hx_ne : x ≠ 0 ∨ 1 ≤ (-3 : ℝ))).const_mul (-(1 / 360 : ℝ))
    rw [show (-3 : ℝ) - 1 = (-4 : ℝ) by norm_num] at hd
    rw [show (1 / 120 : ℝ) * x ^ (-4 : ℝ) = -(1 / 360 : ℝ) * ((-3 : ℝ) * x ^ (-4 : ℝ)) by ring]
    exact hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hg_cont.intervalIntegrable]
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have har : a ^ (-3 : ℝ) = (a ^ (3 : ℕ))⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha_pos.le, Real.rpow_natCast]
  have hbr : b ^ (-3 : ℝ) = (b ^ (3 : ℕ))⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hb_pos.le, Real.rpow_natCast]
  rw [har, hbr]
  dsimp [a, b]
  ring

/-- Uniform M-test bound on `[n, n+1]` for `1 ≤ s.re`: `≤ (1 / 120) * (n ^ 4)⁻¹`. -/
lemma norm_B3_intervalIntegral_le_inv_pow4 {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hre : 1 ≤ s.re) :
    ‖∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (B3_poly (x - n) : ℂ) * (x : ℂ) ^ (-s - 3)‖ ≤
      (1 / 120 : ℝ) * ((n : ℝ) ^ (4 : ℕ))⁻¹ := by
  let a : ℝ := (n : ℝ)
  let b : ℝ := ((n + 1 : ℕ) : ℝ)
  have ha1 : 1 ≤ a := by dsimp [a]; exact_mod_cast hn
  have hbound : ∀ x ∈ Set.Ioc a b,
      ‖(B3_poly (x - a) : ℂ) * (x : ℂ) ^ (-s - 3)‖ ≤ (1 / 120 : ℝ) * ((n : ℝ) ^ (4 : ℕ))⁻¹ := by
    intro x hx
    have hax : a ≤ x := hx.1.le
    have hx1 : 1 ≤ x := ha1.trans hax
    have hx_pos : 0 < x := by linarith
    have hu0 : 0 ≤ x - a := by linarith [hx.1]
    have hu1 : x - a ≤ 1 := by
      dsimp [a, b] at hx ⊢; push_cast at hx; linarith [hx.2]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    have hB3 : |B3_poly (x - a)| ≤ 1 / 120 := abs_B3_poly_le hu0 hu1
    have hre_exp : (-s - 3).re ≤ -4 := by
      simp only [sub_re, neg_re]
      change -s.re - 3 ≤ -4; linarith
    have hrpow1 : x ^ (-s - 3).re ≤ x ^ (-4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 hre_exp
    have hrpow2 : x ^ (-4 : ℝ) ≤ (a ^ (4 : ℕ))⁻¹ := by
      have hx4 : x ^ (-4 : ℝ) = (x ^ (4 : ℕ))⁻¹ := by
        rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le, Real.rpow_natCast]
      rw [hx4]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) hax 4)
    exact mul_le_mul hB3 (hrpow1.trans hrpow2) (by positivity) (by norm_num)
  have hIoc_eq : Set.uIoc a b = Set.Ioc a b := Set.uIoc_of_le (by dsimp [a, b]; norm_num)
  have hconst := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (C := (1 / 120 : ℝ) * ((n : ℝ) ^ (4 : ℕ))⁻¹)
    (fun x hx => hbound x (hIoc_eq ▸ hx))
  have hba : |b - a| = 1 := by
    dsimp [a, b]; push_cast; norm_num
  rw [hba, mul_one] at hconst
  exact hconst

/-! ### Euler–Maclaurin formula for `Re s > 1` and continuation to `Re s = 1` -/

private lemma tendsto_nat_cpow_zero {N : ℕ} {c : ℂ} (hc : c.re < 0) :
    Tendsto (fun M : ℕ => ((N + M : ℕ) : ℂ) ^ c) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : ∀ M : ℕ, ‖((N + M : ℕ) : ℂ) ^ c‖ =
      if N + M = 0 then 0 else ((N + M : ℕ) : ℝ) ^ c.re := by
    intro M
    split_ifs with h0
    · rw [h0, Nat.cast_zero,
        Complex.zero_cpow (fun hc0 => by rw [hc0, zero_re] at hc; linarith), norm_zero]
    · have hpos : (0 : ℝ) < ((N + M : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  have hev : ∀ᶠ M : ℕ in atTop, ‖((N + M : ℕ) : ℂ) ^ c‖ = ((N + M : ℕ) : ℝ) ^ c.re := by
    refine Filter.eventually_atTop.2 ⟨1, fun M _ => ?_⟩
    rw [hnorm, ite_eq_right_iff]
    intro h0; exfalso; omega
  refine (tendsto_congr' hev).2 ?_
  have hr : Tendsto (fun x : ℝ => x ^ c.re) atTop (𝓝 0) := by
    simpa using tendsto_rpow_neg_atTop (neg_pos.mpr hc)
  have hadd : (fun M : ℕ => ((N + M : ℕ) : ℝ) ^ c.re) =
      (fun M : ℕ => ((M + N : ℕ) : ℝ) ^ c.re) := by
    funext M; rw [add_comm]
  rw [hadd]
  exact hr.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N))

private noncomputable def B3_tail_term (N k : ℕ) (s : ℂ) : ℂ :=
  ∫ x in ((N + k : ℕ) : ℝ)..((N + k + 1 : ℕ) : ℝ),
    (B3_poly (x - (N + k : ℕ)) : ℂ) * (x : ℂ) ^ (-s - 3)

private lemma summable_B3_tail {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hre : 1 ≤ s.re) :
    Summable (fun k : ℕ => B3_tail_term N k s) := by
  have hdom : Summable (fun k : ℕ => (1 / 120 : ℝ) * (((N + k : ℕ) : ℝ) ^ (4 : ℕ))⁻¹) := by
    refine Summable.mul_left _ ?_
    have h4 : Summable (fun n : ℕ => ((n : ℝ) ^ (4 : ℕ))⁻¹) :=
      Real.summable_nat_pow_inv.2 (by norm_num)
    simpa only [add_comm N] using (summable_nat_add_iff N).2 h4
  refine Summable.of_norm_bounded hdom ?_
  intro k
  exact norm_B3_intervalIntegral_le_inv_pow4 (by omega) hre

private lemma riemannZeta_partial_eq_B3 {N M : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs1 : s ≠ 1) (hs0 : s ≠ 0) (hsm1 : s ≠ -1) (hsm2 : s ≠ -2) :
    (∑ n ∈ Finset.Icc 1 (N + M - 1), (n : ℂ) ^ (-s)) =
      (∑ n ∈ Finset.Icc 1 (N - 1), (n : ℂ) ^ (-s)) +
      (1 / 2 : ℂ) * (N : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1) +
      (s / 12) * (N : ℂ) ^ (-s - 1) -
      (1 / 2 : ℂ) * ((N + M : ℕ) : ℂ) ^ (-s) -
      ((N + M : ℕ) : ℂ) ^ (1 - s) / (s - 1) -
      (s / 12) * ((N + M : ℕ) : ℂ) ^ (-s - 1) -
      s * (s + 1) * (s + 2) *
        ∑ k ∈ Finset.range M,
          ∫ x in ((N + k : ℕ) : ℝ)..((N + k + 1 : ℕ) : ℝ),
            (B3_poly (x - (N + k : ℕ)) : ℂ) * (x : ℂ) ^ (-s - 3) := by
  induction M with
  | zero =>
    simp only [add_zero, Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero]
    ring
  | succ M ih =>
    have hsplit_lhs : Finset.Icc 1 (N + (M + 1) - 1) =
        insert (N + M) (Finset.Icc 1 (N + M - 1)) := by
      ext n; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot_lhs : N + M ∉ Finset.Icc 1 (N + M - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit_lhs, Finset.sum_insert hnot_lhs, ih, Finset.sum_range_succ]
    have hstep := euler_maclaurin_step_B3 (n := N + M) (by omega) hs1 hs0 hsm1 hsm2
    have h1ms : ((N + (M + 1) : ℕ) : ℂ) ^ (1 - s) / (s - 1) =
        -(((N + (M + 1) : ℕ) : ℂ) ^ (1 - s) / (1 - s)) := by
      rw [show s - 1 = -(1 - s) by ring, div_neg]
    have h1ms2 : ((N + M : ℕ) : ℂ) ^ (1 - s) / (s - 1) =
        -(((N + M : ℕ) : ℂ) ^ (1 - s) / (1 - s)) := by
      rw [show s - 1 = -(1 - s) by ring, div_neg]
    have hcast : ((N + (M + 1) : ℕ) : ℂ) = ((N + M : ℕ) : ℂ) + 1 := by
      push_cast; ring
    have hstep'' :
        (1 / 2 : ℂ) * (((N + (M + 1) : ℕ) : ℂ) ^ (-s) + ((N + M : ℕ) : ℂ) ^ (-s)) +
          (s / 12) * (((N + (M + 1) : ℕ) : ℂ) ^ (-s - 1) - ((N + M : ℕ) : ℂ) ^ (-s - 1)) =
        (((N + (M + 1) : ℕ) : ℂ) ^ (1 - s) - ((N + M : ℕ) : ℂ) ^ (1 - s)) / (1 - s) -
          s * (s + 1) * (s + 2) *
            ∫ x in ((N + M : ℕ) : ℝ)..((N + M + 1 : ℕ) : ℝ),
              (B3_poly (x - (N + M : ℕ)) : ℂ) * (x : ℂ) ^ (-s - 3) := by
      rw [hcast]
      simpa only [Nat.cast_add] using hstep
    linear_combination hstep'' + h1ms - h1ms2

/-- Exact 3rd-order Euler–Maclaurin formula for `riemannZeta s` when `1 < s.re`. -/
theorem riemannZeta_eq_B3_of_one_lt_re {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s =
      (∑ n ∈ Finset.Icc 1 (N - 1), (n : ℂ) ^ (-s)) +
      (1 / 2 : ℂ) * (N : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1) +
      (s / 12) * (N : ℂ) ^ (-s - 1) -
      s * (s + 1) * (s + 2) *
        ∑' k : ℕ, ∫ x in ((N + k : ℕ) : ℝ)..((N + k + 1 : ℕ) : ℝ),
          (B3_poly (x - (N + k : ℕ)) : ℂ) * (x : ℂ) ^ (-s - 3) := by
  have hs1 : s ≠ 1 := fun h => by rw [h, one_re] at hs; linarith
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; linarith
  have hsm1 : s ≠ -1 := fun h => by rw [h, neg_re, one_re] at hs; linarith
  have hsm2 : s ≠ -2 := fun h => by
    rw [h, neg_re] at hs; norm_num at hs
  have h_sum_lim :
      Tendsto (fun M : ℕ => ∑ n ∈ Finset.Icc 1 (N + M - 1), (n : ℂ) ^ (-s))
        atTop (𝓝 (riemannZeta s)) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs]
    have hsumm : Summable (fun n : ℕ => 1 / (n : ℂ) ^ s) := by
      have hr : Summable (fun n : ℕ => ((n : ℝ) ^ s.re)⁻¹) :=
        Real.summable_nat_rpow_inv.2 hs
      refine Summable.of_norm_bounded hr fun n => ?_
      by_cases hn : n = 0
      · subst hn
        simp only [Nat.cast_zero]
        rw [Complex.zero_cpow hs0, div_zero, norm_zero,
          Real.zero_rpow (by linarith), inv_zero]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        rw [one_div, norm_inv, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
    have htend : Tendsto (fun K : ℕ => ∑ n ∈ Finset.range K, 1 / (n : ℂ) ^ s)
        atTop (𝓝 (∑' n : ℕ, 1 / (n : ℂ) ^ s)) :=
      hsumm.hasSum.tendsto_sum_nat
    have heq : ∀ M : ℕ,
        ∑ n ∈ Finset.Icc 1 (N + M - 1), (n : ℂ) ^ (-s) =
          ∑ n ∈ Finset.range (N + M), 1 / (n : ℂ) ^ s := by
      intro M
      have hNM : 1 ≤ N + M := by omega
      have hrange : Finset.range (N + M) = insert 0 (Finset.Icc 1 (N + M - 1)) := by
        ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have h0not : (0 : ℕ) ∉ Finset.Icc 1 (N + M - 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert h0not]
      have hz0 : 1 / ((0 : ℕ) : ℂ) ^ s = 0 := by simp [Complex.zero_cpow hs0]
      rw [hz0, zero_add]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      rw [one_div, Complex.cpow_neg]
    have hadd_sum :
        (fun M : ℕ => ∑ n ∈ Finset.range (N + M), 1 / (n : ℂ) ^ s) =
        (fun M : ℕ => ∑ n ∈ Finset.range (M + N), 1 / (n : ℂ) ^ s) := by
      funext M; rw [add_comm]
    simp_rw [heq]
    rw [hadd_sum]
    exact htend.comp (tendsto_add_atTop_nat N)
  have ht1 : Tendsto (fun M : ℕ => (1 / 2 : ℂ) * ((N + M : ℕ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_nat_cpow_zero (N := N) (by simp; linarith))
  have ht2 : Tendsto (fun M : ℕ => ((N + M : ℕ) : ℂ) ^ (1 - s) / (s - 1)) atTop (𝓝 0) := by
    simpa using (tendsto_nat_cpow_zero (N := N) (by simp; linarith)).div_const (s - 1)
  have ht3 : Tendsto (fun M : ℕ => (s / 12) * ((N + M : ℕ) : ℂ) ^ (-s - 1)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_nat_cpow_zero (N := N) (by simp; linarith))
  have ht4 : Tendsto
      (fun M : ℕ => s * (s + 1) * (s + 2) *
        ∑ k ∈ Finset.range M,
          ∫ x in ((N + k : ℕ) : ℝ)..((N + k + 1 : ℕ) : ℝ),
            (B3_poly (x - (N + k : ℕ)) : ℂ) * (x : ℂ) ^ (-s - 3))
      atTop
      (𝓝 (s * (s + 1) * (s + 2) *
        ∑' k : ℕ, ∫ x in ((N + k : ℕ) : ℝ)..((N + k + 1 : ℕ) : ℝ),
          (B3_poly (x - (N + k : ℕ)) : ℂ) * (x : ℂ) ^ (-s - 3))) := by
    have hsumm_tail := summable_B3_tail hN hs.le
    dsimp only [B3_tail_term] at hsumm_tail
    exact tendsto_const_nhds.mul hsumm_tail.hasSum.tendsto_sum_nat
  have hrhs : Tendsto (fun M : ℕ =>
      (∑ n ∈ Finset.Icc 1 (N - 1), (n : ℂ) ^ (-s)) +
      (1 / 2 : ℂ) * (N : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1) +
      (s / 12) * (N : ℂ) ^ (-s - 1) -
      (1 / 2 : ℂ) * ((N + M : ℕ) : ℂ) ^ (-s) -
      ((N + M : ℕ) : ℂ) ^ (1 - s) / (s - 1) -
      (s / 12) * ((N + M : ℕ) : ℂ) ^ (-s - 1) -
      s * (s + 1) * (s + 2) *
        ∑ k ∈ Finset.range M,
          ∫ x in ((N + k : ℕ) : ℝ)..((N + k + 1 : ℕ) : ℝ),
            (B3_poly (x - (N + k : ℕ)) : ℂ) * (x : ℂ) ^ (-s - 3))
      atTop
      (𝓝 ((∑ n ∈ Finset.Icc 1 (N - 1), (n : ℂ) ^ (-s)) +
        (1 / 2 : ℂ) * (N : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1) +
        (s / 12) * (N : ℂ) ^ (-s - 1) -
        s * (s + 1) * (s + 2) *
          ∑' k : ℕ, ∫ x in ((N + k : ℕ) : ℝ)..((N + k + 1 : ℕ) : ℝ),
            (B3_poly (x - (N + k : ℕ)) : ℂ) * (x : ℂ) ^ (-s - 3))) := by
    have h0 : Tendsto (fun _ : ℕ =>
        (∑ n ∈ Finset.Icc 1 (N - 1), (n : ℂ) ^ (-s)) +
        (1 / 2 : ℂ) * (N : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1) +
        (s / 12) * (N : ℂ) ^ (-s - 1)) atTop (𝓝 (
        (∑ n ∈ Finset.Icc 1 (N - 1), (n : ℂ) ^ (-s)) +
        (1 / 2 : ℂ) * (N : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1) +
        (s / 12) * (N : ℂ) ^ (-s - 1))) := tendsto_const_nhds
    have h := (((h0.sub ht1).sub ht2).sub ht3).sub ht4
    simpa only [sub_zero] using h
  have hcongr : (fun M : ℕ => ∑ n ∈ Finset.Icc 1 (N + M - 1), (n : ℂ) ^ (-s)) =
      (fun M : ℕ =>
        (∑ n ∈ Finset.Icc 1 (N - 1), (n : ℂ) ^ (-s)) +
        (1 / 2 : ℂ) * (N : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1) +
        (s / 12) * (N : ℂ) ^ (-s - 1) -
        (1 / 2 : ℂ) * ((N + M : ℕ) : ℂ) ^ (-s) -
        ((N + M : ℕ) : ℂ) ^ (1 - s) / (s - 1) -
        (s / 12) * ((N + M : ℕ) : ℂ) ^ (-s - 1) -
        s * (s + 1) * (s + 2) *
          ∑ k ∈ Finset.range M,
            ∫ x in ((N + k : ℕ) : ℝ)..((N + k + 1 : ℕ) : ℝ),
              (B3_poly (x - (N + k : ℕ)) : ℂ) * (x : ℂ) ^ (-s - 3)) :=
    funext (fun M => riemannZeta_partial_eq_B3 hN hs1 hs0 hsm1 hsm2)
  rw [hcongr] at h_sum_lim
  exact tendsto_nhds_unique h_sum_lim hrhs

private lemma continuousOn_B3_integral {N k : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    ContinuousOn (fun σ : ℝ => B3_tail_term N k ((σ : ℂ) + t * I)) (Set.Icc 1 2) := by
  let a : ℝ := ((N + k : ℕ) : ℝ)
  let b : ℝ := ((N + k + 1 : ℕ) : ℝ)
  have hab : a ≤ b := by dsimp [a, b]; norm_num
  have ha1 : 1 ≤ a := by dsimp [a]; exact_mod_cast (by omega : 1 ≤ N + k)
  change ContinuousOn
    (fun σ : ℝ => ∫ x in a..b, (B3_poly (x - a) : ℂ) * (x : ℂ) ^ (-((σ : ℂ) + t * I) - 3))
    (Set.Icc 1 2)
  simp_rw [intervalIntegral.integral_of_le hab]
  refine MeasureTheory.continuousOn_of_dominated
      (bound := fun _ => (1 / 120 : ℝ)) ?_ ?_ ?_ ?_
  · intro σ _
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    have hB3 : Continuous (fun x : ℝ => (B3_poly (x - a) : ℂ)) :=
      Complex.continuous_ofReal.comp (by dsimp [B3_poly]; fun_prop)
    have hcpow : ContinuousOn
        (fun x : ℝ => (x : ℂ) ^ (-((σ : ℂ) + t * I) - 3)) (Set.Ioc a b) := by
      intro x hx
      have hx_ne : x ≠ 0 := by linarith [ha1, hx.1]
      exact (continuousAt_ofReal_cpow_const x (-((σ : ℂ) + t * I) - 3)
        (Or.inr hx_ne)).continuousWithinAt
    exact hB3.continuousOn.mul hcpow
  · intro σ hσ
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun x hx => ?_
    have hx1 : 1 ≤ x := ha1.trans hx.1.le
    have hx_pos : 0 < x := by linarith
    have hu0 : 0 ≤ x - a := by linarith [hx.1]
    have hu1 : x - a ≤ 1 := by
      dsimp [a, b] at hx ⊢; push_cast at hx ⊢; linarith [hx.2]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    have hB3 : |B3_poly (x - a)| ≤ 1 / 120 := abs_B3_poly_le hu0 hu1
    have hre_nonpos : (-((σ : ℂ) + t * I) - 3).re ≤ 0 := by
      simp only [sub_re, neg_re, add_re, Complex.ofReal_re, mul_re, I_re, mul_zero,
        Complex.ofReal_im, I_im, mul_one, sub_zero, add_zero, Complex.re_ofNat]
      linarith [hσ.1]
    have hrpow : x ^ (-((σ : ℂ) + t * I) - 3).re ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx1 hre_nonpos
    calc |B3_poly (x - a)| * x ^ (-((σ : ℂ) + t * I) - 3).re
        ≤ (1 / 120) * 1 := mul_le_mul hB3 hrpow (by positivity) (by norm_num)
      _ = 1 / 120 := mul_one _
  · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  · rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun x hx => ?_
    have hx_pos : 0 < x := by linarith [ha1, hx.1]
    refine continuousOn_const.mul ?_
    intro σ _
    have h_slit : (x : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using hx_pos))
    have hexp_cont : ContinuousAt (fun u : ℝ => -((u : ℂ) + t * I) - 3) σ :=
      ((Complex.continuous_ofReal.continuousAt.add continuousAt_const).neg).sub continuousAt_const
    exact (continuousAt_const.cpow hexp_cont h_slit).continuousWithinAt

/-- Euler–Maclaurin `B3` formula on the 1-line `s = 1 + t * I` (`t ≠ 0`). -/
theorem riemannZeta_one_add_mul_I_eq_B3 {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ≠ 0) :
    riemannZeta (1 + t * I) =
      (∑ n ∈ Finset.Icc 1 (N - 1), (n : ℂ) ^ (-(1 + t * I))) +
      (N : ℂ) ^ (-(t * I)) * (1 / (2 * (N : ℂ)) + 1 / (t * I) + (1 + t * I) / (12 * (N : ℂ) ^ 2)) -
      (1 + t * I) * (2 + t * I) * (3 + t * I) *
        ∑' k : ℕ, ∫ x in ((N + k : ℕ) : ℝ)..((N + k + 1 : ℕ) : ℝ),
          (B3_poly (x - (N + k : ℕ)) : ℂ) * (x : ℂ) ^ (-(1 + t * I) - 3) := by
  let F : ℝ → ℂ := fun σ =>
    let s : ℂ := (σ : ℂ) + t * I
    (∑ n ∈ Finset.Icc 1 (N - 1), (n : ℂ) ^ (-s)) +
    (1 / 2 : ℂ) * (N : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1) +
    (s / 12) * (N : ℂ) ^ (-s - 1) -
    s * (s + 1) * (s + 2) * ∑' k : ℕ, B3_tail_term N k s
  have hF_eq : ∀ σ ∈ Set.Ioo (1 : ℝ) 2, riemannZeta ((σ : ℂ) + t * I) = F σ := by
    intro σ hσ
    exact riemannZeta_eq_B3_of_one_lt_re hN (by simp [hσ.1])
  have hF_cont : ContinuousOn F (Set.Icc 1 2) := by
    have hs_cont : Continuous (fun σ : ℝ => (σ : ℂ) + t * I) :=
      Complex.continuous_ofReal.add continuous_const
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN_slit : (N : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using hN_pos))
    have hcpow_cont : ∀ g : ℝ → ℂ, Continuous g →
        ContinuousOn (fun σ : ℝ => (N : ℂ) ^ (g σ)) (Set.Icc 1 2) :=
      fun _ hg => continuousOn_const.cpow hg.continuousOn (fun _ _ => hN_slit)
    have hsum_cont : ContinuousOn
        (fun σ : ℝ => ∑ n ∈ Finset.Icc 1 (N - 1), (n : ℂ) ^ (-((σ : ℂ) + t * I)))
        (Set.Icc 1 2) := by
      refine continuousOn_finsetSum _ fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn_slit : (n : ℂ) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using hn_pos))
      exact continuousOn_const.cpow hs_cont.neg.continuousOn (fun _ _ => hn_slit)
    have hden_ne : ∀ σ ∈ Set.Icc (1 : ℝ) 2, ((σ : ℂ) + t * I) - 1 ≠ 0 := by
      intro σ _ h
      have him : t = 0 := by
        simpa using congrArg Complex.im h
      exact ht him
    have htsum_cont : ContinuousOn
        (fun σ : ℝ => ∑' k : ℕ, B3_tail_term N k ((σ : ℂ) + t * I)) (Set.Icc 1 2) := by
      refine continuousOn_tsum
        (u := fun k : ℕ => (1 / 120 : ℝ) * (((N + k : ℕ) : ℝ) ^ (4 : ℕ))⁻¹)
        (fun k => continuousOn_B3_integral hN t) ?_ ?_
      · refine Summable.mul_left _ ?_
        have h4 : Summable (fun n : ℕ => ((n : ℝ) ^ (4 : ℕ))⁻¹) :=
          Real.summable_nat_pow_inv.2 (by norm_num)
        simpa only [add_comm N] using (summable_nat_add_iff N).2 h4
      · intro k σ hσ
        exact norm_B3_intervalIntegral_le_inv_pow4 (by omega) (by simp [hσ.1])
    have ht1 : ContinuousOn (fun σ : ℝ => (1 / 2 : ℂ) * (N : ℂ) ^ (-((σ : ℂ) + t * I)))
        (Set.Icc 1 2) :=
      continuousOn_const.mul (hcpow_cont _ hs_cont.neg)
    have ht2 : ContinuousOn
        (fun σ : ℝ => (N : ℂ) ^ (1 - ((σ : ℂ) + t * I)) / (((σ : ℂ) + t * I) - 1))
        (Set.Icc 1 2) :=
      (hcpow_cont _ (continuous_const.sub hs_cont)).div
        (hs_cont.continuousOn.sub continuousOn_const) hden_ne
    have ht3 : ContinuousOn
        (fun σ : ℝ => (((σ : ℂ) + t * I) / 12) * (N : ℂ) ^ (-((σ : ℂ) + t * I) - 1))
        (Set.Icc 1 2) :=
      (hs_cont.continuousOn.div_const 12).mul (hcpow_cont _ (hs_cont.neg.sub continuous_const))
    have ht4 : ContinuousOn
        (fun σ : ℝ => ((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1) * ((σ : ℂ) + t * I + 2) *
          ∑' k : ℕ, B3_tail_term N k ((σ : ℂ) + t * I))
        (Set.Icc 1 2) :=
      ((hs_cont.continuousOn.mul (hs_cont.continuousOn.add continuousOn_const)).mul
        (hs_cont.continuousOn.add continuousOn_const)).mul htsum_cont
    exact (((hsum_cont.add ht1).add ht2).add ht3).sub ht4
  have hmem : Set.Icc (1 : ℝ) 2 ∈ 𝓝[>] (1 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)) Set.Ioo_subset_Icc_self
  have hF_tendsto : Tendsto F (𝓝[>] 1) (𝓝 (F 1)) :=
    (hF_cont 1 ⟨le_rfl, by norm_num⟩).mono_left (nhdsWithin_le_iff.2 hmem)
  have hs_ne_1 : (1 : ℂ) + t * I ≠ 1 := by
    intro h
    have him : t = 0 := by
      simpa using congrArg Complex.im h
    exact ht him
  have hline : Continuous (fun σ : ℝ => (σ : ℂ) + t * I) :=
    Complex.continuous_ofReal.add continuous_const
  have hzeta_cont : ContinuousAt (fun σ : ℝ => riemannZeta ((σ : ℂ) + t * I)) 1 :=
    ContinuousAt.comp (f := fun σ : ℝ => (σ : ℂ) + t * I) (g := riemannZeta)
      (by simpa using (differentiableAt_riemannZeta hs_ne_1).continuousAt) hline.continuousAt
  have hzeta_tendsto :
      Tendsto (fun σ : ℝ => riemannZeta ((σ : ℂ) + t * I)) (𝓝[>] 1)
        (𝓝 (riemannZeta (1 + t * I))) := by
    simpa using hzeta_cont.continuousWithinAt.tendsto
  have hev : ∀ᶠ (σ : ℝ) in 𝓝[>] (1 : ℝ), riemannZeta ((σ : ℂ) + t * I) = F σ :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)) hF_eq
  have hzeta_eq_F1 : riemannZeta (1 + t * I) = F 1 :=
    tendsto_nhds_unique (hzeta_tendsto.congr' hev) hF_tendsto
  rw [hzeta_eq_F1]
  dsimp [F, B3_tail_term]
  push_cast
  have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hp1 : (N : ℂ) ^ (-(1 + (t : ℂ) * I)) = (N : ℂ) ^ (-((t : ℂ) * I)) / (N : ℂ) := by
    rw [show -(1 + (t : ℂ) * I) = -((t : ℂ) * I) + (-1 : ℂ) by ring,
      Complex.cpow_add _ _ hN_ne, Complex.cpow_neg_one, div_eq_mul_inv]
  have hp2 : (N : ℂ) ^ (1 - (1 + (t : ℂ) * I)) = (N : ℂ) ^ (-((t : ℂ) * I)) := by
    congr 1; ring
  have hp3 : (N : ℂ) ^ (-(1 + (t : ℂ) * I) - 1) =
      (N : ℂ) ^ (-((t : ℂ) * I)) / (N : ℂ) ^ 2 := by
    rw [show -(1 + (t : ℂ) * I) - 1 = -((t : ℂ) * I) + (-((2 : ℕ) : ℂ)) by push_cast; ring,
      Complex.cpow_add _ _ hN_ne, Complex.cpow_neg (N : ℂ) ((2 : ℕ) : ℂ),
      Complex.cpow_natCast, div_eq_mul_inv]
  have h123 : (1 + (t : ℂ) * I + 1) = 2 + (t : ℂ) * I ∧
      (1 + (t : ℂ) * I + 2) = 3 + (t : ℂ) * I ∧
      (1 + (t : ℂ) * I - 1) = (t : ℂ) * I := by
    refine ⟨by ring, by ring, by ring⟩
  rw [hp1, hp2, hp3, h123.1, h123.2.1, h123.2.2]
  ring

/-! ### Primary `B3` norm inequalities -/

/-- Sharp `B3` Euler–Maclaurin bound on `‖ζ(1 + it) - ∑_{n=1}^{N-1} n^{-1-it}‖`. -/
theorem norm_riemannZeta_sub_sum_le_B3 {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    ‖riemannZeta (1 + t * I) - ∑ n ∈ Finset.Icc 1 (N - 1), (n : ℂ) ^ (-(1 + t * I))‖ ≤
      ‖(1 / (2 * (N : ℂ)) + 1 / (t * I) + (1 + t * I) / (12 * (N : ℂ) ^ 2) : ℂ)‖ +
      Real.sqrt (1 + t ^ 2) * Real.sqrt (4 + t ^ 2) * Real.sqrt (9 + t ^ 2) /
        (360 * (N : ℝ) ^ 3) := by
  rw [riemannZeta_one_add_mul_I_eq_B3 hN ht.ne']
  have hsub :
      (∑ n ∈ Finset.Icc 1 (N - 1), (n : ℂ) ^ (-(1 + t * I))) +
        (N : ℂ) ^ (-(t * I)) *
          (1 / (2 * (N : ℂ)) + 1 / (t * I) + (1 + t * I) / (12 * (N : ℂ) ^ 2)) -
        (1 + t * I) * (2 + t * I) * (3 + t * I) *
          (∑' k : ℕ, ∫ x in ((N + k : ℕ) : ℝ)..((N + k + 1 : ℕ) : ℝ),
            (B3_poly (x - (N + k : ℕ)) : ℂ) * (x : ℂ) ^ (-(1 + t * I) - 3)) -
        ∑ n ∈ Finset.Icc 1 (N - 1), (n : ℂ) ^ (-(1 + t * I)) =
      (N : ℂ) ^ (-(t * I)) *
        (1 / (2 * (N : ℂ)) + 1 / (t * I) + (1 + t * I) / (12 * (N : ℂ) ^ 2)) -
      (1 + t * I) * (2 + t * I) * (3 + t * I) *
        (∑' k : ℕ, ∫ x in ((N + k : ℕ) : ℝ)..((N + k + 1 : ℕ) : ℝ),
          (B3_poly (x - (N + k : ℕ)) : ℂ) * (x : ℂ) ^ (-(1 + t * I) - 3)) := by
    ring
  rw [hsub]
  refine (norm_sub_le _ _).trans ?_
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_pow_norm : ‖(N : ℂ) ^ (-(t * I))‖ = 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos]
    simp [Real.rpow_zero]
  have h1t : ‖(1 : ℂ) + t * I‖ = Real.sqrt (1 + t ^ 2) := by
    simpa using Complex.norm_add_mul_I 1 t
  have h2t : ‖(2 : ℂ) + t * I‖ = Real.sqrt (4 + t ^ 2) := by
    have h := Complex.norm_add_mul_I 2 t
    norm_num at h
    simpa using h
  have h3t : ‖(3 : ℂ) + t * I‖ = Real.sqrt (9 + t ^ 2) := by
    have h := Complex.norm_add_mul_I 3 t
    norm_num at h
    simpa using h
  have hpoly_norm : ‖(1 + (t : ℂ) * I) * (2 + t * I) * (3 + t * I)‖ =
      Real.sqrt (1 + t ^ 2) * Real.sqrt (4 + t ^ 2) * Real.sqrt (9 + t ^ 2) := by
    rw [norm_mul, norm_mul, h1t, h2t, h3t]
  let f : ℕ → ℂ := fun k =>
    ∫ x in ((N + k : ℕ) : ℝ)..((N + k + 1 : ℕ) : ℝ),
      (B3_poly (x - (N + k : ℕ)) : ℂ) * (x : ℂ) ^ (-(1 + t * I) - 3)
  have hsumm_norm : Summable (fun k : ℕ => ‖f k‖) := by
    have hdom : Summable (fun k : ℕ => (1 / 120 : ℝ) * (((N + k : ℕ) : ℝ) ^ (4 : ℕ))⁻¹) := by
      refine Summable.mul_left _ ?_
      have h4 : Summable (fun n : ℕ => ((n : ℝ) ^ (4 : ℕ))⁻¹) :=
        Real.summable_nat_pow_inv.2 (by norm_num)
      simpa only [add_comm N] using (summable_nat_add_iff N).2 h4
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdom
    exact norm_B3_intervalIntegral_le_inv_pow4 (by omega) (by simp)
  have htail_le : ‖∑' k : ℕ, f k‖ ≤ 1 / (360 * (N : ℝ) ^ 3) := by
    refine (norm_tsum_le_tsum_norm hsumm_norm).trans ?_
    refine le_of_tendsto_of_tendsto hsumm_norm.hasSum.tendsto_sum_nat tendsto_const_nhds ?_
    refine Filter.Eventually.of_forall fun M => ?_
    have hsum_le : ∑ k ∈ Finset.range M, ‖f k‖ ≤
        ∑ k ∈ Finset.range M,
          ((1 / 360 : ℝ) * (((N + k : ℕ) : ℝ) ^ (3 : ℕ))⁻¹ -
            (1 / 360 : ℝ) * (((N + (k + 1) : ℕ) : ℝ) ^ (3 : ℕ))⁻¹) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hb := norm_B3_intervalIntegral_le (n := N + k) (by omega) (s := 1 + t * I) (by simp)
      refine hb.trans_eq ?_
      rw [show N + k + 1 = N + (k + 1) by omega]
      ring
    have htelescope : ∑ k ∈ Finset.range M,
          ((1 / 360 : ℝ) * (((N + k : ℕ) : ℝ) ^ (3 : ℕ))⁻¹ -
            (1 / 360 : ℝ) * (((N + (k + 1) : ℕ) : ℝ) ^ (3 : ℕ))⁻¹) =
        (1 / 360 : ℝ) * (((N : ℝ) ^ (3 : ℕ))⁻¹ - (((N + M : ℕ) : ℝ) ^ (3 : ℕ))⁻¹) := by
      clear hsum_le
      induction M with
      | zero => simp
      | succ M ih => rw [Finset.sum_range_succ, ih]; ring
    have hnonneg : 0 ≤ (((N + M : ℕ) : ℝ) ^ (3 : ℕ))⁻¹ := by positivity
    have hfinal : (1 / 360 : ℝ) * (((N : ℝ) ^ (3 : ℕ))⁻¹ - (((N + M : ℕ) : ℝ) ^ (3 : ℕ))⁻¹) ≤
        1 / (360 * (N : ℝ) ^ 3) := by
      have h1 : (1 / 360 : ℝ) * ((N : ℝ) ^ (3 : ℕ))⁻¹ = 1 / (360 * (N : ℝ) ^ 3) := by ring
      nlinarith
    exact hsum_le.trans (htelescope.le.trans hfinal)
  rw [norm_mul, hN_pow_norm, one_mul, norm_mul, hpoly_norm]
  have hprod_nonneg :
      0 ≤ Real.sqrt (1 + t ^ 2) * Real.sqrt (4 + t ^ 2) * Real.sqrt (9 + t ^ 2) := by
    positivity
  have hterm2 := mul_le_mul_of_nonneg_left htail_le hprod_nonneg
  have hdiv_eq :
      Real.sqrt (1 + t ^ 2) * Real.sqrt (4 + t ^ 2) * Real.sqrt (9 + t ^ 2) *
          (1 / (360 * (N : ℝ) ^ 3)) =
      Real.sqrt (1 + t ^ 2) * Real.sqrt (4 + t ^ 2) * Real.sqrt (9 + t ^ 2) /
        (360 * (N : ℝ) ^ 3) := by
    ring
  linarith

/-- Crude triangle-inequality `B3` bound on `‖ζ(1 + it) - ∑_{n=1}^{N-1} n^{-1-it}‖`. -/
theorem norm_riemannZeta_le_B3_crude {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    ‖riemannZeta (1 + t * I) - ∑ n ∈ Finset.Icc 1 (N - 1), (n : ℂ) ^ (-(1 + t * I))‖ ≤
      1 / (2 * (N : ℝ)) + 1 / t + Real.sqrt (1 + t ^ 2) / (12 * (N : ℝ) ^ 2) +
      Real.sqrt (1 + t ^ 2) * Real.sqrt (4 + t ^ 2) * Real.sqrt (9 + t ^ 2) /
        (360 * (N : ℝ) ^ 3) := by
  refine (norm_riemannZeta_sub_sum_le_B3 hN ht).trans ?_
  have hbd :
      ‖(1 / (2 * (N : ℂ)) + 1 / (t * I) + (1 + t * I) / (12 * (N : ℂ) ^ 2) : ℂ)‖ ≤
      1 / (2 * (N : ℝ)) + 1 / t + Real.sqrt (1 + t ^ 2) / (12 * (N : ℝ) ^ 2) := by
    have h1 : ‖(1 : ℂ) / (2 * (N : ℂ))‖ = 1 / (2 * (N : ℝ)) := by
      rw [one_div, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_natCast, one_div]
    have h2 : ‖(1 : ℂ) / ((t : ℂ) * I)‖ = 1 / t := by
      rw [one_div, norm_inv, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg ht.le, one_div]
    have h3 : ‖(1 + (t : ℂ) * I) / (12 * (N : ℂ) ^ 2)‖ =
        Real.sqrt (1 + t ^ 2) / (12 * (N : ℝ) ^ 2) := by
      rw [norm_div, show (1 : ℂ) + (t : ℂ) * I = ((1 : ℝ) : ℂ) + (t : ℂ) * I by norm_num,
        Complex.norm_add_mul_I, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_natCast]
      norm_num
    have htri1 := norm_add_le (1 / (2 * (N : ℂ)) + 1 / ((t : ℂ) * I))
      ((1 + (t : ℂ) * I) / (12 * (N : ℂ) ^ 2))
    have htri2 := norm_add_le (1 / (2 * (N : ℂ))) (1 / ((t : ℂ) * I))
    linarith
  linarith

end Patel
