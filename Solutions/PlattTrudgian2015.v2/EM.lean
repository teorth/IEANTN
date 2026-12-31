/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenzhuo Zhao, Teddy Tennant
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Order-6 Euler–Maclaurin representation for `riemannZeta`

Adapted from `Hiary2016.v1/Hiary/EulerMaclaurin6.lean` with a weighted first block.

Extends the `Schoenfeld1976Numerics.v1` order-4 Euler–Maclaurin pattern to order 6 on the open
convex half-strip `QP0 := {z : ℂ | -(1 / 2 : ℝ) < z.re ∧ 0 < z.im}`, using the non-negative
order-6 kernel
`k6 a t = -((t - a)^2 * (a + 1 - t)^2 * ((t - a)^2 - (t - a) - 1 / 2)) / 720`
with `∫ t in a..a + 1, k6 a t = 1 / 30240`.

On `[1, 2]` the fifth power of the secant line to `1/t` bounds the decay factor.
Integrating this polynomial against the kernel saves more than 72% of the first block.
-/

open intervalIntegral MeasureTheory Complex

namespace Hiary

/-! ### Order-6 kernel and corrected trapezoid rule -/

/-- Non-negative order-6 Euler–Maclaurin kernel on `[a, a + 1]`. -/
noncomputable def k6 (a t : ℝ) : ℝ :=
  -((t - a) ^ 2 * (a + 1 - t) ^ 2 * ((t - a) ^ 2 - (t - a) - 1 / 2)) / 720

noncomputable def k6₁ (a t : ℝ) : ℝ :=
  (t - a) / 720 - (t - a) ^ 3 / 72 + (t - a) ^ 4 / 48 - (t - a) ^ 5 / 120

noncomputable def k6₂ (a t : ℝ) : ℝ :=
  1 / 720 - (t - a) ^ 2 / 24 + (t - a) ^ 3 / 12 - (t - a) ^ 4 / 24

noncomputable def k6₃ (a t : ℝ) : ℝ :=
  -(t - a) / 12 + (t - a) ^ 2 / 4 - (t - a) ^ 3 / 6

noncomputable def k6₄ (a t : ℝ) : ℝ :=
  -1 / 12 + (t - a) / 2 - (t - a) ^ 2 / 2

noncomputable def k6₅ (a t : ℝ) : ℝ :=
  1 / 2 - (t - a)

private lemma k6_eq_poly (a t : ℝ) :
    k6 a t = (t - a) ^ 2 / 1440 - (t - a) ^ 4 / 288 +
      (t - a) ^ 5 / 240 - (t - a) ^ 6 / 720 := by
  unfold k6
  ring

private lemma hasDerivAt_k6 (a t : ℝ) : HasDerivAt (k6 a) (k6₁ a t) t := by
  have h1 : HasDerivAt (fun x : ℝ => x - a) 1 t := (hasDerivAt_id' t).sub_const a
  have h := ((((h1.fun_pow 2).div_const 1440).sub ((h1.fun_pow 4).div_const 288)).add
    ((h1.fun_pow 5).div_const 240)).sub ((h1.fun_pow 6).div_const 720)
  have heq : k6 a = fun x : ℝ => (x - a) ^ 2 / 1440 - (x - a) ^ 4 / 288 +
      (x - a) ^ 5 / 240 - (x - a) ^ 6 / 720 := funext (k6_eq_poly a)
  rw [heq]
  convert h using 1
  all_goals first | rfl | (unfold k6₁; push_cast; ring)

private lemma hasDerivAt_k6₁ (a t : ℝ) : HasDerivAt (k6₁ a) (k6₂ a t) t := by
  have h1 : HasDerivAt (fun x : ℝ => x - a) 1 t := (hasDerivAt_id' t).sub_const a
  have h := (((h1.div_const 720).sub ((h1.fun_pow 3).div_const 72)).add
    ((h1.fun_pow 4).div_const 48)).sub ((h1.fun_pow 5).div_const 120)
  unfold k6₁ k6₂
  convert h using 1
  all_goals first | rfl | (push_cast; ring)

private lemma hasDerivAt_k6₂ (a t : ℝ) : HasDerivAt (k6₂ a) (k6₃ a t) t := by
  have h1 : HasDerivAt (fun x : ℝ => x - a) 1 t := (hasDerivAt_id' t).sub_const a
  have h := ((((h1.fun_pow 2).div_const 24).const_sub (1 / 720)).add
    ((h1.fun_pow 3).div_const 12)).sub ((h1.fun_pow 4).div_const 24)
  unfold k6₂ k6₃
  convert h using 1
  all_goals first | rfl | (push_cast; ring)

private lemma hasDerivAt_k6₃ (a t : ℝ) : HasDerivAt (k6₃ a) (k6₄ a t) t := by
  have h1 : HasDerivAt (fun x : ℝ => x - a) 1 t := (hasDerivAt_id' t).sub_const a
  have h := ((h1.neg.div_const 12).add ((h1.fun_pow 2).div_const 4)).sub
    ((h1.fun_pow 3).div_const 6)
  unfold k6₃ k6₄
  convert h using 1
  all_goals first | rfl | (push_cast; ring)

private lemma hasDerivAt_k6₄ (a t : ℝ) : HasDerivAt (k6₄ a) (k6₅ a t) t := by
  have h1 : HasDerivAt (fun x : ℝ => x - a) 1 t := (hasDerivAt_id' t).sub_const a
  have h := ((hasDerivAt_const t (-1 / 12 : ℝ)).add (h1.div_const 2)).sub
    ((h1.fun_pow 2).div_const 2)
  unfold k6₄ k6₅
  convert h using 1
  all_goals first | rfl | (push_cast; ring)

private lemma hasDerivAt_k6₅ (a t : ℝ) : HasDerivAt (k6₅ a) (-1) t := by
  have h := (hasDerivAt_id' t).sub_const a
  convert h.const_sub (1 / 2 : ℝ) using 1
  all_goals rfl

private lemma k6_nonneg {a t : ℝ} (ht : t ∈ Set.Icc a (a + 1)) : 0 ≤ k6 a t := by
  have hu0 : 0 ≤ t - a := sub_nonneg.2 ht.1
  have hu1 : t - a ≤ 1 := by linarith [ht.2]
  have hquad : (t - a) ^ 2 - (t - a) - 1 / 2 ≤ 0 := by
    have hmul : (t - a) * (t - a - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hu0 (sub_nonpos.2 hu1)
    linarith
  have hnum : 0 ≤ -((t - a) ^ 2 * (a + 1 - t) ^ 2 * ((t - a) ^ 2 - (t - a) - 1 / 2)) := by
    have hsq : 0 ≤ (t - a) ^ 2 * (a + 1 - t) ^ 2 := by positivity
    nlinarith
  unfold k6
  positivity

private lemma integral_k6 (a : ℝ) : ∫ t in a..a + 1, k6 a t = 1 / 30240 := by
  have hQ : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt
      (fun x => (x - a) ^ 3 / 4320 - (x - a) ^ 5 / 1440 +
        (x - a) ^ 6 / 1440 - (x - a) ^ 7 / 5040) (k6 a t) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => x - a) 1 t := (hasDerivAt_id' t).sub_const a
    have h := ((((h1.fun_pow 3).div_const 4320).sub ((h1.fun_pow 5).div_const 1440)).add
      ((h1.fun_pow 6).div_const 1440)).sub ((h1.fun_pow 7).div_const 5040)
    convert h using 1
    all_goals first | rfl | (rw [k6_eq_poly]; push_cast; ring)
  rw [integral_eq_sub_of_hasDerivAt hQ
    ((continuous_iff_continuousAt.mpr fun t => (hasDerivAt_k6 a t).continuousAt).intervalIntegrable
      _ _)]
  norm_num

/-- Order-6 corrected trapezoid rule on `[a, a + 1]`. -/
theorem corrected_trapezoid6 {g g1 g2 g3 g4 g5 g6 : ℝ → ℂ} {a : ℝ} {M : ℝ → ℝ}
    (h0 : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt g (g1 t) t)
    (h1 : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt g1 (g2 t) t)
    (h2 : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt g2 (g3 t) t)
    (h3 : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt g3 (g4 t) t)
    (h4 : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt g4 (g5 t) t)
    (h5 : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt g5 (g6 t) t)
    (hc : ContinuousOn g6 (Set.uIcc a (a + 1)))
    (hM : ∀ t ∈ Set.Icc a (a + 1), ‖g6 t‖ ≤ M t)
    (hcont : Continuous M) :
    ‖(∫ t in a..a + 1, g t) - ((g a + g (a + 1)) / 2 - (g1 (a + 1) - g1 a) / 12 +
        (g3 (a + 1) - g3 a) / 720)‖ ≤ ∫ t in a..a + 1, k6 a t * M t := by
  have hab : a ≤ a + 1 := by linarith
  have hcg : ContinuousOn g (Set.uIcc a (a + 1)) := fun t ht =>
    (h0 t ht).continuousAt.continuousWithinAt
  have hck : Continuous fun t => ((k6 a t : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_k6 a t).continuousAt)
  have hF : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt
      (fun t => ((k6 a t : ℝ) : ℂ) * g5 t - ((k6₁ a t : ℝ) : ℂ) * g4 t +
        ((k6₂ a t : ℝ) : ℂ) * g3 t - ((k6₃ a t : ℝ) : ℂ) * g2 t +
        ((k6₄ a t : ℝ) : ℂ) * g1 t - ((k6₅ a t : ℝ) : ℂ) * g t)
      (((k6 a t : ℝ) : ℂ) * g6 t + g t) t := by
    intro t ht
    have e0 := (hasDerivAt_k6 a t).ofReal_comp.mul (h5 t ht)
    have e1 := (hasDerivAt_k6₁ a t).ofReal_comp.mul (h4 t ht)
    have e2 := (hasDerivAt_k6₂ a t).ofReal_comp.mul (h3 t ht)
    have e3 := (hasDerivAt_k6₃ a t).ofReal_comp.mul (h2 t ht)
    have e4 := (hasDerivAt_k6₄ a t).ofReal_comp.mul (h1 t ht)
    have e5 := (hasDerivAt_k6₅ a t).ofReal_comp.mul (h0 t ht)
    convert ((((e0.sub e1).add e2).sub e3).add e4).sub e5 using 1
    all_goals first | rfl | (push_cast; ring)
  have hint : IntervalIntegrable (fun t => ((k6 a t : ℝ) : ℂ) * g6 t + g t) volume a (a + 1) :=
    ((hck.continuousOn.mul hc).add hcg).intervalIntegrable
  have hftc := integral_eq_sub_of_hasDerivAt hF hint
  have hkg : IntervalIntegrable (fun t => ((k6 a t : ℝ) : ℂ) * g6 t) volume a (a + 1) :=
    (hck.continuousOn.mul hc).intervalIntegrable
  rw [integral_add hkg hcg.intervalIntegrable] at hftc
  have hend1 : ((k6 a (a + 1) : ℝ) : ℂ) = 0 ∧ ((k6₁ a (a + 1) : ℝ) : ℂ) = 0 ∧
      ((k6₂ a (a + 1) : ℝ) : ℂ) = 1 / 720 ∧ ((k6₃ a (a + 1) : ℝ) : ℂ) = 0 ∧
      ((k6₄ a (a + 1) : ℝ) : ℂ) = -1 / 12 ∧ ((k6₅ a (a + 1) : ℝ) : ℂ) = -1 / 2 := by
    simp only [k6, k6₁, k6₂, k6₃, k6₄, k6₅]
    push_cast
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have hend0 : ((k6 a a : ℝ) : ℂ) = 0 ∧ ((k6₁ a a : ℝ) : ℂ) = 0 ∧
      ((k6₂ a a : ℝ) : ℂ) = 1 / 720 ∧ ((k6₃ a a : ℝ) : ℂ) = 0 ∧
      ((k6₄ a a : ℝ) : ℂ) = -1 / 12 ∧ ((k6₅ a a : ℝ) : ℂ) = 1 / 2 := by
    simp only [k6, k6₁, k6₂, k6₃, k6₄, k6₅]
    push_cast
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := hend1
  obtain ⟨l0, l1, l2, l3, l4, l5⟩ := hend0
  simp only [r0, r1, r2, r3, r4, r5, l0, l1, l2, l3, l4, l5] at hftc
  have hkey : (∫ t in a..a + 1, g t) - ((g a + g (a + 1)) / 2 - (g1 (a + 1) - g1 a) / 12 +
        (g3 (a + 1) - g3 a) / 720) =
      -(∫ t in a..a + 1, ((k6 a t : ℝ) : ℂ) * g6 t) := by
    linear_combination hftc
  rw [hkey, norm_neg]
  calc ‖∫ t in a..a + 1, ((k6 a t : ℝ) : ℂ) * g6 t‖
      ≤ ∫ t in a..a + 1, ‖((k6 a t : ℝ) : ℂ) * g6 t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ t in a..a + 1, k6 a t * M t := by
        refine intervalIntegral.integral_mono_on hab hkg.norm ?_ fun t ht => ?_
        · exact ((continuous_iff_continuousAt.mpr fun t =>
            (hasDerivAt_k6 a t).continuousAt).mul hcont).intervalIntegrable _ _
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (k6_nonneg ht)]
          exact mul_le_mul_of_nonneg_left (hM t ht) (k6_nonneg ht)

/-! ### Order-6 Euler–Maclaurin zeta block and domain `QP0` -/

/-- Open convex domain `{z : ℂ | -(1 / 2 : ℝ) < z.re ∧ 0 < z.im}` covering `σ ∈ {0, 1 / 2, 1}`. -/
def QP0 : Set ℂ := {z | -(1 / 2 : ℝ) < z.re ∧ 0 < z.im}

lemma isOpen_QP0 : IsOpen QP0 :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)

lemma convex_QP0 : Convex ℝ QP0 := by
  have hre : IsLinearMap ℝ (fun z : ℂ => z.re) :=
    ⟨fun x y => Complex.add_re x y, fun c x => by simp [Complex.real_smul, Complex.mul_re]⟩
  have him : IsLinearMap ℝ (fun z : ℂ => z.im) :=
    ⟨fun x y => Complex.add_im x y, fun c x => by simp [Complex.real_smul, Complex.mul_im]⟩
  exact (convex_halfSpace_gt hre (-(1 / 2 : ℝ))).inter (convex_halfSpace_gt him 0)

lemma ne_one_of_QP0 {z : ℂ} (hz : z ∈ QP0) : z ≠ 1 := by
  rintro rfl
  simp [QP0] at hz

lemma ne_zero_of_QP0 {z : ℂ} (hz : z ∈ QP0) : z ≠ 0 := by
  rintro rfl
  simp [QP0] at hz

/-- Order-6 Euler–Maclaurin block on `[x, x + 1]` matching `corrected_trapezoid6`. -/
noncomputable def eBlock6 (s : ℂ) (x : ℝ) : ℂ :=
  (((x + 1 : ℝ) : ℂ) ^ (1 - s) - (x : ℂ) ^ (1 - s)) / (1 - s) -
    ((x : ℂ) ^ (-s) + ((x + 1 : ℝ) : ℂ) ^ (-s)) / 2 -
    s / 12 * (((x + 1 : ℝ) : ℂ) ^ (-s - 1) - (x : ℂ) ^ (-s - 1)) +
    s * (s + 1) * (s + 2) / 720 * (((x + 1 : ℝ) : ℂ) ^ (-s - 3) - (x : ℂ) ^ (-s - 3))

/-- `P6 s = s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5)`. -/
noncomputable def P6 (s : ℂ) : ℂ :=
  s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5)

/-- Asymptotic tail multiplier `em6Factor N s` at cutoff `N`. -/
noncomputable def em6Factor (N : ℕ) (s : ℂ) : ℂ :=
  (N : ℂ) / (s - 1) + 1 / 2 + s / (12 * (N : ℂ)) -
    s * (s + 1) * (s + 2) / (720 * (N : ℂ) ^ 3)

/-- Order-6 Euler–Maclaurin main approximation `em6Main N s`. -/
noncomputable def em6Main (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (-s) * em6Factor N s

private lemma sub_nat_ne_zero_of_im_pos {s : ℂ} (him : 0 < s.im) (k : ℤ) : -s - (k : ℂ) ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.neg_im, Complex.intCast_im, sub_zero, Complex.zero_im] at h1
  linarith

private theorem block_weight {s : ℂ} (hs : s ∈ QP0) {x : ℝ} (hx : 1 ≤ x)
    (w : ℝ → ℝ) (hw : Continuous w)
    (h : ∀ t ∈ Set.Icc x (x + 1), t ^ (-s.re - 6) ≤ w t) :
    ‖eBlock6 s x‖ ≤ (∫ t in x..x + 1, k6 x t * w t) * ‖P6 s‖ := by
  have hx0 : 0 < x := by linarith
  have hpos : ∀ t ∈ Set.uIcc x (x + 1), 0 < t := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    linarith [ht.1]
  have hs1 : s ≠ 1 := ne_one_of_QP0 hs
  have r0 : (-s : ℂ) ≠ 0 := by simpa using sub_nat_ne_zero_of_im_pos hs.2 0
  have r1 : (-s - 1 : ℂ) ≠ 0 := by simpa using sub_nat_ne_zero_of_im_pos hs.2 1
  have r2 : (-s - 1 - 1 : ℂ) ≠ 0 := by
    convert sub_nat_ne_zero_of_im_pos hs.2 2 using 1; push_cast; ring
  have r3 : (-s - 1 - 1 - 1 : ℂ) ≠ 0 := by
    convert sub_nat_ne_zero_of_im_pos hs.2 3 using 1; push_cast; ring
  have r4 : (-s - 1 - 1 - 1 - 1 : ℂ) ≠ 0 := by
    convert sub_nat_ne_zero_of_im_pos hs.2 4 using 1; push_cast; ring
  have r5 : (-s - 1 - 1 - 1 - 1 - 1 : ℂ) ≠ 0 := by
    convert sub_nat_ne_zero_of_im_pos hs.2 5 using 1; push_cast; ring
  have r6 : (-s - 1 - 1 - 1 - 1 - 1 - 1 : ℂ) ≠ 0 := by
    convert sub_nat_ne_zero_of_im_pos hs.2 6 using 1; push_cast; ring
  set g : ℝ → ℂ := fun t => (t : ℂ) ^ (-s)
  set g1 : ℝ → ℂ := fun t => -s * (t : ℂ) ^ (-s - 1)
  set g2 : ℝ → ℂ := fun t => -s * (-s - 1) * (t : ℂ) ^ (-s - 1 - 1)
  set g3 : ℝ → ℂ := fun t => -s * (-s - 1) * (-s - 1 - 1) * (t : ℂ) ^ (-s - 1 - 1 - 1)
  set g4 : ℝ → ℂ := fun t =>
    -s * (-s - 1) * (-s - 1 - 1) * (-s - 1 - 1 - 1) * (t : ℂ) ^ (-s - 1 - 1 - 1 - 1)
  set g5 : ℝ → ℂ := fun t =>
    -s * (-s - 1) * (-s - 1 - 1) * (-s - 1 - 1 - 1) * (-s - 1 - 1 - 1 - 1) *
      (t : ℂ) ^ (-s - 1 - 1 - 1 - 1 - 1)
  set g6 : ℝ → ℂ := fun t =>
    -s * (-s - 1) * (-s - 1 - 1) * (-s - 1 - 1 - 1) * (-s - 1 - 1 - 1 - 1) *
      (-s - 1 - 1 - 1 - 1 - 1) * (t : ℂ) ^ (-s - 1 - 1 - 1 - 1 - 1 - 1)
  have d0 : ∀ t ∈ Set.uIcc x (x + 1), HasDerivAt g (g1 t) t := fun t ht =>
    hasDerivAt_ofReal_cpow_const (hpos t ht).ne' r0
  have d1 : ∀ t ∈ Set.uIcc x (x + 1), HasDerivAt g1 (g2 t) t := fun t ht => by
    have := (hasDerivAt_ofReal_cpow_const (hpos t ht).ne' r1).const_mul (-s)
    convert this using 1 <;> first | rfl | (simp only [g2]; ring)
  have d2 : ∀ t ∈ Set.uIcc x (x + 1), HasDerivAt g2 (g3 t) t := fun t ht => by
    have := (hasDerivAt_ofReal_cpow_const (hpos t ht).ne' r2).const_mul (-s * (-s - 1))
    convert this using 1 <;> first | rfl | (simp only [g3]; ring)
  have d3 : ∀ t ∈ Set.uIcc x (x + 1), HasDerivAt g3 (g4 t) t := fun t ht => by
    have := (hasDerivAt_ofReal_cpow_const (hpos t ht).ne' r3).const_mul
      (-s * (-s - 1) * (-s - 1 - 1))
    convert this using 1 <;> first | rfl | (simp only [g4]; ring)
  have d4 : ∀ t ∈ Set.uIcc x (x + 1), HasDerivAt g4 (g5 t) t := fun t ht => by
    have := (hasDerivAt_ofReal_cpow_const (hpos t ht).ne' r4).const_mul
      (-s * (-s - 1) * (-s - 1 - 1) * (-s - 1 - 1 - 1))
    convert this using 1 <;> first | rfl | (simp only [g5]; ring)
  have d5 : ∀ t ∈ Set.uIcc x (x + 1), HasDerivAt g5 (g6 t) t := fun t ht => by
    have := (hasDerivAt_ofReal_cpow_const (hpos t ht).ne' r5).const_mul
      (-s * (-s - 1) * (-s - 1 - 1) * (-s - 1 - 1 - 1) * (-s - 1 - 1 - 1 - 1))
    convert this using 1 <;> first | rfl | (simp only [g6]; ring)
  have hc6 : ContinuousOn g6 (Set.uIcc x (x + 1)) := fun t ht =>
    ((hasDerivAt_ofReal_cpow_const (hpos t ht).ne' r6).continuousAt.const_mul _).continuousWithinAt
  have hM : ∀ t ∈ Set.Icc x (x + 1), ‖g6 t‖ ≤ ‖P6 s‖ * w t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    simp only [g6]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hP : ‖-s * (-s - 1) * (-s - 1 - 1) * (-s - 1 - 1 - 1) * (-s - 1 - 1 - 1 - 1) *
        (-s - 1 - 1 - 1 - 1 - 1)‖ = ‖P6 s‖ := by
      rw [show -s * (-s - 1) * (-s - 1 - 1) * (-s - 1 - 1 - 1) * (-s - 1 - 1 - 1 - 1) *
          (-s - 1 - 1 - 1 - 1 - 1) = P6 s by unfold P6; ring]
    rw [hP]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hre : (-s - 1 - 1 - 1 - 1 - 1 - 1).re = -s.re - 6 := by simp; ring
    rw [hre]
    exact h t ht
  have hT := corrected_trapezoid6 d0 d1 d2 d3 d4 d5 hc6 hM (continuous_const.mul hw)
  have h0 : (0 : ℝ) ∉ Set.uIcc x (x + 1) := fun h => (lt_irrefl 0) (hpos 0 h)
  have hI : ∫ t in x..x + 1, g t =
      (((x + 1 : ℝ) : ℂ) ^ (-s + 1) - (x : ℂ) ^ (-s + 1)) / (-s + 1) := by
    simp only [g]
    rw [integral_cpow (Or.inr ⟨fun h => hs1 (by linear_combination -h), h0⟩)]
  have hE : eBlock6 s x = (∫ t in x..x + 1, g t) -
      ((g x + g (x + 1)) / 2 - (g1 (x + 1) - g1 x) / 12 + (g3 (x + 1) - g3 x) / 720) := by
    rw [hI]
    simp only [eBlock6, g, g1, g3]
    rw [show (-s + 1 : ℂ) = 1 - s by ring,
      show (-s - 1 - 1 - 1 : ℂ) = -s - 3 by ring]
    push_cast
    ring
  rw [hE]
  rw [← intervalIntegral.integral_mul_const]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hT

/-- Block bound on `QP0`: `‖eBlock6 s x‖ ≤ ‖P6 s‖ * x ^ (-s.re - 6) / 30240` for `1 ≤ x`. -/
theorem norm_eBlock6_le {s : ℂ} (hs : s ∈ QP0) {x : ℝ} (hx : 1 ≤ x) :
    ‖eBlock6 s x‖ ≤ ‖P6 s‖ * x ^ (-s.re - 6) / 30240 := by
  have h := block_weight hs hx (fun _ => x ^ (-s.re - 6)) continuous_const
    (fun t ht => Real.rpow_le_rpow_of_nonpos (by linarith) ht.1 (by linarith [hs.1]))
  rw [intervalIntegral.integral_mul_const, integral_k6] at h
  linarith

private lemma first_integral :
    ∫ t in (1 : ℝ)..1 + 1, k6 1 t * ((3 - t) / 2) ^ 5 = 769 / 85155840 := by
  have hQ : ∀ t ∈ Set.uIcc (1 : ℝ) (1 + 1), HasDerivAt
      (fun x => (x - 1) ^ 3 * (1 / 4320) +
        (x - 1) ^ 4 * (-1 / 2304) +
        (x - 1) ^ 5 * (-1 / 2880) +
        (x - 1) ^ 6 * (23 / 11520) +
        (x - 1) ^ 7 * (-467 / 161280) +
        (x - 1) ^ 8 * (839 / 368640) +
        (x - 1) ^ 9 * (-5 / 4608) +
        (x - 1) ^ 10 * (29 / 92160) +
        (x - 1) ^ 11 * (-13 / 253440) +
        (x - 1) ^ 12 * (1 / 276480))
      (k6 1 t * ((3 - t) / 2) ^ 5) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => x - 1) 1 t := (hasDerivAt_id' t).sub_const 1
    have h := (((((((((((h1.fun_pow 3).mul_const (1 / 4320)).add
      ((h1.fun_pow 4).mul_const (-1 / 2304))).add
      ((h1.fun_pow 5).mul_const (-1 / 2880))).add
      ((h1.fun_pow 6).mul_const (23 / 11520))).add
      ((h1.fun_pow 7).mul_const (-467 / 161280))).add
      ((h1.fun_pow 8).mul_const (839 / 368640))).add
      ((h1.fun_pow 9).mul_const (-5 / 4608))).add
      ((h1.fun_pow 10).mul_const (29 / 92160))).add
      ((h1.fun_pow 11).mul_const (-13 / 253440))).add
      ((h1.fun_pow 12).mul_const (1 / 276480)))
    convert h using 1
    all_goals first | rfl | (unfold k6; push_cast; ring)
  have hc : Continuous (k6 1) := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_k6 1 t).continuousAt
  rw [integral_eq_sub_of_hasDerivAt hQ ((hc.mul (by fun_prop)).intervalIntegrable _ _)]
  norm_num

private lemma first_bound {s : ℂ} (hs : s ∈ QP0) (hr : s.re = 1 / 2) :
    ‖eBlock6 s 1‖ ≤ 769 / 85155840 * ‖P6 s‖ := by
  rw [← first_integral]
  refine block_weight hs le_rfl (fun t => ((3 - t) / 2) ^ 5) (by fun_prop) ?_
  intro t ht
  have h1 := ht.1
  have h2 := ht.2
  have ht0 : 0 < t := by linarith
  calc
    _ ≤ t ^ (-(↑(5 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le h1 (by rw [hr]; norm_num)
    _ = (t⁻¹) ^ 5 := by rw [Real.rpow_neg ht0.le, Real.rpow_natCast, inv_pow]
    _ ≤ _ := by
      gcongr
      rw [inv_le_iff_one_le_mul₀ ht0]
      nlinarith

/-! ### Convergence for `2 < s.re` and continuation to `QP0` -/

private lemma eBlock6_nat (s : ℂ) (n : ℕ) :
    eBlock6 s (n : ℝ) =
      (((n + 1 : ℕ) : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s) -
        ((n : ℂ) ^ (-s) + ((n + 1 : ℕ) : ℂ) ^ (-s)) / 2 -
        s / 12 * (((n + 1 : ℕ) : ℂ) ^ (-s - 1) - (n : ℂ) ^ (-s - 1)) +
        s * (s + 1) * (s + 2) / 720 *
          (((n + 1 : ℕ) : ℂ) ^ (-s - 3) - (n : ℂ) ^ (-s - 3)) := by
  simp only [eBlock6]
  push_cast
  ring

private lemma hasSum_shift {w : ℂ} (hw : 1 < w.re) (N : ℕ) :
    HasSum (fun k : ℕ => ((k + N : ℕ) : ℂ) ^ (-w))
      (riemannZeta w - ∑ i ∈ Finset.range N, (i : ℂ) ^ (-w)) := by
  have hsum : Summable (fun n : ℕ => 1 / (n : ℂ) ^ w) := Complex.summable_one_div_nat_cpow.mpr hw
  have h : HasSum (fun n : ℕ => (n : ℂ) ^ (-w)) (riemannZeta w) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hw]
    convert hsum.hasSum using 1
    funext n
    rw [Complex.cpow_neg, one_div]
  exact (hasSum_nat_add_iff' N).mpr h

private lemma hasSum_shift_succ {w : ℂ} (hw : 1 < w.re) (N : ℕ) :
    HasSum (fun k : ℕ => ((k + 1 + N : ℕ) : ℂ) ^ (-w))
      (riemannZeta w - ∑ i ∈ Finset.range N, (i : ℂ) ^ (-w) - (N : ℂ) ^ (-w)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_shift hw N)
  simpa [Finset.sum_range_one, add_comm, add_left_comm, add_assoc] using h

private lemma sum_range_eq_sum_Ico {s : ℂ} (hs : s ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    ∑ i ∈ Finset.range N, (i : ℂ) ^ (-s) = ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s) := by
  have h0 : Finset.range N = insert 0 (Finset.Ico 1 N) := by
    ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hnot : (0 : ℕ) ∉ Finset.Ico 1 N := by simp
  rw [h0, Finset.sum_insert hnot, Nat.cast_zero, Complex.zero_cpow (neg_ne_zero.mpr hs), zero_add]

/-- Order-6 representation on `2 < s.re` by absolute convergence. -/
private theorem zeta_em6_of_two_lt {s : ℂ} (hs : 2 < s.re) {N : ℕ} (hN : 1 ≤ N) :
    riemannZeta s =
      em6Main N s - ∑' k : ℕ, eBlock6 s ((k + N : ℕ) : ℝ) := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hA := hasSum_shift (w := s) (by linarith) N
  have hA1 := hasSum_shift_succ (w := s) (by linarith) N
  have hC := hasSum_shift (w := s - 1) (by simp; linarith) N
  have hC1 := hasSum_shift_succ (w := s - 1) (by simp; linarith) N
  have hD := hasSum_shift (w := s + 1) (by simp; linarith) N
  have hD1 := hasSum_shift_succ (w := s + 1) (by simp; linarith) N
  have hF := hasSum_shift (w := s + 3) (by simp; linarith) N
  have hF1 := hasSum_shift_succ (w := s + 3) (by simp; linarith) N
  have hE := ((((hC1.sub hC).div_const (1 - s)).sub ((hA.add hA1).div_const 2)).sub
    ((hD1.sub hD).mul_left (s / 12))).add
      ((hF1.sub hF).mul_left (s * (s + 1) * (s + 2) / 720))
  have hfun : (fun k : ℕ => eBlock6 s ((k + N : ℕ) : ℝ)) = fun k : ℕ =>
      (((k + 1 + N : ℕ) : ℂ) ^ (-(s - 1)) - ((k + N : ℕ) : ℂ) ^ (-(s - 1))) / (1 - s) -
        (((k + N : ℕ) : ℂ) ^ (-s) + ((k + 1 + N : ℕ) : ℂ) ^ (-s)) / 2 -
        s / 12 * (((k + 1 + N : ℕ) : ℂ) ^ (-(s + 1)) - ((k + N : ℕ) : ℂ) ^ (-(s + 1))) +
        s * (s + 1) * (s + 2) / 720 *
          (((k + 1 + N : ℕ) : ℂ) ^ (-(s + 3)) - ((k + N : ℕ) : ℂ) ^ (-(s + 3))) := by
    funext k
    rw [eBlock6_nat]
    have e1 : k + N + 1 = k + 1 + N := by omega
    rw [e1, show (-(s - 1) : ℂ) = 1 - s by ring,
      show (-(s + 1) : ℂ) = -s - 1 by ring,
      show (-(s + 3) : ℂ) = -s - 3 by ring]
  rw [← hfun] at hE
  rw [hE.tsum_eq]
  unfold em6Main em6Factor
  rw [← sum_range_eq_sum_Ico hs0 hN]
  have h1 : (N : ℂ) ^ (-s) * (N : ℂ) = (N : ℂ) ^ (-(s - 1)) := by
    conv_lhs => rhs; rw [← Complex.cpow_one (N : ℂ)]
    rw [← Complex.cpow_add _ _ hN0]
    congr 1; ring
  have h2 : (N : ℂ) ^ (-s) / (N : ℂ) = (N : ℂ) ^ (-(s + 1)) := by
    rw [div_eq_mul_inv, ← Complex.cpow_neg_one (N : ℂ), ← Complex.cpow_add _ _ hN0]
    congr 1; ring
  have h3 : (N : ℂ) ^ (-s) / (N : ℂ) ^ 3 = (N : ℂ) ^ (-(s + 3)) := by
    rw [div_eq_mul_inv, ← Complex.cpow_natCast (N : ℂ) 3, ← Complex.cpow_neg,
      ← Complex.cpow_add _ _ hN0]
    congr 1; ring
  have h1' : (N : ℂ) ^ (-s) * ((N : ℂ) / (s - 1)) = (N : ℂ) ^ (-(s - 1)) / (s - 1) := by
    rw [← h1]; ring
  have h2' : (N : ℂ) ^ (-s) * (s / (12 * (N : ℂ))) = s / 12 * (N : ℂ) ^ (-(s + 1)) := by
    rw [← h2]; ring
  have h3' : (N : ℂ) ^ (-s) * (s * (s + 1) * (s + 2) / (720 * (N : ℂ) ^ 3)) =
      s * (s + 1) * (s + 2) / 720 * (N : ℂ) ^ (-(s + 3)) := by
    rw [← h3]; ring
  rw [mul_sub, mul_add, mul_add, h1', h2', h3']
  have h1s : (1 - s : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hs1' : (s - 1 : ℂ) ≠ 0 := sub_ne_zero.mpr hs1
  field_simp
  ring

private lemma summable_shift_rpow {p : ℝ} (hp : 1 < p) (N : ℕ) :
    Summable (fun k : ℕ => ((k + N : ℕ) : ℝ) ^ (-p)) := by
  have hbase : Summable (fun k : ℕ => (k : ℝ) ^ (-p)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  exact ((summable_nat_add_iff (f := fun k : ℕ => (k : ℝ) ^ (-p)) N).mpr hbase).congr
    fun k => by push_cast; ring_nf

private lemma differentiableAt_eBlock6 {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (fun w => eBlock6 w x) s := by
  have hb0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hb1 : ((x + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hl : DifferentiableAt ℂ (fun w : ℂ => 1 - w) s :=
    (differentiableAt_const _).sub differentiableAt_id
  have hn : DifferentiableAt ℂ (fun w : ℂ => -w) s := differentiableAt_id.neg
  have hn1 : DifferentiableAt ℂ (fun w : ℂ => -w - 1) s := hn.sub (differentiableAt_const _)
  have hn3 : DifferentiableAt ℂ (fun w : ℂ => -w - 3) s := hn.sub (differentiableAt_const _)
  have hp3 : DifferentiableAt ℂ (fun w : ℂ => w * (w + 1) * (w + 2) / 720) s :=
    ((differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const _))).mul
      (differentiableAt_id.add (differentiableAt_const _))).div_const 720
  unfold eBlock6
  refine (((((hl.const_cpow (Or.inl hb1)).sub (hl.const_cpow (Or.inl hb0))).div hl
    (sub_ne_zero.mpr (Ne.symm hs))).sub
    (((hn.const_cpow (Or.inl hb0)).add (hn.const_cpow (Or.inl hb1))).div_const 2)).sub
    ((differentiableAt_id.div_const 12).mul
      ((hn1.const_cpow (Or.inl hb1)).sub (hn1.const_cpow (Or.inl hb0))))).add
    (hp3.mul ((hn3.const_cpow (Or.inl hb1)).sub (hn3.const_cpow (Or.inl hb0))))

private lemma differentiableOn_tail6 {N : ℕ} (hN : 1 ≤ N) :
    DifferentiableOn ℂ (fun s => ∑' k : ℕ, eBlock6 s ((k + N : ℕ) : ℝ)) QP0 := by
  intro s₀ hs₀
  obtain ⟨hre0, him0⟩ := hs₀
  set δ : ℝ := min ((s₀.re + 1 / 2) / 2) (s₀.im / 2) with hδ
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact lt_min (by linarith) (by linarith)
  have hδre : δ ≤ (s₀.re + 1 / 2) / 2 := by rw [hδ]; exact min_le_left _ _
  have hδim : δ ≤ s₀.im / 2 := by rw [hδ]; exact min_le_right _ _
  set σ₀ : ℝ := s₀.re - δ with hσ₀
  have hσ₀_gt : -(1 / 2 : ℝ) < σ₀ := by linarith
  have hball : ∀ w ∈ Metric.ball s₀ δ, σ₀ ≤ w.re ∧ 0 < w.im ∧ ‖w‖ ≤ ‖s₀‖ + δ := by
    intro w hw
    have hd : ‖w - s₀‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hw
    have h1 := Complex.abs_re_le_norm (w - s₀)
    have h2 := Complex.abs_im_le_norm (w - s₀)
    rw [Complex.sub_re] at h1
    rw [Complex.sub_im] at h2
    refine ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h2).1], ?_⟩
    calc ‖w‖ = ‖s₀ + (w - s₀)‖ := by ring_nf
      _ ≤ ‖s₀‖ + ‖w - s₀‖ := norm_add_le _ _
      _ ≤ ‖s₀‖ + δ := by linarith
  set R : ℝ := ‖s₀‖ + δ + 5 with hR
  have hsub : Metric.ball s₀ δ ⊆ QP0 := fun w hw => by
    obtain ⟨h1, h2, -⟩ := hball w hw
    exact ⟨by linarith, h2⟩
  have hu : Summable (fun k : ℕ => R ^ 6 * ((k + N : ℕ) : ℝ) ^ (-(σ₀ + 6)) / 30240) :=
    ((summable_shift_rpow (p := σ₀ + 6) (by linarith) N).mul_left (R ^ 6)).div_const 30240
  have hF_le : ∀ (k : ℕ) (w : ℂ), w ∈ Metric.ball s₀ δ →
      ‖eBlock6 w ((k + N : ℕ) : ℝ)‖ ≤ R ^ 6 * ((k + N : ℕ) : ℝ) ^ (-(σ₀ + 6)) / 30240 := by
    intro k w hw
    obtain ⟨h1, h2, h3⟩ := hball w hw
    have hx1 : (1 : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + N)
    refine (norm_eBlock6_le (hsub hw) hx1).trans ?_
    have hP : ‖P6 w‖ ≤ R ^ 6 := by
      unfold P6
      have hb : ∀ j : ℕ, j ≤ 5 → ‖w + (j : ℂ)‖ ≤ R := fun j hj => by
        calc ‖w + (j : ℂ)‖ ≤ ‖w‖ + ‖(j : ℂ)‖ := norm_add_le _ _
          _ = ‖w‖ + (j : ℝ) := by simp
          _ ≤ R := by
            have hj5 : (j : ℝ) ≤ 5 := by exact_mod_cast hj
            linarith
      have e0 : ‖w‖ ≤ R := by linarith
      have e1 : ‖w + 1‖ ≤ R := by simpa using hb 1 (by omega)
      have e2 : ‖w + 2‖ ≤ R := by simpa using hb 2 (by omega)
      have e3 : ‖w + 3‖ ≤ R := by simpa using hb 3 (by omega)
      have e4 : ‖w + 4‖ ≤ R := by simpa using hb 4 (by omega)
      have e5 : ‖w + 5‖ ≤ R := by simpa using hb 5 (by omega)
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
      calc ‖w‖ * ‖w + 1‖ * ‖w + 2‖ * ‖w + 3‖ * ‖w + 4‖ * ‖w + 5‖
          ≤ R * R * R * R * R * R := by gcongr
        _ = R ^ 6 := by ring
    have hpow : ((k + N : ℕ) : ℝ) ^ (-w.re - 6) ≤ ((k + N : ℕ) : ℝ) ^ (-(σ₀ + 6)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hnn : 0 ≤ ((k + N : ℕ) : ℝ) ^ (-w.re - 6) := Real.rpow_nonneg (by linarith) _
    have := mul_le_mul hP hpow hnn (by positivity)
    linarith
  have hdiff : ∀ k : ℕ, DifferentiableOn ℂ (fun w => eBlock6 w ((k + N : ℕ) : ℝ))
      (Metric.ball s₀ δ) := fun k w hw =>
    (differentiableAt_eBlock6 (by exact_mod_cast (by omega : 0 < k + N))
      (ne_one_of_QP0 (hsub hw))).differentiableWithinAt
  have hD := differentiableOn_tsum_of_summable_norm hu hdiff Metric.isOpen_ball hF_le
  exact (hD.differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ0))).differentiableWithinAt

private lemma differentiableOn_em6Main {N : ℕ} (hN : 1 ≤ N) :
    DifferentiableOn ℂ (fun s => em6Main N s - ∑' k : ℕ, eBlock6 s ((k + N : ℕ) : ℝ)) QP0 := by
  intro s hs
  have hs1 := ne_one_of_QP0 hs
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : DifferentiableAt ℂ (fun w => ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-w)) s :=
    DifferentiableAt.fun_sum fun n hn => by
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by
        rw [Finset.mem_Ico] at hn; omega)
      exact differentiableAt_id.neg.const_cpow (Or.inl hn0)
  have hpow : DifferentiableAt ℂ (fun w => (N : ℂ) ^ (-w)) s :=
    differentiableAt_id.neg.const_cpow (Or.inl hNne)
  have hfac : DifferentiableAt ℂ (em6Factor N) s := by
    unfold em6Factor
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (N : ℂ) / (w - 1)) s :=
      (differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _))
        (sub_ne_zero.mpr hs1)
    have h2 : DifferentiableAt ℂ (fun w : ℂ => w / (12 * (N : ℂ))) s :=
      differentiableAt_id.div_const _
    have h3 : DifferentiableAt ℂ
        (fun w : ℂ => w * (w + 1) * (w + 2) / (720 * (N : ℂ) ^ 3)) s :=
      ((differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const _))).mul
        (differentiableAt_id.add (differentiableAt_const _))).div_const _
    exact (((h1.add (differentiableAt_const _)).add h2).sub h3)
  have htail : DifferentiableAt ℂ (fun w => ∑' k : ℕ, eBlock6 w ((k + N : ℕ) : ℝ)) s :=
    (differentiableOn_tail6 hN).differentiableAt (isOpen_QP0.mem_nhds hs)
  exact ((hsum.add (hpow.mul hfac)).sub htail).differentiableWithinAt

/-- Analytic continuation of order-6 Euler–Maclaurin representation onto `QP0`. -/
theorem zeta_em6 {s : ℂ} (hs : s ∈ QP0) {N : ℕ} (hN : 1 ≤ N) :
    riemannZeta s = em6Main N s - ∑' k : ℕ, eBlock6 s ((k + N : ℕ) : ℝ) := by
  have hzd : DifferentiableOn ℂ riemannZeta QP0 := fun z hz =>
    (differentiableAt_riemannZeta (ne_one_of_QP0 hz)).differentiableWithinAt
  have hz : AnalyticOnNhd ℂ riemannZeta QP0 := hzd.analyticOnNhd isOpen_QP0
  have he : AnalyticOnNhd ℂ
      (fun w => em6Main N w - ∑' k : ℕ, eBlock6 w ((k + N : ℕ) : ℝ)) QP0 :=
    (differentiableOn_em6Main hN).analyticOnNhd isOpen_QP0
  have hmem : (3 + I : ℂ) ∈ QP0 := by simp [QP0]; norm_num
  have hev : riemannZeta =ᶠ[nhds (3 + I : ℂ)]
      (fun w => em6Main N w - ∑' k : ℕ, eBlock6 w ((k + N : ℕ) : ℝ)) := by
    have hopen : IsOpen {z : ℂ | 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    refine Filter.eventuallyEq_of_mem (hopen.mem_nhds (by simp; norm_num)) fun z hz => ?_
    exact zeta_em6_of_two_lt hz hN
  exact hz.eqOn_of_preconnected_of_eventuallyEq he convex_QP0.isPreconnected hmem hev hs

/-! ### Remainder bounds (`N ≥ 2` and `N = 1`) -/

private lemma norm_tail6_le {s : ℂ} (hs : s ∈ QP0) {N : ℕ} (hN : 2 ≤ N) :
    ‖∑' k : ℕ, eBlock6 s ((k + N : ℕ) : ℝ)‖ ≤
      ‖P6 s‖ / (30240 * (s.re + 5)) * ((N - 1 : ℕ) : ℝ) ^ (-(s.re + 5)) := by
  set p : ℝ := s.re + 6 with hp
  have hp1 : 1 < p := by linarith [hs.1]
  have hs5 : 0 < s.re + 5 := by linarith [hs.1]
  have hsumb : Summable (fun k : ℕ => ((k + N : ℕ) : ℝ) ^ (-p)) :=
    summable_shift_rpow hp1 N
  have hb : ∀ k : ℕ, ‖eBlock6 s ((k + N : ℕ) : ℝ)‖ ≤
      ‖P6 s‖ * ((k + N : ℕ) : ℝ) ^ (-p) / 30240 := by
    intro k
    have hx1 : (1 : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + N)
    have hle := norm_eBlock6_le hs hx1
    rwa [show -s.re - 6 = -p by rw [hp]; ring] at hle
  have hg : Summable (fun k : ℕ => ‖P6 s‖ * ((k + N : ℕ) : ℝ) ^ (-p) / 30240) :=
    (hsumb.mul_left _).div_const _
  have hnorm : Summable (fun k : ℕ => ‖eBlock6 s ((k + N : ℕ) : ℝ)‖) :=
    hg.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  have hKR : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have hanti : AntitoneOn (fun t : ℝ => t ^ (-p)) (Set.Ici ((N - 1 : ℕ) : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hKR hx) hxy (by linarith)
  have hintg : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-p))
      (Set.Ioi ((N - 1 : ℕ) : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hKR
  have hnonneg : ∀ t ∈ Set.Ioi ((N - 1 : ℕ) : ℝ), 0 ≤ (fun t : ℝ => t ^ (-p)) t := fun t ht =>
    Real.rpow_nonneg (le_of_lt (lt_of_le_of_lt hKR.le ht)) _
  have htail := AntitoneOn.tsum_comp_add_le_integral (N - 1) hanti hintg hnonneg
  have hidx : ∀ n : ℕ, n + (N - 1) + 1 = n + N := fun n => by omega
  simp only [hidx] at htail
  have hint : ∫ t in Set.Ioi ((N - 1 : ℕ) : ℝ), t ^ (-p) =
      ((N - 1 : ℕ) : ℝ) ^ (-(s.re + 5)) / (s.re + 5) := by
    rw [integral_Ioi_rpow_of_lt (by linarith) hKR,
      show -p + 1 = -(s.re + 5) by rw [hp]; ring, neg_div_neg_eq]
  rw [hint] at htail
  calc ‖∑' k : ℕ, eBlock6 s ((k + N : ℕ) : ℝ)‖
      ≤ ∑' k : ℕ, ‖eBlock6 s ((k + N : ℕ) : ℝ)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k : ℕ, ‖P6 s‖ * ((k + N : ℕ) : ℝ) ^ (-p) / 30240 := hnorm.tsum_le_tsum hb hg
    _ = ‖P6 s‖ * (∑' k : ℕ, ((k + N : ℕ) : ℝ) ^ (-p)) / 30240 := by
        rw [tsum_div_const, tsum_mul_left]
    _ ≤ ‖P6 s‖ * (((N - 1 : ℕ) : ℝ) ^ (-(s.re + 5)) / (s.re + 5)) / 30240 := by gcongr
    _ = ‖P6 s‖ / (30240 * (s.re + 5)) * ((N - 1 : ℕ) : ℝ) ^ (-(s.re + 5)) := by
        field_simp [hs5.ne']

/-- At `N = 2`, separate the first block before comparing the tail with an integral. -/
theorem tail_two {s : ℂ} (hs : s ∈ QP0) (hr : s.re = 1 / 2) :
    ‖∑' k : ℕ, eBlock6 s ((k + 2 : ℕ) : ℝ)‖ ≤ ‖P6 s‖ / 30240 * (1 / 90 + 1 / (5.5 * 45)) := by
  set p : ℝ := s.re + 6 with hp
  have hp1 : 1 < p := by linarith [hs.1]
  have hsumb : Summable (fun k : ℕ => ((k + 2 : ℕ) : ℝ) ^ (-p)) :=
    summable_shift_rpow hp1 2
  have hb : ∀ k : ℕ, ‖eBlock6 s ((k + 2 : ℕ) : ℝ)‖ ≤
      ‖P6 s‖ * ((k + 2 : ℕ) : ℝ) ^ (-p) / 30240 := fun k => by
    have hx1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
    have hle := norm_eBlock6_le hs hx1
    rwa [show -s.re - 6 = -p by rw [hp]; ring] at hle
  have hsumm : Summable (fun k : ℕ => eBlock6 s ((k + 2 : ℕ) : ℝ)) :=
    ((hsumb.mul_left _).div_const _).of_norm_bounded hb
  rw [hsumm.tsum_eq_zero_add]
  refine (norm_add_le _ _).trans ?_
  have h0 := norm_eBlock6_le hs (x := 2) (by norm_num)
  have h1 := norm_tail6_le hs (N := 3) (by decide)
  rw [hr] at h0 h1
  have b0 : (2 : ℝ) ^ (-(1 / 2 : ℝ) - 6) ≤ 1 / 90 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [← Real.rpow_mul_natCast (by norm_num),
      show (-(1 / 2 : ℝ) - 6) * (↑(2 : ℕ) : ℝ) = -(13 : ℕ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  have b1 : (2 : ℝ) ^ (-((1 / 2 : ℝ) + 5)) ≤ 1 / 45 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [← Real.rpow_mul_natCast (by norm_num),
      show (-((1 / 2 : ℝ) + 5)) * (↑(2 : ℕ) : ℝ) = -(11 : ℕ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  norm_num [add_assoc] at h1 ⊢
  linarith only [h0, h1, mul_le_mul_of_nonneg_left b0 (norm_nonneg (P6 s)),
    mul_le_mul_of_nonneg_left b1 (norm_nonneg (P6 s))]

theorem cutoff_one {s : ℂ} (hs : s ∈ QP0) (hr : s.re = 1 / 2) :
    ‖riemannZeta s - em6Factor 1 s‖ ≤ 0.00000955 * ‖P6 s‖ := by
  have hem1 : em6Main 1 s = em6Factor 1 s := by
    simp [em6Main]
  rw [← hem1, zeta_em6 hs (N := 1) le_rfl, sub_sub_cancel_left, norm_neg]
  set p : ℝ := s.re + 6 with hp
  have hp1 : 1 < p := by linarith [hs.1]
  have hsumb : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-p)) :=
    summable_shift_rpow hp1 1
  have hb : ∀ k : ℕ, ‖eBlock6 s ((k + 1 : ℕ) : ℝ)‖ ≤
      ‖P6 s‖ * ((k + 1 : ℕ) : ℝ) ^ (-p) / 30240 := fun k => by
    have hx1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
    have hle := norm_eBlock6_le hs hx1
    rwa [show -s.re - 6 = -p by rw [hp]; ring] at hle
  have hsumm : Summable (fun k : ℕ => eBlock6 s ((k + 1 : ℕ) : ℝ)) :=
    ((hsumb.mul_left _).div_const _).of_norm_bounded hb
  rw [hsumm.tsum_eq_zero_add]
  refine (norm_add_le _ _).trans ?_
  have h0 := first_bound hs hr
  have h1 := tail_two hs hr
  norm_num [add_assoc] at h1 ⊢
  linarith only [h0, h1, norm_nonneg (P6 s)]

end Hiary
