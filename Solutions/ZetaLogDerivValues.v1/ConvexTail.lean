/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bassem Abi-Farah
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import LeanCert.Tactic.LeanCert

/-!
# Convexity tail bounds for `∑ n^(-3/2)` and `∑ log n · n^(-3/2)`

For a function `f` convex and nonnegative on `(3, ∞)` with primitive `P → 0`, `P ≤ 0`:

* midpoint rule (`midpoint_le_integral`): `f(n) ≤ ∫_{n-1/2}^{n+1/2} f`, so the tail past `N` is
  at most `-P(N + 1/2)`;
* trapezoid rule (`integral_le_trapezoid`): `∫_n^{n+1} f ≤ (f n + f (n+1))/2`, so the tail is at
  least `-P(N) - f(N)/2`.

`tail_g` and `tail_h` instantiate this for `g x = x^(-3/2)` and `h x = log x · x^(-3/2)`, with
convexity from the second derivative (`convexOn_of_hasDerivAt2`).
-/

namespace ZetaLogDerivValues.v1.ConvexTail

open Set Real Filter Topology MeasureTheory intervalIntegral

/-- Midpoint rule for convex functions: `2δ f(m) ≤ ∫_{m-δ}^{m+δ} f`. -/
lemma midpoint_le_integral {f : ℝ → ℝ} {m δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ConvexOn ℝ (Icc (m - δ) (m + δ)) f) (hc : ContinuousOn f (Icc (m - δ) (m + δ))) :
    2 * δ * f m ≤ ∫ x in (m - δ)..(m + δ), f x := by
  have hle : m - δ ≤ m + δ := by linarith
  have hI : IntervalIntegrable f volume (m - δ) (m + δ) :=
    hc.intervalIntegrable_of_Icc hle
  have hrefl : ∫ x in (m - δ)..(m + δ), f (2 * m - x) = ∫ x in (m - δ)..(m + δ), f x := by
    rw [intervalIntegral.integral_comp_sub_left]; congr 1 <;> ring
  have hI' : IntervalIntegrable (fun x ↦ f (2 * m - x)) volume (m - δ) (m + δ) := by
    have := (hI.comp_sub_left (2 * m)).symm
    convert this using 1 <;> ring
  have key : ∫ x in (m - δ)..(m + δ), (2 * f m) ≤
      ∫ x in (m - δ)..(m + δ), (f x + f (2 * m - x)) := by
    apply intervalIntegral.integral_mono_on hle intervalIntegrable_const (hI.add hI')
    intro x hx
    have hx' : 2 * m - x ∈ Icc (m - δ) (m + δ) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have := hf.2 hx hx' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul] at this
    rw [show 1 / 2 * x + 1 / 2 * (2 * m - x) = m by ring] at this
    linarith
  rw [intervalIntegral.integral_add hI hI', hrefl, intervalIntegral.integral_const,
    smul_eq_mul] at key
  linarith

/-- Trapezoid rule for convex functions: `∫_a^b f ≤ (b - a)(f a + f b)/2`. -/
lemma integral_le_trapezoid {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Icc a b) f) (hc : ContinuousOn f (Icc a b)) :
    ∫ x in a..b, f x ≤ (b - a) * (f a + f b) / 2 := by
  set L : ℝ → ℝ := fun x ↦ ((b - x) * f a + (x - a) * f b) / (b - a) with hL
  have hba : 0 < b - a := by linarith
  have hmono : ∫ x in a..b, f x ≤ ∫ x in a..b, L x := by
    apply intervalIntegral.integral_mono_on hab.le (hc.intervalIntegrable_of_Icc hab.le)
      (by apply Continuous.intervalIntegrable; simp only [hL]; fun_prop)
    intro x hx
    have h1 : 0 ≤ (b - x) / (b - a) := div_nonneg (by linarith [hx.2]) hba.le
    have h2 : 0 ≤ (x - a) / (b - a) := div_nonneg (by linarith [hx.1]) hba.le
    have := hf.2 (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) h1 h2
      (by field_simp; ring)
    simp only [smul_eq_mul] at this
    rw [show (b - x) / (b - a) * a + (x - a) / (b - a) * b = x by field_simp; ring] at this
    simp only [hL]
    calc f x ≤ (b - x) / (b - a) * f a + (x - a) / (b - a) * f b := this
      _ = ((b - x) * f a + (x - a) * f b) / (b - a) := by field_simp
  have hP : ∀ x ∈ uIcc a b, HasDerivAt
      (fun x ↦ ((b * x - x ^ 2 / 2) * f a + (x ^ 2 / 2 - a * x) * f b) / (b - a)) (L x) x := by
    intro x _
    have := (((((hasDerivAt_id' x).const_mul b).sub ((hasDerivAt_pow 2 x).div_const 2)).mul_const
      (f a)).add ((((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_id' x).const_mul a)).mul_const
      (f b))).div_const (b - a)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    · simp only [hL]; push_cast; ring
    · simp only [Pi.add_apply, Pi.sub_apply]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP
    (by apply Continuous.intervalIntegrable; simp only [hL]; fun_prop)] at hmono
  calc _ ≤ _ := hmono
    _ = (b - a) * (f a + f b) / 2 := by field_simp; ring

/-- Convexity from explicit first and second derivatives on an open convex set. -/
lemma convexOn_of_hasDerivAt2 {f f1 f2 : ℝ → ℝ} {D : Set ℝ} (hD : IsOpen D) (hcv : Convex ℝ D)
    (h1 : ∀ x ∈ D, HasDerivAt f (f1 x) x) (h2 : ∀ x ∈ D, HasDerivAt f1 (f2 x) x)
    (h3 : ∀ x ∈ D, 0 ≤ f2 x) : ConvexOn ℝ D f := by
  have hd : ∀ x ∈ D, deriv f x = f1 x := fun x hx ↦ (h1 x hx).deriv
  have hev : ∀ x ∈ D, deriv f =ᶠ[nhds x] f1 := fun x hx ↦
    Filter.eventually_of_mem (hD.mem_nhds hx) hd
  refine convexOn_of_deriv2_nonneg' hcv (fun x hx ↦ (h1 x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ ((h2 x hx).differentiableAt.congr_of_eventuallyEq (hev x hx)).differentiableWithinAt)
    (fun x hx ↦ ?_)
  rw [Function.iterate_succ_apply, Function.iterate_one, (hev x hx).deriv_eq, (h2 x hx).deriv]
  exact h3 x hx

noncomputable abbrev g (x : ℝ) : ℝ := x ^ (-(3 / 2 : ℝ))
noncomputable abbrev h (x : ℝ) : ℝ := Real.log x * x ^ (-(3 / 2 : ℝ))

lemma hasDerivAt_rpow' (p x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t ^ p) (p * x ^ (p - 1)) x :=
  Real.hasDerivAt_rpow_const (Or.inl hx.ne')

lemma convexOn_g : ConvexOn ℝ (Ioi 0) g := by
  refine convexOn_of_hasDerivAt2 isOpen_Ioi (convex_Ioi 0)
    (f1 := fun x ↦ (-(3 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ) - 1))
    (f2 := fun x ↦ (-(3 / 2 : ℝ)) * ((-(3 / 2 : ℝ) - 1) * x ^ (-(3 / 2 : ℝ) - 1 - 1)))
    (fun x hx ↦ hasDerivAt_rpow' _ x hx)
    (fun x hx ↦ (hasDerivAt_rpow' _ x hx).const_mul _) (fun x hx ↦ ?_)
  have : 0 < x ^ (-(3 / 2 : ℝ) - 1 - 1) := Real.rpow_pos_of_pos hx _
  nlinarith

lemma exp_lt_three : Real.exp (16 / 15) < 3 := by leancert (trust := kernel)

lemma convexOn_h : ConvexOn ℝ (Ioi 3) h := by
  set q : ℝ := -(3 / 2 : ℝ)
  refine convexOn_of_hasDerivAt2 isOpen_Ioi (convex_Ioi 3)
    (f1 := fun x ↦ x⁻¹ * x ^ q + Real.log x * (q * x ^ (q - 1)))
    (f2 := fun x ↦ (-(x ^ 2)⁻¹ * x ^ q + x⁻¹ * (q * x ^ (q - 1))) +
      (x⁻¹ * (q * x ^ (q - 1)) + Real.log x * (q * ((q - 1) * x ^ (q - 1 - 1)))))
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
    exact (Real.hasDerivAt_log hx0.ne').mul (hasDerivAt_rpow' q x hx0)
  · have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
    exact ((hasDerivAt_inv hx0.ne').mul (hasDerivAt_rpow' q x hx0)).add
      ((Real.hasDerivAt_log hx0.ne').mul ((hasDerivAt_rpow' (q - 1) x hx0).const_mul q))
  · have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
    -- everything is a multiple of `x^(q-2) > 0`
    have e1 : x ^ q = x ^ 2 * x ^ (q - 1 - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx0]; norm_num
    have e2 : x ^ (q - 1) = x * x ^ (q - 1 - 1) := by
      rw [← Real.rpow_one_add' hx0.le (by norm_num [q])]; norm_num
    have hp : 0 < x ^ (q - 1 - 1) := Real.rpow_pos_of_pos hx0 _
    have hlog : 16 / 15 < Real.log x := by
      rw [Real.lt_log_iff_exp_lt hx0]; linarith [exp_lt_three, mem_Ioi.mp hx]
    rw [e1, e2]
    have hx2 : x ^ 2 ≠ 0 := by positivity
    field_simp
    simp only [q]
    nlinarith [mul_pos hp (by linarith : (0 : ℝ) < Real.log x - 16 / 15)]

/-- Generic tail sandwich from pointwise midpoint / trapezoid inequalities and a primitive `P`
with `P → 0`, `P ≤ 0`. -/
lemma tail_sandwich (f P : ℝ → ℝ) (N : ℝ)
    (hU : ∀ i : ℕ, f (N + 1 + i) ≤ P (N + 1 / 2 + (i + 1)) - P (N + 1 / 2 + i))
    (hL : ∀ i : ℕ, P (N + (i + 1)) - P (N + i) ≤ (f (N + i) + f (N + (i + 1))) / 2)
    (hnn : ∀ i : ℕ, 0 ≤ f (N + i))
    (hPle : ∀ i : ℕ, P (N + 1 / 2 + i) ≤ 0)
    (hP : Tendsto P atTop (𝓝 0)) :
    Summable (fun i : ℕ ↦ f (N + 1 + i)) ∧
    -P N - f N / 2 ≤ ∑' i : ℕ, f (N + 1 + i) ∧ ∑' i : ℕ, f (N + 1 + i) ≤ -P (N + 1 / 2) := by
  have hnn1 : ∀ i : ℕ, 0 ≤ f (N + 1 + i) := fun i ↦ by
    have := hnn (i + 1); push_cast at this; rwa [show N + (i + 1) = N + 1 + i by ring] at this
  have hpart : ∀ M : ℕ, ∑ i ∈ Finset.range M, f (N + 1 + i) ≤ -P (N + 1 / 2) := by
    intro M
    calc ∑ i ∈ Finset.range M, f (N + 1 + i)
        ≤ ∑ i ∈ Finset.range M, (P (N + 1 / 2 + ((i + 1 : ℕ) : ℝ)) - P (N + 1 / 2 + (i : ℝ))) :=
          Finset.sum_le_sum fun i _ ↦ by push_cast; exact hU i
      _ = P (N + 1 / 2 + (M : ℝ)) - P (N + 1 / 2 + ((0 : ℕ) : ℝ)) :=
          Finset.sum_range_sub (fun i : ℕ ↦ P (N + 1 / 2 + (i : ℝ))) M
      _ ≤ -P (N + 1 / 2) := by push_cast; rw [add_zero]; linarith [hPle M]
  have hsum : Summable (fun i : ℕ ↦ f (N + 1 + i)) := summable_of_sum_range_le hnn1 hpart
  refine ⟨hsum, ?_, Real.tsum_le_of_sum_range_le hnn1 hpart⟩
  set t := ∑' i : ℕ, f (N + 1 + i)
  have hbound : ∀ M : ℕ, P (N + M) - P N ≤ f N / 2 + t := by
    intro M
    have tel : ∑ i ∈ Finset.range M, (P (N + ((i + 1 : ℕ) : ℝ)) - P (N + (i : ℝ))) =
        P (N + M) - P (N + ((0 : ℕ) : ℝ)) :=
      Finset.sum_range_sub (fun i : ℕ ↦ P (N + (i : ℝ))) M
    have hA : ∑ i ∈ Finset.range M, f (N + i) ≤ f N + t := by
      calc ∑ i ∈ Finset.range M, f (N + i) ≤ ∑ i ∈ Finset.range (M + 1), f (N + i) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (Nat.le_succ M))
              (fun i _ _ ↦ hnn i)
        _ = (∑ i ∈ Finset.range M, f (N + 1 + i)) + f N := by
            rw [Finset.sum_range_succ']; push_cast
            congr 1
            · exact Finset.sum_congr rfl fun i _ ↦ by ring_nf
            · simp
        _ ≤ t + f N := by gcongr; exact hsum.sum_le_tsum _ (fun i _ ↦ hnn1 i)
        _ = f N + t := by ring
    have hB : ∑ i ∈ Finset.range M, f (N + (i + 1)) ≤ t := by
      calc ∑ i ∈ Finset.range M, f (N + (i + 1)) = ∑ i ∈ Finset.range M, f (N + 1 + i) :=
            Finset.sum_congr rfl fun i _ ↦ by ring_nf
        _ ≤ t := hsum.sum_le_tsum _ (fun i _ ↦ hnn1 i)
    have hC : P (N + M) - P N ≤
        ∑ i ∈ Finset.range M, (f (N + i) + f (N + (i + 1))) / 2 := by
      have := Finset.sum_le_sum (s := Finset.range M) fun i (_ : i ∈ Finset.range M) ↦ hL i
      push_cast at tel this
      rw [add_zero] at tel
      linarith
    rw [← Finset.sum_div, Finset.sum_add_distrib] at hC
    linarith
  have hlim : Tendsto (fun M : ℕ ↦ P (N + M) - P N) atTop (𝓝 (0 - P N)) :=
    (hP.comp (tendsto_atTop_add_const_left _ N tendsto_natCast_atTop_atTop)).sub_const _
  have := le_of_tendsto' hlim hbound
  linarith

/-- Tail bounds for a convex, nonnegative `f` with primitive `P` on `(3, ∞)`. -/
lemma tail_of_convex (f P : ℝ → ℝ) (N : ℝ) (hN : 4 ≤ N) (hcv : ConvexOn ℝ (Ioi 3) f)
    (hcont : ∀ x, 3 < x → ContinuousAt f x) (hd : ∀ x, 3 < x → HasDerivAt P (f x) x)
    (hnn : ∀ x, 3 < x → 0 ≤ f x) (hPle : ∀ x, 3 < x → P x ≤ 0) (hP : Tendsto P atTop (𝓝 0)) :
    Summable (fun i : ℕ ↦ f (N + 1 + i)) ∧
    -P N - f N / 2 ≤ ∑' i : ℕ, f (N + 1 + i) ∧ ∑' i : ℕ, f (N + 1 + i) ≤ -P (N + 1 / 2) := by
  have hcO : ∀ a b, 3 < a → ContinuousOn f (Icc a b) := fun a b ha x hx ↦
    (hcont x (by linarith [hx.1])).continuousWithinAt
  have hcvI : ∀ a b, 3 < a → ConvexOn ℝ (Icc a b) f := fun a b ha ↦
    hcv.subset (fun x hx ↦ show x ∈ Ioi 3 by simp; linarith [hx.1]) (convex_Icc a b)
  have ftc : ∀ a b, 3 < a → a ≤ b → ∫ x in a..b, f x = P b - P a := fun a b ha hab ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hd x (by rw [uIcc_of_le hab] at hx; linarith [hx.1]))
      ((hcO a b ha).intervalIntegrable_of_Icc hab)
  have hi : ∀ i : ℕ, (0 : ℝ) ≤ i := fun i ↦ Nat.cast_nonneg i
  apply tail_sandwich f P N
  · intro i
    have hm := midpoint_le_integral (m := N + 1 + i) (δ := 1 / 2) (by norm_num)
      (hcvI _ _ (by linarith [hi i])) (hcO _ _ (by linarith [hi i]))
    rw [ftc _ _ (by linarith [hi i]) (by linarith)] at hm
    have e1 : N + 1 + i + 1 / 2 = N + 1 / 2 + (i + 1) := by ring
    have e2 : N + 1 + i - 1 / 2 = N + 1 / 2 + i := by ring
    rw [e1, e2] at hm; linarith
  · intro i
    have ht := integral_le_trapezoid (a := N + i) (b := N + (i + 1)) (by linarith)
      (hcvI _ _ (by linarith [hi i])) (hcO _ _ (by linarith [hi i]))
    rw [ftc _ _ (by linarith [hi i]) (by linarith)] at ht
    have e : N + (i + 1) - (N + i) = 1 := by ring
    rw [e, one_mul] at ht; exact ht
  · exact fun i ↦ hnn _ (by linarith [hi i])
  · exact fun i ↦ hPle _ (by linarith [hi i])
  · exact hP

/-! ### `g x = x^(-3/2)` with primitive `-2 x^(-1/2)` -/

noncomputable abbrev Pg (x : ℝ) : ℝ := -2 * x ^ (-(1 / 2 : ℝ))

lemma hasDerivAt_Pg (x : ℝ) (hx : 0 < x) : HasDerivAt Pg (g x) x := by
  have := (hasDerivAt_rpow' (-(1 / 2 : ℝ)) x hx).const_mul (-2)
  refine this.congr_deriv ?_
  rw [show (-(1 / 2 : ℝ)) - 1 = -(3 / 2 : ℝ) by norm_num]; ring

lemma tendsto_Pg : Tendsto Pg atTop (𝓝 0) := by
  have := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (-2)
  rw [mul_zero] at this
  exact this

lemma tail_g (N : ℝ) (hN : 4 ≤ N) :
    Summable (fun i : ℕ ↦ g (N + 1 + i)) ∧
    -Pg N - g N / 2 ≤ ∑' i : ℕ, g (N + 1 + i) ∧ ∑' i : ℕ, g (N + 1 + i) ≤ -Pg (N + 1 / 2) :=
  tail_of_convex g Pg N hN (convexOn_g.subset (Ioi_subset_Ioi (by norm_num)) (convex_Ioi 3))
    (fun x hx ↦ (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith))))
    (fun x hx ↦ hasDerivAt_Pg x (by linarith))
    (fun x hx ↦ (Real.rpow_pos_of_pos (by linarith) _).le)
    (fun x hx ↦ by simp only [Pg]; nlinarith [Real.rpow_pos_of_pos (by linarith : (0:ℝ) < x) (-(1 / 2 : ℝ))])
    tendsto_Pg

/-! ### `h x = log x · x^(-3/2)` with primitive `-2 (log x + 2) x^(-1/2)` -/

noncomputable abbrev Ph (x : ℝ) : ℝ := -2 * (Real.log x + 2) * x ^ (-(1 / 2 : ℝ))

lemma hasDerivAt_Ph (x : ℝ) (hx : 0 < x) : HasDerivAt Ph (h x) x := by
  have := (((Real.hasDerivAt_log hx.ne').add_const 2).const_mul (-2)).mul
    (hasDerivAt_rpow' (-(1 / 2 : ℝ)) x hx)
  have e1 : x ^ (-(1 / 2 : ℝ) - 1) = x ^ (-(3 / 2 : ℝ)) := by norm_num
  have e2 : x ^ (-(1 / 2 : ℝ)) = x * x ^ (-(3 / 2 : ℝ)) := by
    rw [show (-(1 / 2 : ℝ)) = 1 + (-(3 / 2 : ℝ)) by norm_num, Real.rpow_add hx, Real.rpow_one]
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  · rw [e1, e2]; field_simp; ring
  · simp only [Pi.mul_apply]

lemma tendsto_Ph : Tendsto Ph atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have := ((h1.add (h2.const_mul 2)).const_mul (-2))
  simp only [mul_zero, add_zero] at this
  refine this.congr' (eventually_gt_atTop 0 |>.mono fun x hx ↦ ?_)
  simp only [Ph]
  rw [Real.rpow_neg hx.le, div_eq_mul_inv]; ring

lemma tail_h (N : ℝ) (hN : 4 ≤ N) :
    Summable (fun i : ℕ ↦ h (N + 1 + i)) ∧
    -Ph N - h N / 2 ≤ ∑' i : ℕ, h (N + 1 + i) ∧ ∑' i : ℕ, h (N + 1 + i) ≤ -Ph (N + 1 / 2) :=
  tail_of_convex h Ph N hN convexOn_h
    (fun x hx ↦ (Real.continuousAt_log (by linarith)).mul
      (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith))))
    (fun x hx ↦ hasDerivAt_Ph x (by linarith))
    (fun x hx ↦ mul_nonneg (Real.log_nonneg (by linarith)) (Real.rpow_pos_of_pos (by linarith) _).le)
    (fun x hx ↦ by
      have := Real.rpow_pos_of_pos (by linarith : (0:ℝ) < x) (-(1 / 2 : ℝ))
      have := Real.log_nonneg (by linarith : (1:ℝ) ≤ x)
      simp only [Ph]; nlinarith)
    tendsto_Ph

end ZetaLogDerivValues.v1.ConvexTail
