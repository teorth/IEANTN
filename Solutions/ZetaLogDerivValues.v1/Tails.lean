/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bassem Abi-Farah
-/
import ConvexTail
import Two
import Partial2
import DerivAnalytic

/-!
# Convexity tails for `S = ∑ log n / n²` and `T = ∑ log² n / n²`, split at `2000`

`ConvexTail.tail_of_convex` asks for convexity on `(3, ∞)`. `log² x / x²` is only convex past
`e^{(5+√13)/6} ≈ 4.2`, so `tail_of_convex_on` below is the same argument with the left end `c` as
a parameter. With midpoint and trapezoid rules,

  `-P(N) - f(N)/2 ≤ ∑_{n > N} f(n) ≤ -P(N + 1/2)`,

which at `N = 2000` brackets each tail to about `10⁻¹⁰` — far tighter than the integral test
`Two.tail_bounds` used for `logDeriv_two`, whose width (`≈ 1.9 × 10⁻⁶` for `S`, `≈ 1.4 × 10⁻⁵` for `T`)
would not fit the budget of `deriv_logDeriv_neg_one`.

* `f₁ = log x / x²`, primitive `-(log x + 1)/x`, `f₁'' = (6 log x - 5)/x⁴ ≥ 0` on `(3, ∞)`;
* `f₂ = log² x / x²`, primitive `-(log² x + 2 log x + 2)/x`, `f₂'' = (6 log² x - 10 log x + 2)/x⁴ ≥ 0`
  on `(5, ∞)`.
-/

namespace ZetaLogDerivValues.v1.Tails

open Set Real Filter Topology MeasureTheory ConvexTail

/-- `ConvexTail.tail_of_convex` with the left end of the convexity interval a parameter. -/
lemma tail_of_convex_on (f P : ℝ → ℝ) (c N : ℝ) (hN : c + 1 ≤ N) (hcv : ConvexOn ℝ (Ioi c) f)
    (hcont : ∀ x, c < x → ContinuousAt f x) (hd : ∀ x, c < x → HasDerivAt P (f x) x)
    (hnn : ∀ x, c < x → 0 ≤ f x) (hPle : ∀ x, c < x → P x ≤ 0) (hP : Tendsto P atTop (𝓝 0)) :
    Summable (fun i : ℕ ↦ f (N + 1 + i)) ∧
    -P N - f N / 2 ≤ ∑' i : ℕ, f (N + 1 + i) ∧ ∑' i : ℕ, f (N + 1 + i) ≤ -P (N + 1 / 2) := by
  have hcO : ∀ a b, c < a → ContinuousOn f (Icc a b) := fun a b ha x hx ↦
    (hcont x (by linarith [hx.1])).continuousWithinAt
  have hcvI : ∀ a b, c < a → ConvexOn ℝ (Icc a b) f := fun a b ha ↦
    hcv.subset (fun x hx ↦ show x ∈ Ioi c by simp; linarith [hx.1]) (convex_Icc a b)
  have ftc : ∀ a b, c < a → a ≤ b → ∫ x in a..b, f x = P b - P a := fun a b ha hab ↦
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

/-! ### `f₁ = log x / x²` -/

noncomputable abbrev P1 (x : ℝ) : ℝ := -(Real.log x + 1) / x

lemma one_le_log {x : ℝ} (hx : 3 < x) : 1 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

lemma convexOn_f1 : ConvexOn ℝ (Ioi 3) Two.f := by
  refine convexOn_of_hasDerivAt2 isOpen_Ioi (convex_Ioi 3)
    (f1 := fun x ↦ (1 - 2 * Real.log x) / x ^ 3)
    (f2 := fun x ↦ (6 * Real.log x - 5) / x ^ 4) (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
    have h := (Real.hasDerivAt_log hx0.ne').div (hasDerivAt_pow 2 x) (by positivity)
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    field_simp; ring
  · have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
    have h := (((Real.hasDerivAt_log hx0.ne').const_mul 2).const_sub 1).div (hasDerivAt_pow 3 x)
      (by positivity)
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    field_simp; ring
  · have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
    have := one_le_log (mem_Ioi.mp hx)
    apply div_nonneg _ (by positivity)
    linarith

lemma tendsto_P1 : Tendsto P1 atTop (𝓝 0) := Two.tendsto_F

/-- The tail of `S` past `2000`. -/
lemma tail_S :
    Summable (fun i : ℕ ↦ Two.f (2000 + 1 + i)) ∧
    -P1 2000 - Two.f 2000 / 2 ≤ ∑' i : ℕ, Two.f (2000 + 1 + i) ∧
    ∑' i : ℕ, Two.f (2000 + 1 + i) ≤ -P1 (2000 + 1 / 2) :=
  tail_of_convex_on Two.f P1 3 2000 (by norm_num) convexOn_f1
    (fun x hx ↦ ((Real.continuousAt_log (by linarith)).div ((continuous_pow 2).continuousAt)
      (by positivity)))
    (fun x hx ↦ Two.hasDerivAt_F x (by linarith))
    (fun x hx ↦ Two.nonneg_f x (by linarith))
    (fun x hx ↦ by
      have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)
      simp only [P1]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    tendsto_P1

/-! ### `f₂ = log² x / x²` -/

noncomputable abbrev f2 (x : ℝ) : ℝ := Real.log x ^ 2 / x ^ 2

noncomputable abbrev P2 (x : ℝ) : ℝ := -(Real.log x ^ 2 + 2 * Real.log x + 2) / x

lemma exp_lt_five : Real.exp (8 / 5) < 5 := by leancert (trust := kernel)

lemma log_ge_85 {x : ℝ} (hx : 5 < x) : 8 / 5 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [exp_lt_five]

lemma convexOn_f2 : ConvexOn ℝ (Ioi 5) f2 := by
  refine convexOn_of_hasDerivAt2 isOpen_Ioi (convex_Ioi 5)
    (f1 := fun x ↦ (2 * Real.log x - 2 * Real.log x ^ 2) / x ^ 3)
    (f2 := fun x ↦ (6 * Real.log x ^ 2 - 10 * Real.log x + 2) / x ^ 4)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
    have h := ((Real.hasDerivAt_log hx0.ne').pow 2).div (hasDerivAt_pow 2 x) (by positivity)
    refine h.congr_deriv ?_
    simp only [Pi.pow_apply, Nat.cast_ofNat]
    field_simp; ring
  · have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
    have hl := Real.hasDerivAt_log hx0.ne'
    have h := ((hl.const_mul 2).sub ((hl.pow 2).const_mul 2)).div (hasDerivAt_pow 3 x)
      (by positivity)
    refine h.congr_deriv ?_
    simp only [Pi.pow_apply, Pi.sub_apply, Nat.cast_ofNat]
    field_simp; ring
  · have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
    have := log_ge_85 (mem_Ioi.mp hx)
    apply div_nonneg _ (by positivity)
    nlinarith [sq_nonneg (Real.log x - 8 / 5)]

lemma hasDerivAt_P2 (x : ℝ) (hx : 0 < x) : HasDerivAt P2 (f2 x) x := by
  have hl := Real.hasDerivAt_log hx.ne'
  have h := ((((hl.pow 2).add (hl.const_mul 2)).add_const 2).neg).div (hasDerivAt_id x) hx.ne'
  refine h.congr_deriv ?_
  simp only [id, Pi.pow_apply, Pi.add_apply, Pi.neg_apply, Nat.cast_ofNat]
  field_simp; ring

lemma tendsto_P2 : Tendsto P2 atTop (𝓝 0) := by
  have h2 := tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have h1 := tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h0 : Tendsto (fun t : ℝ ↦ 1 / t) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
  have := ((h2.add (h1.const_mul 2)).add (h0.const_mul 2)).neg
  simp only [pow_one, one_mul, add_zero, mul_zero, neg_zero] at this
  refine this.congr' (eventually_gt_atTop 0 |>.mono fun t ht ↦ ?_)
  simp only [P2]
  field_simp

/-- The tail of `T` past `2000`. -/
lemma tail_T :
    Summable (fun i : ℕ ↦ f2 (2000 + 1 + i)) ∧
    -P2 2000 - f2 2000 / 2 ≤ ∑' i : ℕ, f2 (2000 + 1 + i) ∧
    ∑' i : ℕ, f2 (2000 + 1 + i) ≤ -P2 (2000 + 1 / 2) :=
  tail_of_convex_on f2 P2 5 2000 (by norm_num) convexOn_f2
    (fun x hx ↦ (((Real.continuousAt_log (by linarith)).pow 2).div ((continuous_pow 2).continuousAt)
      (by positivity)))
    (fun x hx ↦ hasDerivAt_P2 x (by linarith))
    (fun x hx ↦ by positivity)
    (fun x hx ↦ by
      have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)
      simp only [P2]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith))
    tendsto_P2

/-! ### Splitting the series -/

lemma shift_eq (g : ℝ → ℝ) :
    (fun i : ℕ ↦ g (((i + 2001 : ℕ) : ℝ))) = fun i : ℕ ↦ g (2000 + 1 + (i : ℝ)) := by
  funext i; push_cast; ring_nf

lemma split (g : ℝ → ℝ) (hs : Summable (fun i : ℕ ↦ g (2000 + 1 + (i : ℝ)))) :
    Summable (fun n : ℕ ↦ g n) ∧
    ∑' n : ℕ, g n = ∑ n ∈ Finset.range 2001, g n + ∑' i : ℕ, g (2000 + 1 + (i : ℝ)) := by
  have hs' : Summable (fun i : ℕ ↦ g (((i + 2001 : ℕ) : ℝ))) := by rw [shift_eq]; exact hs
  have hsum : Summable (fun n : ℕ ↦ g n) := (summable_nat_add_iff 2001).mp hs'
  refine ⟨hsum, ?_⟩
  rw [← hsum.sum_add_tsum_nat_add 2001, shift_eq]

end ZetaLogDerivValues.v1.Tails
