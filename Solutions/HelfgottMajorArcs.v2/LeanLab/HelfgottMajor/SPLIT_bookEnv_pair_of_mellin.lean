module

public import LeanLab.HelfgottMajor.S16LargeSide

/-!
Pair the saddle estimates within each ordinate of the zero sum.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor
open Real LeanLab.HelfgottArcs SplitGaussian123 S16LargeSide
open scoped ComplexConjugate

/-- LEAF. Class MEDIUM. P0014 page 41, display 4.33, with the reflection
across the critical line. Apply Helfgott Part IV Theorem 15.1, page 380,
to strip points of complementary real parts at the same ordinate.
Convexity in the real part gives a bound by seven sixths of display 16.34. -/
theorem bookEnv_pair_of_mellin
    (hM : type_of% @S16LargeSide.book_theorem_15_1) (δ : ℝ) (s : ℂ)
    (hs0 : 0 ≤ s.re) (hs1 : s.re ≤ 1) (hδ : δ ≠ 0) (hsgn : δ * s.im < 0)
    (ht : max (4 * π ^ 2 * |δ|) 100 ≤ |s.im|) :
    ‖gaussianMellin δ s‖ + ‖gaussianMellin δ (1 - conj s)‖ ≤
      (7 / 6) * bookEnv δ |s.im| := by
  let t := |s.im|
  let v := 2 * π * |δ|
  let m := max (√t) v
  have ht100 : 100 ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 < t := by linarith
  have htδ : 4 * π ^ 2 * |δ| ≤ t := (le_max_left _ _).trans ht
  have hv : 0 < v := by dsimp [v]; positivity
  have hsqrt : 0 < √t := sqrt_pos.mpr ht0
  have hmp : 0 < m := lt_max_of_lt_left hsqrt
  have hst : √t ≤ t / 6 := by
    have h10 : (10 : ℝ) ≤ √t := le_sqrt_of_sq_le (by linarith)
    have hsq : (√t) ^ 2 = t := sq_sqrt ht0.le
    nlinarith only [h10, hsq, mul_nonneg (show 0 ≤ √t - 10 by linarith) hsqrt.le]
  have hvt : v ≤ t / 6 := by
    have hp : 0 ≤ π * |δ| := by positivity
    dsimp [v]
    nlinarith only [htδ, mul_nonneg (show 0 ≤ π - 3 by linarith [pi_gt_three]) hp]
  have hm : m ≤ t / 6 := max_le hst hvt
  let x := t / m
  have hx : 6 ≤ x := by
    change _ ≤ t / m
    rw [le_div_iff₀ hmp]
    linarith
  have hcase : max (4 * π * |δ|) 40 ≤ t := by
    have hp : 0 ≤ π * |δ| := by positivity
    exact max_le
      (by nlinarith only [htδ, mul_nonneg (show 0 ≤ π - 1 by linarith [pi_gt_three]) hp])
      (by linarith)
  let Z : ℝ := exp (-BookE.E (t / (π * δ) ^ 2) * t)
  let C := (1 + 5.6 / t) * (√(2 * π) / √t) * Z
  have hC : 0 ≤ C := by dsimp [C, Z]; positivity
  have hform (σ : ℝ) :
      (1 + 5.6 / t) * (√(2 * π) * t ^ (σ - 1 / 2) / m ^ σ) * Z =
        C * x ^ σ := by
    dsimp [C, x]
    rw [rpow_sub ht0, ← sqrt_eq_rpow, div_rpow ht0.le hmp.le]
    ring
  have h1 := hM δ s hs0 hs1 hδ hsgn hcase
  change ‖gaussianMellin δ s‖ ≤
    (1 + 5.6 / t) * (√(2 * π) * t ^ (s.re - 1 / 2) / m ^ s.re) * Z at h1
  rw [hform] at h1
  have hre : (1 - conj s).re = 1 - s.re := by simp
  have him : (1 - conj s).im = s.im := by simp
  have h2 := hM δ (1 - conj s) (by rw [hre]; linarith) (by rw [hre]; linarith) hδ
    (by rwa [him]) (by rwa [him])
  rw [hre, him] at h2
  change ‖gaussianMellin δ (1 - conj s)‖ ≤
    (1 + 5.6 / t) * (√(2 * π) * t ^ (1 - s.re - 1 / 2) / m ^ (1 - s.re)) * Z at h2
  rw [hform] at h2
  have hh (σ : ℝ) (h0 : 0 ≤ σ) (h1 : σ ≤ 1) : x ^ σ ≤ 1 + σ * (x - 1) := by
    have h := rpow_one_add_le_one_add_mul_self (s := x - 1) (by linarith) h0 h1
    rwa [show 1 + (x - 1) = x by ring] at h
  have hsum : x ^ s.re + x ^ (1 - s.re) ≤ 1 + x := by
    linarith only [hh s.re hs0 hs1, hh (1 - s.re) (by linarith) (by linarith)]
  have hmin : min 1 (√t / v) = √t / m := by
    rcases le_total v (√t) with h | h
    · dsimp only [m]
      rw [max_eq_left h, min_eq_left ((one_le_div hv).mpr h), div_self hsqrt.ne']
    · dsimp only [m]
      rw [max_eq_right h, min_eq_right ((div_le_one hv).mpr h)]
  have henv : bookEnv δ t = C * x := by
    change (1 + 5.6 / t) * (√(2 * π) * min 1 (√t / v)) * Z = C * x
    rw [hmin]
    dsimp only [C, x]
    have htm : √t / m = (t / m) / √t := by
      field_simp
      exact sq_sqrt ht0.le
    rw [htm]
    ring
  change _ ≤ (7 / 6) * bookEnv δ t
  rw [henv]
  calc
    _ ≤ C * (x ^ s.re + x ^ (1 - s.re)) := by linarith only [h1, h2]
    _ ≤ C * (1 + x) := mul_le_mul_of_nonneg_left hsum hC
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (show 1 + x ≤ (7 / 6 : ℝ) * x by linarith) hC
      linarith only [h]

end LeanLab.HelfgottMajor
