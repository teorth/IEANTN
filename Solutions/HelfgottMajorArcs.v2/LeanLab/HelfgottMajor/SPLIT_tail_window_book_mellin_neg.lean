module

public import Mathlib
public import LeanLab.HelfgottMajor.BookE
public import LeanLab.HelfgottMajor.Decomp454b
public import LeanLab.HelfgottMajor.Decomp511a
public import LeanLab.HelfgottMajor.Gamma503
public import LeanLab.HelfgottMajor.Prep1122BinetSplit
public import LeanLab.HelfgottMajor.SPLIT_book_opposite_mellin_positive_of_contour
public import LeanLab.PNTPort.ZetaZeros.GammaBounds

/-!
The vertical contour estimate for the opposite sign case of the twisted Gaussian Mellin transform.
Helfgott Part IV, Corollary 15.17, pages 408 and 409.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor.SplitGaussian123

open Real

/-- LEAF. Class EASY. Helfgott Part IV page 409 after displays 15.67 and 15.68.
For the choice beta equal to 0.4899, the remainder coefficient is at most 5.34309. -/
theorem book_contour_remainder_coefficient {σ t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (ht : 40 ≤ t) :
    √(160 / π) * exp (-10 * (0.4899 : ℝ) ^ 2) * (3 / 4) ^ σ * 20 ^ (σ / 2) +
      σ * (σ + 1) * (σ + 2) * (σ + 3) / (8 * 40 * (1 - 0.4899) ^ (σ + 4)) +
      σ * (σ + 1) / 2 + 0.00104 / t ≤ 5.34309 := by
  have hA : √(160 / π) ≤ 7.136497 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ pi_pos]
    nlinarith only [Real.pi_gt_d20]
  have hB : √(20 : ℝ) ≤ 4.472136 := by
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hExp : exp (-10 * (0.4899 : ℝ) ^ 2) ≤ 0.09071616 := by
    rw [show -10 * (0.4899 : ℝ) ^ 2 = -(10 * (0.4899 : ℝ) ^ 2) by ring, exp_neg]
    apply (inv_le_comm₀ (by positivity) (by norm_num)).2
    refine le_trans ?_ (sum_le_exp_of_nonneg (x := 10 * (0.4899 : ℝ) ^ 2) (by norm_num) 14)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hBase : (1 : ℝ) ≤ (3 / 4) * √20 := by
    have : (2 : ℝ) ≤ √20 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    linarith
  have hPow : ((3 / 4 : ℝ) ^ σ) * 20 ^ (σ / 2) ≤ (3 / 4) * √20 := by
    rw [show σ / 2 = (1 / 2 : ℝ) * σ by ring, rpow_mul (by norm_num : (0 : ℝ) ≤ 20),
      ← sqrt_eq_rpow, ← mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 4) (sqrt_nonneg _)]
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hBase hσ1
  have hFirst :
      √(160 / π) * exp (-10 * (0.4899 : ℝ) ^ 2) * (3 / 4) ^ σ * 20 ^ (σ / 2)
        ≤ 2.171432 := by
    calc
      _ = (√(160 / π) * exp (-10 * (0.4899 : ℝ) ^ 2)) * ((3 / 4) ^ σ * 20 ^ (σ / 2)) := by ring
      _ ≤ 7.136497 * 0.09071616 * ((3 / 4) * 4.472136) := by
        exact mul_le_mul (mul_le_mul hA hExp (exp_pos _).le (by norm_num))
          (hPow.trans (mul_le_mul_of_nonneg_left hB (by norm_num))) (by positivity) (by norm_num)
      _ ≤ _ := by norm_num
  have hNumerator : σ * (σ + 1) * (σ + 2) * (σ + 3) ≤ 24 := by
    calc
      _ ≤ (1 : ℝ) * 2 * 3 * 4 := by gcongr <;> linarith
      _ = _ := by norm_num
  have hDenominator : (1 - 0.4899 : ℝ) ^ (5 : ℝ) ≤ (1 - 0.4899 : ℝ) ^ (σ + 4) :=
    rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
  have hSecond :
      σ * (σ + 1) * (σ + 2) * (σ + 3) / (8 * 40 * (1 - 0.4899) ^ (σ + 4))
        ≤ 2.171625 := by
    calc
      _ ≤ 24 / (8 * 40 * (1 - 0.4899 : ℝ) ^ (5 : ℝ)) := by
        exact div_le_div₀ (by norm_num) hNumerator (by positivity)
          (mul_le_mul_of_nonneg_left hDenominator (by norm_num))
      _ ≤ _ := by rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, rpow_natCast]; norm_num
  have hThird : σ * (σ + 1) / 2 ≤ 1 := by nlinarith only [hσ0, hσ1, mul_nonneg hσ0 (sub_nonneg.mpr hσ1)]
  have hFourth : (0.00104 : ℝ) / t ≤ 0.000026 := by
    rw [div_le_iff₀ (by linarith : 0 < t)]
    linarith only [ht]
  linarith only [hFirst, hSecond, hThird, hFourth]

/-- LEAF. Class EASY. Helfgott Part IV page 409, display 15.67,
at beta equal to 0.4899. The explicit Gaussian tail factor is at most its value at
the minimum saddle height after extracting a factor of two over t. -/
theorem book_contour_saddle_tail {σ t y : ℝ} (hσ1 : σ ≤ 1)
    (ht : 40 ≤ t) (hy : 0 < y) (hyt : t / 2 ≤ y ^ 2) :
    exp (-(0.4899 : ℝ) ^ 2 * y ^ 2 / 2) / y ^ (1 - σ) ≤
      2 * exp (-10 * (0.4899 : ℝ) ^ 2) * 20 ^ ((σ + 1) / 2) / t := by
  have ht0 : 0 < t := by linarith
  have hy20 : 20 ≤ y ^ 2 := by linarith
  let a : ℝ := (σ + 1) / 2
  let b : ℝ := (0.4899 : ℝ) ^ 2
  have ha : a ≤ 1 := by dsimp [a]; linarith
  have hy_div : 1 ≤ y ^ 2 / 20 := (le_div_iff₀ (by norm_num)).2 (by linarith)
  have hA : (y ^ 2 / 20) ^ a ≤ y ^ 2 / 20 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hy_div ha
  have hB : y ^ 2 / 20 ≤ exp (b * (y ^ 2 - 20) / 2) := by
    have hlin : y ^ 2 / 20 - 1 ≤ b * (y ^ 2 - 20) / 2 := by
      dsimp [b]
      nlinarith only [hy20]
    have he := add_one_le_exp (y ^ 2 / 20 - 1)
    exact (by linarith only [he] : y ^ 2 / 20 ≤ exp (y ^ 2 / 20 - 1)).trans
      (exp_le_exp.mpr hlin)
  have hp : y ^ (σ + 1) / (20 : ℝ) ^ a ≤ exp (b * (y ^ 2 - 20) / 2) := by
    have he : (y ^ 2 / 20) ^ a = y ^ (σ + 1) / (20 : ℝ) ^ a := by
      rw [div_rpow (by positivity) (by norm_num)]
      congr 1
      rw [← rpow_natCast_mul hy.le]
      congr 1
      dsimp [a]
      ring
    rw [← he]
    exact hA.trans hB
  have hp' := (div_le_iff₀ (rpow_pos_of_pos (by norm_num : (0 : ℝ) < 20) a)).mp hp
  have hcore :
      exp (-b * y ^ 2 / 2) * y ^ (σ + 1) ≤ exp (-10 * b) * (20 : ℝ) ^ a := by
    calc
      _ ≤ exp (-b * y ^ 2 / 2) * (exp (b * (y ^ 2 - 20) / 2) * (20 : ℝ) ^ a) :=
        mul_le_mul_of_nonneg_left hp' (exp_pos _).le
      _ = _ := by
        rw [← mul_assoc, ← exp_add]
        congr 2
        ring
  change exp (-b * y ^ 2 / 2) / y ^ (1 - σ) ≤ 2 * exp (-10 * b) * (20 : ℝ) ^ a / t
  rw [show y ^ (1 - σ) = y ^ (-(σ + 1) + (2 : ℕ)) by
    congr 1
    ring,
    rpow_add_natCast hy.ne', rpow_neg hy.le, div_mul_eq_div_div, div_inv_eq_mul]
  calc
    _ ≤ (exp (-10 * b) * (20 : ℝ) ^ a) / y ^ 2 :=
      div_le_div_of_nonneg_right hcore (sq_nonneg _)
    _ ≤ (exp (-10 * b) * (20 : ℝ) ^ a) / (t / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hyt
    _ = _ := by ring

section

open Real

/-- LEAF. Class EASY. Helfgott Part IV pages 405 and 408, Lemma 15.14.
The square of the saddle ordinate is at least half the height.
The saddle modulus is at least the maximum of the square root of t and ell. -/
theorem book_right_saddle_size {ℓ t x y : ℝ} (hℓ : 0 < ℓ) (hx : 0 < x)
    (hy : 0 < y) (hxy : x ^ 2 = y * (y - ℓ)) (hxt : x * (2 * y - ℓ) = t) :
    ℓ ≤ y ∧ t / 2 ≤ y ^ 2 ∧ max (√t) ℓ ≤ √(x ^ 2 + y ^ 2) := by
  have hyℓ : ℓ ≤ y := by
    have hprod : 0 ≤ y * (y - ℓ) := by rw [← hxy]; positivity
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod hy)
  have hsq : x ^ 2 ≤ y ^ 2 := by
    nlinarith only [hxy, mul_nonneg hy.le hℓ.le]
  have hle : x ≤ y := (sq_le_sq₀ hx.le hy.le).mp hsq
  have hdy : 0 ≤ 2 * y - ℓ := by linarith
  have ht_le : t ≤ x ^ 2 + y ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_right hle hdy, hxy, hxt]
  refine ⟨hyℓ, by linarith only [ht_le, hsq], max_le ?_ ?_⟩
  · exact Real.sqrt_le_sqrt ht_le
  · exact le_sqrt_of_sq_le ((pow_le_pow_left₀ hℓ.le hyℓ 2).trans (by nlinarith only [sq_nonneg x]))

end

section

open Real

/-- LEAF. Class MEDIUM. Helfgott Part IV pages 405 and 409, Lemma 15.15.
At the cutoff of Corollary 15.17, the product of the coordinates divided by the
modulus of the right saddle is at least four thirds. -/
theorem book_right_saddle_ratio {ℓ t x y : ℝ} (hℓ : 0 < ℓ) (hx : 0 < x) (hy : 0 < y)
    (hxy : x ^ 2 = y * (y - ℓ)) (hxt : x * (2 * y - ℓ) = t)
    (ht40 : 40 ≤ t) (htℓ : 2 * ℓ ≤ t) :
    (4 / 3 : ℝ) ≤ x * y / √(x ^ 2 + y ^ 2) := by
  obtain ⟨hyℓ, hyt, _⟩ := book_right_saddle_size hℓ hx hy hxy hxt
  have hy20 : 20 ≤ y ^ 2 := by linarith
  have hs : 0 < √(x ^ 2 + y ^ 2) := by positivity
  have hsq : (16 / 9 : ℝ) * (x ^ 2 + y ^ 2) ≤ (x * y) ^ 2 := by
    by_cases h : y ≤ 7 / 6 * ℓ
    · have hx32 : 3 / 2 ≤ x := by
        have hd : 2 * y - ℓ ≤ 4 / 3 * ℓ := by linarith
        have hxd := mul_le_mul_of_nonneg_left hd hx.le
        by_contra! hxlt
        have hcontra := mul_pos hℓ (sub_pos.mpr hxlt)
        nlinarith only [htℓ, hxt, hxd, hcontra]
      have hmod : x ^ 2 + y ^ 2 ≤ (8 / 7 : ℝ) * y ^ 2 := by
        nlinarith only [hxy, mul_nonneg hy.le (show 0 ≤ 7 * ℓ - 6 * y by linarith)]
      have hxp : (9 / 4 : ℝ) ≤ x ^ 2 := by nlinarith only [hx32, sq_nonneg (x - 3 / 2)]
      nlinarith only [hmod, mul_le_mul_of_nonneg_right hxp (sq_nonneg y)]
    · have hscalar : (2 * y - ℓ) ≤ 8 * (y - ℓ) := by linarith
      have hmod : x ^ 2 + y ^ 2 ≤ 8 * x ^ 2 := by
        nlinarith only [hxy, mul_le_mul_of_nonneg_left hscalar hy.le]
      nlinarith only [hmod, mul_le_mul_of_nonneg_left hy20 (sq_nonneg x)]
  rw [le_div_iff₀ hs]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  norm_num [mul_pow, sq_sqrt (by positivity : 0 ≤ x ^ 2 + y ^ 2)] at ⊢
  simpa only [mul_pow] using hsq

end

section

open Real

/-- LEAF. Class MEDIUM. Helfgott Part IV pages 393 to 395, displays 15.25 and 15.31.
The right saddle has positive real and imaginary coordinates. These satisfy
the two real equations for the saddle and the ordinate formula using upsilon. -/
theorem book_right_saddle_exists {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x ^ 2 = y * (y - ℓ) ∧ x * (2 * y - ℓ) = t ∧
      2 * y - ℓ = ℓ * BookE.ups (4 * t / ℓ ^ 2) := by
  let r := 4 * t / ℓ ^ 2
  let u := BookE.ups r
  let j := √(1 + r ^ 2)
  have hr : 0 < r := by dsimp [r]; positivity
  have hj : j ^ 2 = 1 + r ^ 2 := sq_sqrt (by positivity)
  have hju : j = 2 * u ^ 2 - 1 := by
    have hu : u ^ 2 = (1 + j) / 2 := sq_sqrt (by positivity)
    linarith only [hu]
  have hu0 : 0 < u := sqrt_pos.mpr (by positivity)
  have hru : r ^ 2 = 4 * u ^ 2 * (u ^ 2 - 1) := by
    rw [hju] at hj
    linarith only [show (2 * u ^ 2 - 1) ^ 2 = 4 * u ^ 2 * (u ^ 2 - 1) + 1 by ring, hj]
  let y := ℓ * (1 + u) / 2
  let x := t / (ℓ * u)
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < y := by dsimp [y]; positivity
  have hyu : 2 * y - ℓ = ℓ * u := by dsimp [y]; ring
  have hxu : x * (ℓ * u) = t := by dsimp [x]; field_simp
  have hprod : r * ℓ ^ 2 = 4 * t := by dsimp [r]; field_simp
  refine ⟨x, y, hx, hy, ?_, by rw [hyu]; exact hxu, hyu⟩
  have hsq : x ^ 2 * (ℓ * u) ^ 2 = t ^ 2 := by rw [← mul_pow, hxu]
  have hsq' : r ^ 2 * ℓ ^ 4 = 16 * t ^ 2 := by
    calc
      _ = (r * ℓ ^ 2) ^ 2 := by ring
      _ = _ := by rw [hprod]; ring
  apply (mul_left_inj' (show (ℓ * u) ^ 2 ≠ 0 by positivity)).mp
  calc
    x ^ 2 * (ℓ * u) ^ 2 = t ^ 2 := hsq
    _ = (r ^ 2 * ℓ ^ 4) / 16 := by linarith only [hsq']
    _ = (y * (y - ℓ)) * (ℓ * u) ^ 2 := by rw [hru]; dsimp [y]; ring

end

section

open Real

/-- LEAF. Class EASY. Helfgott Part IV page 395, display 15.33.
In the right half plane the complex argument equals the arctangent of the coordinate ratio. -/
theorem book_arg_vertical {x : ℝ} (hx : 0 < x) (v : ℝ) :
    Complex.arg ((x : ℂ) + (v : ℂ) * Complex.I) = arctan (v / x) := by
  let z : ℂ := (x : ℂ) + (v : ℂ) * Complex.I
  have hre : z.re = x := by simp [z, Complex.mul_re]
  have him : z.im = v := by simp [z, Complex.mul_im]
  have h := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hre ▸ hx))
  have hy := Real.arctan_tan (abs_lt.mp h).1 (abs_lt.mp h).2
  rw [Complex.tan_arg, hre, him] at hy
  exact hy.symm

end

section

open Real

/-- LEAF. Class MEDIUM. Helfgott Part IV page 408, displays 15.64 to 15.66.
The saddle exponent after the vertical representation factor is pi t over two minus E times t. -/
theorem book_vertical_saddle_rate {ℓ t x y : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t)
    (hx : 0 < x) (hy : 0 < y) (hxy : x ^ 2 = y * (y - ℓ))
    (hyu : 2 * y - ℓ = ℓ * BookE.ups (4 * t / ℓ ^ 2)) :
    -ℓ ^ 2 / 2 + ((x ^ 2 - y ^ 2) / 2 + ℓ * y + t * arctan (y / x)) =
      π * t / 2 - BookE.E (4 * t / ℓ ^ 2) * t := by
  let r := 4 * t / ℓ ^ 2
  let u := BookE.ups r
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hu : 0 < u := sqrt_pos.mpr (by positivity)
  have hre : z.re = x := by simp [z, Complex.mul_re]
  have him : z.im = y := by simp [z, Complex.mul_im]
  have hz : z ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hre, hx.ne'] at this
  have hnorm : ‖z‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    ring
  have harg : z.arg = arctan (y / x) := book_arg_vertical hx y
  have hc : cos (2 * z.arg) = -(1 / u) := by
    rw [Real.cos_two_mul, Complex.cos_arg hz, hre, div_pow, hnorm]
    have hq : 0 < x ^ 2 + y ^ 2 := by positivity
    change 2 * (x ^ 2 / (x ^ 2 + y ^ 2)) - 1 = -(1 / u)
    have huq : (x ^ 2 + y ^ 2) = y * (ℓ * u) := by
      change 2 * y - ℓ = ℓ * u at hyu
      nlinarith only [hxy, congrArg (fun v : ℝ => y * v) hyu]
    field_simp
    linear_combination u * hxy + huq
  have ha0 : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr (him ▸ hy.le)
  have ha1 : z.arg < π / 2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (hre ▸ hx))
  have ha : 2 * arctan (y / x) = π - arccos (1 / u) := by
    have hh := Real.arccos_cos (show 0 ≤ 2 * z.arg by linarith) (show 2 * z.arg ≤ π by linarith)
    rw [hc, Real.arccos_neg, harg] at hh
    exact hh.symm
  have hpu : (u - 1) / r * t = (u - 1) * ℓ ^ 2 / 4 := by
    dsimp [r]
    field_simp
  change _ = π * t / 2 - BookE.E r * t
  unfold BookE.E
  change _ = π * t / 2 - (arccos (1 / u) / 2 - (u - 1) / r) * t
  rw [sub_mul, hpu]
  change 2 * y - ℓ = ℓ * u at hyu
  nlinarith only [hxy, congrArg (fun v : ℝ => ℓ * v) hyu,
    congrArg (fun v : ℝ => t * v) ha]

end

section

open Real Set

/-- LEAF. Class MEDIUM. Helfgott Part IV page 399, Lemma 15.8.
For a tangent point at least one, arctangent lies below the tangent down to
minus twice the tangent point. -/
theorem book_arctan_tangent {a v : ℝ} (ha : 1 ≤ a) (hv : -2 * a ≤ v) :
    arctan v ≤ arctan a + (v - a) / (1 + a ^ 2) := by
  let g : ℝ → ℝ := fun z => arctan a + (z - a) / (1 + a ^ 2) - arctan z
  have hderiv (z : ℝ) :
      HasDerivAt g (1 / (1 + a ^ 2) - 1 / (1 + z ^ 2)) z := by
    have h := ((((hasDerivAt_id z).sub_const a).div_const (1 + a ^ 2)).const_add (arctan a)).sub
      (hasDerivAt_arctan z)
    convert h using 1 <;> try with_reducible_and_instances rfl
    rfl
  have hcont : Continuous g := continuous_iff_continuousAt.mpr fun z => (hderiv z).continuousAt
  have hnonneg {z : ℝ} (hz : a ^ 2 ≤ z ^ 2) :
      0 ≤ 1 / (1 + a ^ 2) - 1 / (1 + z ^ 2) := by
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hnonpos {z : ℝ} (hz : z ^ 2 ≤ a ^ 2) :
      1 / (1 + a ^ 2) - 1 / (1 + z ^ 2) ≤ 0 :=
    sub_nonpos.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hga : g a = 0 := by simp [g]
  have hgneg : 0 ≤ g (-2 * a) := by
    have h1 : π / 4 ≤ arctan a := by simpa only [arctan_one] using arctan_mono ha
    have h2 : π / 4 ≤ arctan (2 * a) := by
      simpa only [arctan_one] using arctan_mono (show 1 ≤ 2 * a by linarith)
    have h3 : 3 * a / (1 + a ^ 2) ≤ 3 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [sq_nonneg (a - 1)]
    dsimp [g]
    rw [show -2 * a = -(2 * a) by ring, arctan_neg]
    rw [show -(2 * a) - a = -(3 * a) by ring, neg_div]
    linarith only [h1, h2, h3, Real.pi_gt_three]
  suffices hg : 0 ≤ g v by dsimp [g] at hg; linarith only [hg]
  rcases le_or_gt v (-a) with hleft | hmid
  · have hmono : MonotoneOn g (Iic (-a)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Iic _) hcont.continuousOn ?_ ?_
      · intro z _
        exact (hderiv z).differentiableAt.differentiableWithinAt
      · intro z hz
        rw [(hderiv z).deriv]
        have hz' : z ∈ Iic (-a) := interior_subset hz
        have hza : a ≤ -z := by linarith only [show z ≤ -a from hz']
        have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ a) hza 2
        exact hnonneg (by simpa only [neg_sq] using hsq)
    exact hgneg.trans (hmono (show -2 * a ∈ Iic (-a) by change -2 * a ≤ -a; linarith) hleft hv)
  rcases le_or_gt v a with hmid' | hright
  · have hanti : AntitoneOn g (Icc (-a) a) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont.continuousOn ?_ ?_
      · intro z _
        exact (hderiv z).differentiableAt.differentiableWithinAt
      · intro z hz
        rw [(hderiv z).deriv]
        have hz' : z ∈ Icc (-a) a := interior_subset hz
        have hh : 0 ≤ (a - z) * (a + z) := mul_nonneg (sub_nonneg.mpr hz'.2)
          (by linarith only [hz'.1])
        exact hnonpos (by nlinarith only [hh])
    exact hga ▸ hanti ⟨hmid.le, hmid'⟩ ⟨by linarith, le_rfl⟩ hmid'
  · have hmono : MonotoneOn g (Ici a) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici _) hcont.continuousOn ?_ ?_
      · intro z _
        exact (hderiv z).differentiableAt.differentiableWithinAt
      · intro z hz
        rw [(hderiv z).deriv]
        have hz' : z ∈ Ici a := interior_subset hz
        exact hnonneg (pow_le_pow_left₀ (by linarith) hz' 2)
    rw [← hga]
    exact hmono (Set.mem_Ici.mpr (le_refl a)) hright.le hright.le

end

section

open Real MeasureTheory Set Filter

/-- LEAF. Class EASY. Helfgott Part IV page 402, the even moment calculation in
Proposition 15.10, at order two and Gaussian parameter one. -/
theorem book_gaussian_second_moment :
    (∫ w : ℝ in Ioi 0, w ^ 2 * exp (-(1 / 2) * w ^ 2)) = √(2 * π) / 2 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show -(2 + 1) / (2 : ℝ) = -1 / 2 - 1 by norm_num,
    show (2 + 1) / (2 : ℝ) = 1 / 2 + 1 by norm_num,
    Real.rpow_sub (by norm_num), Real.rpow_one, Real.Gamma_add_one (by norm_num)] at h
  have h0 := integral_exp_neg_mul_rpow (p := 2) (b := 1 / 2) (by norm_num) (by norm_num)
  rw [Real.Gamma_add_one (by norm_num)] at h0
  calc
    _ = (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) / (1 / 2) * (1 / 2) * ((1 / 2) * Gamma (1 / 2)) := by
      simpa only [Real.rpow_two, neg_div] using h
    _ = (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) * ((1 / 2) * Gamma (1 / 2)) := by ring
    _ = ∫ w : ℝ in Ioi 0, exp (-(1 / 2) * w ^ 2) := by
      simpa only [Real.rpow_two, neg_div] using h0.symm
    _ = _ := by
      have hG := integral_gaussian_Ioi (1 / 2 : ℝ)
      rwa [show π / (1 / 2) = 2 * π by ring] at hG

end

section

open Real MeasureTheory Set Filter

/-- LEAF. Class EASY. Helfgott Part IV pages 402 and 404, displays 15.49 and 15.57.
Projection onto the saddle radius bounds the reciprocal radii on a central half window. -/
theorem book_center_radius_projection {x y w : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hw : 0 ≤ w) (hwy : w ≤ y / 2) :
    let q := x ^ 2 + y ^ 2
    let L := √q
    let a := y * w / q
    0 ≤ a ∧ a ≤ 1 / 2 ∧ a ^ 2 ≤ w ^ 2 / q ∧
      L / √(x ^ 2 + (y + w) ^ 2) ≤ 1 / (1 + a) ∧
      L / √(x ^ 2 + (y - w) ^ 2) ≤ 1 / (1 - a) := by
  let q := x ^ 2 + y ^ 2
  let L := √q
  let a := y * w / q
  have hq : 0 < q := by dsimp [q]; positivity
  have hL : 0 < L := sqrt_pos.mpr hq
  have hLsq : L ^ 2 = q := sq_sqrt hq.le
  have haq : a * q = y * w := by dsimp [a]; field_simp
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hay : y ^ 2 ≤ q := by dsimp [q]; nlinarith only [sq_nonneg x]
  have ha : a ≤ 1 / 2 := by
    dsimp [a]
    rw [div_le_iff₀ hq]
    nlinarith only [hay, mul_le_mul_of_nonneg_left hwy hy.le]
  have hproject (u : ℝ) : (q + y * u) / L ≤ √(x ^ 2 + (y + u) ^ 2) := by
    apply le_sqrt_of_sq_le
    rw [div_pow, hLsq, div_le_iff₀ hq]
    dsimp [q]
    nlinarith only [mul_nonneg (sq_nonneg x) (sq_nonneg u)]
  have hplus : L / √(x ^ 2 + (y + w) ^ 2) ≤ 1 / (1 + a) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hp := hproject w
    rw [div_le_iff₀ hL] at hp
    apply (mul_le_mul_iff_of_pos_right hL).mp
    calc
      L * (1 + a) * L = q + y * w := by
        rw [show L * (1 + a) * L = L ^ 2 * (1 + a) by ring, hLsq]
        nlinarith only [haq]
      _ ≤ _ := by simpa only [one_mul] using hp
  have hminus : L / √(x ^ 2 + (y - w) ^ 2) ≤ 1 / (1 - a) := by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    have hp := hproject (-w)
    rw [div_le_iff₀ hL] at hp
    apply (mul_le_mul_iff_of_pos_right hL).mp
    calc
      L * (1 - a) * L = q + y * -w := by
        rw [show L * (1 - a) * L = L ^ 2 * (1 - a) by ring, hLsq]
        nlinarith only [haq]
      _ ≤ _ := by simpa only [one_mul, sub_eq_add_neg] using hp
  have ha2 : a ^ 2 ≤ w ^ 2 / q := by
    rw [le_div_iff₀ hq]
    have hfact : a ^ 2 * q ^ 2 = (y * w) ^ 2 := by
      rw [← mul_pow, haq]
    apply (mul_le_mul_iff_of_pos_right hq).mp
    nlinarith only [hfact, mul_le_mul_of_nonneg_right hay (sq_nonneg w)]
  exact ⟨ha0, ha, ha2, hplus, hminus⟩

/-- LEAF. Class MEDIUM. Helfgott Part IV pages 402 and 404, displays 15.49 and 15.57.
An even quadratic majorant for the paired central Gaussian weight on the central half window.
Projection onto the saddle radius bounds the two reciprocal distances. -/
theorem book_gaussian_center_pair {x y w σ : ℝ} (hx : 0 < x) (hy : 0 < y) (hw : 0 ≤ w)
    (hwy : w ≤ y / 2) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    (√(x ^ 2 + y ^ 2) / √(x ^ 2 + (y + w) ^ 2)) ^ σ +
      (√(x ^ 2 + y ^ 2) / √(x ^ 2 + (y - w) ^ 2)) ^ σ ≤
        2 * (1 + (4 / 3) * w ^ 2 / (x ^ 2 + y ^ 2)) := by
  let q := x ^ 2 + y ^ 2
  let L := √q
  let a := y * w / q
  obtain ⟨ha0, ha, ha2, hplus, hminus⟩ := book_center_radius_projection hx hy hw hwy
  change 0 ≤ a at ha0
  change a ≤ 1 / 2 at ha
  change a ^ 2 ≤ w ^ 2 / q at ha2
  have hlinear (z : ℝ) (hz : 0 ≤ z) : z ^ σ ≤ 1 + (z - 1) * σ := by
    have hh := rpow_one_add_le_one_add_mul_self (s := z - 1) (by linarith) hσ0 hσ1
    rw [show 1 + (z - 1) = z by ring, mul_comm σ] at hh
    exact hh
  have hpos : 0 < 1 - a ^ 2 := by nlinarith only [ha0, ha, mul_nonneg ha0 (sub_nonneg.mpr ha)]
  have hfracs : 1 / (1 + a) + 1 / (1 - a) = 2 / (1 - a ^ 2) := by
    field_simp [show (1 + a) ≠ 0 by positivity, show (1 - a) ≠ 0 by linarith, hpos.ne']
    ring
  have hrecip : 2 / (1 - a ^ 2) ≤ 2 * (1 + (4 / 3) * w ^ 2 / q) := by
    calc
      _ = 2 * (1 + a ^ 2 / (1 - a ^ 2)) := by
        field_simp [hpos.ne']
        ring
      _ ≤ 2 * (1 + (4 / 3) * w ^ 2 / q) := by
        have hinv : 1 / (1 - a ^ 2) ≤ 4 / 3 := by
          rw [div_le_iff₀ hpos]
          have := pow_le_pow_left₀ ha0 ha 2
          nlinarith only [this]
        have hh := mul_le_mul ha2 hinv (by positivity) (by positivity)
        simp only [one_div, ← div_eq_mul_inv] at hh
        rw [mul_div_assoc]
        linarith only [hh, mul_comm (4 / 3 : ℝ) (w ^ 2 / q)]
  change (L / _) ^ σ + (L / _) ^ σ ≤ _
  have hp := (Real.rpow_le_rpow (by positivity) hplus hσ0).trans
    (hlinear (1 / (1 + a)) (by positivity))
  have ham : 0 < 1 - a := by linarith
  have hm := (Real.rpow_le_rpow (by positivity) hminus hσ0).trans
    (hlinear (1 / (1 - a)) (div_nonneg zero_le_one ham.le))
  have hsum := mul_le_mul_of_nonneg_right (hfracs.trans_le hrecip) hσ0
  have hnonneg : 0 ≤ (4 / 3) * w ^ 2 / q := by positivity
  nlinarith only [hp, hm, hsum, mul_nonneg hnonneg (sub_nonneg.mpr hσ1)]

end

section

open Complex MeasureTheory Set Filter
open scoped Topology

/-- LEAF. Class MEDIUM. Helfgott Part IV pages 390 and 392, displays 15.21 and 15.22.
The Laplace factor obtained from Euler's Gamma integral allows a complex rate
with positive real part. -/
theorem book_complex_gamma_laplace {s w : ℂ} (hs : 0 < s.re) (hw : 0 < w.re) :
    ∫ x : ℝ in Ioi 0, (x : ℂ) ^ (s - 1) * Complex.exp (-w * x) =
      w ^ (-s) * Complex.Gamma s := by
  let U : Set ℂ := {z | 0 < z.re}
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℂ → ℝ → ℂ := fun z x => (x : ℂ) ^ (s - 1) * Complex.exp (-z * x)
  let F' : ℂ → ℝ → ℂ := fun z x => F z x * (-x)
  have hFc (z : ℂ) : ContinuousOn (F z) (Ioi 0) := by
    refine (Complex.continuous_ofReal.continuousOn.cpow_const
      (fun x hx => Complex.ofReal_mem_slitPlane.mpr hx)).mul ?_
    exact Continuous.continuousOn (by fun_prop)
  have hopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hF : DifferentiableOn ℂ (fun z => ∫ x, F z x ∂μ) U := by
    intro z hz
    have hz0 : 0 < z.re := hz
    let V : Set ℂ := {v | z.re / 2 < v.re}
    have hV : V ∈ 𝓝 z := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by
      show z.re / 2 < z.re
      linarith)
    have hpow : -1 < s.re - 1 := by linarith
    have hzhalf : 0 < z.re / 2 := by positivity
    have hF_bound : Integrable (F z) μ := by
      apply (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hpow one_pos hz0).mono'
        ((hFc z).aestronglyMeasurable measurableSet_Ioi)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx
      simp [F, Complex.norm_cpow_eq_rpow_re_of_pos hx0, mul_re, norm_exp, Real.rpow_one]
    have hderiv (v : ℂ) (x : ℝ) : HasDerivAt (fun u => F u x) (F' v x) v := by
      dsimp [F', F]
      have hd := (hasDerivAt_id v).neg.mul_const (x : ℂ)
      simpa only [Pi.neg_apply, id_eq, neg_mul, one_mul, mul_assoc] using
        hd.cexp.const_mul ((x : ℂ) ^ (s - 1))
    have hnorm : ∀ᵐ x ∂μ, ∀ v ∈ V, ‖F' v x‖ ≤
        x ^ s.re * Real.exp (-(z.re / 2) * x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx v hv
      have hx0 : 0 < x := hx
      have hv' : z.re / 2 ≤ v.re := le_of_lt hv
      simp only [F', F, norm_mul, norm_neg, norm_real, Real.norm_eq_abs, abs_of_pos hx0,
        Complex.norm_cpow_eq_rpow_re_of_pos hx0, sub_re, one_re, norm_exp, mul_re,
        ofReal_re, ofReal_im, mul_zero, sub_zero, neg_re]
      rw [mul_right_comm, ← Real.rpow_add_one hx0.ne', sub_add_cancel]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hv' hx0.le]))
        (Real.rpow_nonneg hx0.le _)
    have hmaj : Integrable (fun x : ℝ => x ^ s.re * Real.exp (-(z.re / 2) * x)) μ := by
      change IntegrableOn _ (Ioi (0 : ℝ))
      simpa only [Real.rpow_one] using
        (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s.re) (by linarith)
          one_pos hzhalf)
    have hF'_meas : AEStronglyMeasurable (F' z) μ :=
      ((hFc z).mul (Complex.continuous_ofReal.neg.continuousOn)).aestronglyMeasurable measurableSet_Ioi
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hV
      (.of_forall fun v => (hFc v).aestronglyMeasurable measurableSet_Ioi) hF_bound
      hF'_meas hnorm hmaj (.of_forall fun x v _ => hderiv v x)).2.differentiableAt.differentiableWithinAt
  have hG : DifferentiableOn ℂ (fun z => z ^ (-s) * Complex.Gamma s) U := by
    intro z hz
    exact ((differentiableAt_id.cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inl hz))).mul_const
      _).differentiableWithinAt
  have hreal (r : ℝ) (hr : 0 < r) :
      (∫ x, F (r : ℂ) x ∂μ) = (r : ℂ) ^ (-s) * Complex.Gamma s := by
    rw [Complex.cpow_neg, ← Complex.inv_cpow_ofReal_nonneg hr.le]
    simpa only [F, μ, ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      neg_mul, one_div] using Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hr
  have hconv : Convex ℝ U := convex_halfSpace_re_gt 0
  have hclose : ∃ᶠ z : ℂ in 𝓝[≠] (1 : ℂ),
      (∫ x, F z x ∂μ) = z ^ (-s) * Complex.Gamma s := by
    have hcast : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds |>.trans (by simp)
      · filter_upwards [self_mem_nhdsWithin] with r hr
        simpa using hr
    have hpos : ∀ᶠ x : ℝ in 𝓝[≠] (1 : ℝ), 0 < x := (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
      (s := {(1 : ℝ)}ᶜ))
    exact hcast.frequently ((hpos.mono hreal).frequently)
  exact (hF.analyticOnNhd hopen).eqOn_of_preconnected_of_frequently_eq
    (hG.analyticOnNhd hopen) hconv.isPreconnected (show (1 : ℂ) ∈ U by simp [U]) hclose hw

end

section

open Complex MeasureTheory Set Filter
open scoped Topology

/-- LEAF. Class EASY. Helfgott Part IV pages 389 and 392, displays 15.20 and 15.22.
The translated Gaussian integral evaluates the exponential kernel for the vertical line. -/
theorem book_vertical_gaussian_kernel (c d x : ℝ) :
    (∫ y : ℝ, Complex.exp (((c : ℂ) + (y : ℂ) * I) ^ 2 / 2 +
      ((d : ℂ) * I - x) * ((c : ℂ) + (y : ℂ) * I))) =
      (Real.sqrt (2 * Real.pi) : ℂ) *
        Complex.exp ((d : ℂ) ^ 2 / 2 - (x : ℂ) ^ 2 / 2 + (d : ℂ) * x * I) := by
  let l : ℂ := (d : ℂ) * I - x
  have hexp (y : ℝ) : ((c : ℂ) + (y : ℂ) * I) ^ 2 / 2 + l * ((c : ℂ) + (y : ℂ) * I) =
      (-1 / 2 : ℂ) * y ^ 2 + (I * ((c : ℂ) + l)) * y + ((c : ℂ) ^ 2 / 2 + l * c) := by
    linear_combination ((y : ℂ) ^ 2 / 2) * Complex.I_sq
  change (∫ y : ℝ, Complex.exp (((c : ℂ) + (y : ℂ) * I) ^ 2 / 2 +
    l * ((c : ℂ) + (y : ℂ) * I))) = _
  simp_rw [hexp]
  rw [integral_cexp_quadratic (by norm_num : (-1 / 2 : ℂ).re < 0)]
  congr 1
  · rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    congr 1
    · push_cast
      ring
    · norm_num
  · congr 1
    have hI (z : ℂ) : (I * z) ^ 2 = - z ^ 2 := by simp [mul_pow, Complex.I_sq]
    rw [hI]
    dsimp [l]
    linear_combination -((d : ℂ) ^ 2 / 2) * Complex.I_sq

end

section

open Complex MeasureTheory Set Filter
open scoped Topology

set_option maxHeartbeats 1000000 in
/-- LEAF. Class MEDIUM. Helfgott Part IV page 392, display 15.22.
For strictly positive real part, the twisted Gaussian Mellin integral is a vertical
integral in the right half plane. The factor from the contour differential is cancelled. -/
theorem book_twisted_mellin_vertical (δ : ℝ) (s : ℂ) (hs : 0 < s.re) {c : ℝ} (hc : 0 < c) :
    gaussianMellin δ s =
      Complex.exp (-((2 * (Real.pi : ℂ) * δ) ^ 2) / 2) * Complex.Gamma s /
        (Real.sqrt (2 * Real.pi) : ℂ) *
          ∫ y : ℝ, Complex.exp (((c : ℂ) + (y : ℂ) * I) ^ 2 / 2 +
            (2 * (Real.pi : ℂ) * δ) * I * ((c : ℂ) + (y : ℂ) * I)) *
              ((c : ℂ) + (y : ℂ) * I) ^ (-s) := by
  let d : ℝ := 2 * Real.pi * δ
  let u : ℝ → ℂ := fun y => (c : ℂ) + (y : ℂ) * I
  let G : ℝ → ℂ := fun y => Complex.exp (u y ^ 2 / 2 + (d : ℂ) * I * u y)
  let K : ℝ → ℝ → ℂ := fun x y => (x : ℂ) ^ (s - 1) * Complex.exp (-u y * x) * G y
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let C : ℂ := (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp ((d : ℂ) ^ 2 / 2)
  have hroot : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hC : C ≠ 0 := mul_ne_zero hroot (Complex.exp_ne_zero _)
  have hu (y : ℝ) : (u y).re = c := by simp [u, Complex.mul_re]
  have hK : Integrable (Function.uncurry K) (μ.prod volume) := by
    have hX : Integrable (fun x : ℝ => x ^ (s.re - 1) * Real.exp (-c * x)) μ := by
      change IntegrableOn _ (Ioi (0 : ℝ))
      simpa only [Real.rpow_one] using
        integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s.re - 1) (by linarith) one_pos hc
    have hY : Integrable (fun y : ℝ => Real.exp (-(1 / 2 : ℝ) * (y + d) ^ 2 +
        (c ^ 2 + d ^ 2) / 2)) := by
      have hI := (integrable_cexp_quadratic' (by norm_num : (-(1 / 2) : ℂ).re < 0)
        (-(d : ℂ)) ((c : ℂ) ^ 2 / 2)).norm
      refine hI.congr (.of_forall fun y => ?_)
      dsimp only
      rw [Complex.norm_exp]
      congr 1
      have hr : (-(1 / 2) : ℂ) * (y : ℂ) ^ 2 + -(d : ℂ) * y + (c : ℂ) ^ 2 / 2 =
          ((-(1 / 2 : ℝ) * y ^ 2 - d * y + c ^ 2 / 2 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hr, Complex.ofReal_re]
      ring
    refine (hX.mul_prod hY).mono' ?_ ?_
    · have hfun : ContinuousOn (Function.uncurry K) (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
        have hx : ContinuousOn (fun w : ℝ × ℝ => (w.1 : ℂ) ^ (s - 1))
            (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
          exact (Complex.continuous_ofReal.comp continuous_fst).continuousOn.cpow_const
            (fun w hw => Complex.ofReal_mem_slitPlane.mpr hw.1)
        dsimp [Function.uncurry, K]
        exact (hx.mul (show Continuous (fun w : ℝ × ℝ =>
          Complex.exp (-u w.2 * w.1)) by dsimp [u]; fun_prop).continuousOn).mul
          (show Continuous (fun w : ℝ × ℝ => G w.2) by dsimp [G, u]; fun_prop).continuousOn
      have hp := Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (Ioi (0 : ℝ)) univ
      rw [Measure.restrict_univ] at hp
      dsimp only [μ]
      rw [hp]
      exact hfun.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
    · have hset : ∀ᵐ w ∂μ.prod (volume : Measure ℝ), w.1 ∈ Ioi (0 : ℝ) :=
        (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioi)).mpr
          ((ae_restrict_mem measurableSet_Ioi).mono (fun _ hx => .of_forall fun _ => hx))
      filter_upwards [hset] with w hw
      have hnG (y : ℝ) : ‖G y‖ = Real.exp (-(1 / 2 : ℝ) * (y + d) ^ 2 + (c ^ 2 + d ^ 2) / 2) := by
        dsimp [G, u]
        rw [Complex.norm_exp]
        congr 1
        rw [div_eq_mul_inv, pow_two]
        norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
        ring
      have hnE : ‖Complex.exp (-u w.2 * (w.1 : ℂ))‖ = Real.exp (-c * w.1) := by
        rw [Complex.norm_exp]
        simp [Complex.mul_re, hu]
      simp only [Function.uncurry, K, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hw,
        hnG, hnE, sub_re, one_re, le_refl]
  have hswap := integral_integral_swap hK
  have hX (x : ℝ) : ∫ y : ℝ, K x y =
      C * ((x : ℂ) ^ (s - 1) * ((Real.exp (-x ^ 2 / 2) : ℂ) * LeanLab.HelfgottArcs.e (δ * x))) := by
    rw [show (fun y => K x y) = fun y => (x : ℂ) ^ (s - 1) *
        Complex.exp (u y ^ 2 / 2 + ((d : ℂ) * I - x) * u y) by
      funext y
      simp only [K, G, mul_assoc, ← Complex.exp_add]
      congr 2
      ring, integral_const_mul]
    dsimp [u]
    rw [book_vertical_gaussian_kernel]
    unfold LeanLab.HelfgottArcs.e
    have hex : (d : ℂ) ^ 2 / 2 - (x : ℂ) ^ 2 / 2 + (d : ℂ) * x * I =
        (d : ℂ) ^ 2 / 2 + (-(x : ℂ) ^ 2 / 2 + 2 * Real.pi * δ * x * I) := by
      dsimp [d]
      push_cast
      ring
    rw [hex, Complex.exp_add, Complex.exp_add]
    simp only [C, Complex.ofReal_exp]
    push_cast
    ring_nf
  have hY (y : ℝ) : ∫ x, K x y ∂μ = (u y ^ (-s) * Complex.Gamma s) * G y := by
    rw [show (fun x => K x y) = (fun x : ℝ => ((x : ℂ) ^ (s - 1) *
        Complex.exp (-u y * x)) * G y) by rfl, integral_mul_const]
    congr 1
    exact book_complex_gamma_laplace hs (w := u y) (by rw [hu]; exact hc)
  have hm : C * gaussianMellin δ s =
      Complex.Gamma s * ∫ y : ℝ, G y * u y ^ (-s) := by
    calc
      _ = ∫ x, (∫ y : ℝ, K x y) ∂μ := by
        simp only [hX, integral_const_mul, μ, gaussianMellin, mellin, smul_eq_mul]
      _ = ∫ y : ℝ, ∫ x, K x y ∂μ := hswap
      _ = _ := by
        simp_rw [hY, ← integral_const_mul]
        congr 1 with y
        ring
  have hscale : C * (Complex.exp (-((d : ℂ) ^ 2) / 2) * Complex.Gamma s /
      (Real.sqrt (2 * Real.pi) : ℂ)) = Complex.Gamma s := by
    have he : Complex.exp (-((d : ℂ) ^ 2) / 2) = (Complex.exp ((d : ℂ) ^ 2 / 2))⁻¹ := by
      rw [← Complex.exp_neg]
      congr 1
      ring
    rw [he]
    dsimp only [C]
    field_simp [Complex.exp_ne_zero, hroot]
  apply mul_left_cancel₀ hC
  rw [hm]
  have heq : (d : ℂ) = 2 * (Real.pi : ℂ) * δ := by simp [d]
  rw [← heq]
  change Complex.Gamma s * (∫ y : ℝ, G y * u y ^ (-s)) =
    C * ((Complex.exp (-((d : ℂ) ^ 2) / 2) * Complex.Gamma s /
      (Real.sqrt (2 * Real.pi) : ℂ)) * ∫ y : ℝ, G y * u y ^ (-s))
  rw [← mul_assoc, hscale]

end

section

open Real

/-- LEAF. Class MEDIUM. Helfgott Part IV pages 400 and 401, Lemma 15.9.
Above minus twice the saddle ordinate the vertical phase has Gaussian decay around the saddle. -/
theorem book_vertical_phase_center {ℓ t x y v : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t)
    (hx : 0 < x) (hy : 0 < y) (hxy : x ^ 2 = y * (y - ℓ))
    (hxt : x * (2 * y - ℓ) = t) (hv : -2 * y ≤ v) :
    (x ^ 2 - v ^ 2) / 2 + ℓ * v + t * arctan (v / x) ≤
      (x ^ 2 - y ^ 2) / 2 + ℓ * y + t * arctan (y / x) - (v - y) ^ 2 / 2 := by
  have hyℓ : ℓ ≤ y := by
    have hprod : 0 ≤ y * (y - ℓ) := by rw [← hxy]; positivity
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod hy)
  have hxsq : x ^ 2 ≤ y ^ 2 := by nlinarith only [hxy, mul_nonneg hℓ.le hy.le]
  have hle := (sq_le_sq₀ hx.le hy.le).mp hxsq
  have ha : 1 ≤ y / x := (one_le_div hx).mpr hle
  have hv' : -2 * (y / x) ≤ v / x := by
    rw [show -2 * (y / x) = (-2 * y) / x by ring]
    exact div_le_div_of_nonneg_right hv hx.le
  have h := mul_le_mul_of_nonneg_left (book_arctan_tangent ha hv') ht.le
  have he : t * (v / x - y / x) / (1 + (y / x) ^ 2) = (y - ℓ) * (v - y) := by
    have hA : t * x = (y - ℓ) * (x ^ 2 + y ^ 2) := by
      rw [← hxt, show x ^ 2 + y ^ 2 = y * (2 * y - ℓ) by linarith only [hxy]]
      linear_combination (2 * y - ℓ) * hxy
    have hp : 0 < x ^ 2 + y ^ 2 := by positivity
    calc
      _ = (t * x) * (v - y) / (x ^ 2 + y ^ 2) := by
        field_simp [hx.ne', hp.ne']
      _ = _ := by rw [hA]; field_simp
  rw [mul_add, ← mul_div_assoc, he] at h
  nlinarith only [h]

end

section

open Real

/-- LEAF. Class EASY. Helfgott Part IV pages 407 and 408, the lower tail in Proposition 15.16.
Below minus twice the saddle ordinate, the arctangent difference is at least pi over two. -/
theorem book_vertical_phase_far {ℓ t x y v : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t)
    (hx : 0 < x) (hy : x ≤ y) (hv : v ≤ -2 * y) :
    (x ^ 2 - v ^ 2) / 2 + ℓ * v + t * arctan (v / x) ≤
      (x ^ 2 - y ^ 2) / 2 + ℓ * y + t * arctan (y / x) -
        (v ^ 2 - y ^ 2) / 2 - π * t / 2 := by
  have h1 : arctan (v / x) ≤ - (π / 4) := by
    rw [← arctan_one, ← arctan_neg]
    apply Real.arctan_mono
    rw [div_le_iff₀ hx]
    linarith only [hy, hv, hx]
  have h2 : π / 4 ≤ arctan (y / x) := by
    rw [← arctan_one]
    exact Real.arctan_mono ((one_le_div hx).mpr hy)
  have h3 := mul_le_mul_of_nonneg_left (show arctan (v / x) ≤ arctan (y / x) - π / 2 by
    linarith only [h1, h2]) ht.le
  nlinarith only [h3, mul_le_mul_of_nonneg_left (show v ≤ y by linarith) hℓ.le]

end

section

open Real MeasureTheory Set

/-- LEAF. Class EASY. Helfgott Part IV pages 402 and 409, displays 15.51 and 15.67.
At the half height cutoff, both Gaussian tails fit four over t after the saddle ratio. -/
theorem book_gaussian_half_window_tail {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : 40 ≤ t) (hyt : t / 2 ≤ y ^ 2)
    (hRatio : (4 / 3 : ℝ) ≤ x * y / √(x ^ 2 + y ^ 2))
    (hgauss : (∫ w : ℝ in Ioi (y / 2), exp (-(1 / 2) * w ^ 2)) ≤
      exp (-(1 / 2) * (y / 2) ^ 2) / (y / 2)) :
    2 * (√(x ^ 2 + y ^ 2) / x) * (∫ w : ℝ in Ioi (y / 2), exp (-(1 / 2) * w ^ 2)) ≤
      √(2 * π) * (4 / t) := by
  have hL : 0 < √(x ^ 2 + y ^ 2) := by positivity
  have hr : √(x ^ 2 + y ^ 2) / (x * y) ≤ 3 / 4 := by
    rw [le_div_iff₀ hL] at hRatio
    rw [div_le_iff₀ (mul_pos hx hy)]
    linarith only [hRatio]
  have ht0 : 0 < t := by linarith
  have h1 : t * exp (-t / 16) ≤ 40 * exp (-5 / 2) := by
    have h22 : t / 40 ≤ exp ((t - 40) / 16) := by
      have hh := Real.add_one_le_exp (t / 40 - 1)
      refine (by linarith only [hh] : t / 40 ≤ exp (t / 40 - 1)).trans ?_
      exact exp_le_exp.mpr (by linarith only [ht])
    have hA := mul_le_mul_of_nonneg_right h22 (exp_pos (-t / 16)).le
    have hB : exp ((t - 40) / 16) * exp (-t / 16) = exp (-5 / 2) := by
      rw [← exp_add]
      congr 1
      ring
    rw [hB] at hA
    linarith only [hA]
  have h2 : exp (-5 / 2) ≤ 1 / 12 := by
    rw [show -5 / (2 : ℝ) = -(5/2) by ring, exp_neg, one_div]
    apply (inv_le_inv₀ (exp_pos (5 / 2)) (by norm_num : (0 : ℝ) < 12)).2
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (x := 5 / 2) (by norm_num) 10)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h3 : (5 / 2 : ℝ) ≤ √(2 * π) := le_sqrt_of_sq_le (by linarith [pi_gt_d4])
  calc
    _ ≤ 2 * (√(x ^ 2 + y ^ 2) / x) * (exp (-(1 / 2) * (y / 2) ^ 2) / (y / 2)) :=
      mul_le_mul_of_nonneg_left hgauss (by positivity)
    _ = 4 * (√(x ^ 2 + y ^ 2) / (x * y)) * exp (-(1 / 2) * (y / 2) ^ 2) := by
      field_simp
      norm_num
    _ ≤ 3 * exp (-t / 16) := by
      have he := exp_le_exp.mpr (show -(1 / 2) * (y / 2) ^ 2 ≤ -t / 16 by linarith only [hyt])
      exact mul_le_mul (by linarith only [hr]) he (exp_pos _).le (by norm_num)
    _ ≤ √(2 * π) * (4 / t) := by
      rw [← mul_div_assoc, le_div_iff₀ ht0]
      have h4 := mul_le_mul_of_nonneg_right h2 (show (0:ℝ) ≤ 40 by norm_num)
      linarith only [h1, h4, h3]

end

section

open Real MeasureTheory Set

/-- LEAF. Class MEDIUM. Helfgott Part IV page 404, Corollary 15.13.
Integrate a paired quadratic bound on the central half window and a uniform
weight bound outside it. -/
theorem book_weighted_gaussian_integral_of_budgets {x y t σ B C K : ℝ} (hx : 0 < x)
    (hy : 0 < y) (ht : 0 < t) (htq : t ≤ x ^ 2 + y ^ 2)
    (hB : 0 ≤ B)
    (hCap : ∀ v : ℝ, (√(x ^ 2 + y ^ 2) / √(x ^ 2 + v ^ 2)) ^ σ ≤ K)
    (hPair : ∀ w : ℝ, 0 ≤ w → w ≤ y / 2 →
      (√(x ^ 2 + y ^ 2) / √(x ^ 2 + (y + w) ^ 2)) ^ σ +
        (√(x ^ 2 + y ^ 2) / √(x ^ 2 + (y - w) ^ 2)) ^ σ ≤
        2 * (1 + B * w ^ 2 / (x ^ 2 + y ^ 2)))
    (hTail : 2 * K * (∫ w : ℝ in Ioi (y / 2), exp (-(1 / 2) * w ^ 2)) ≤
      √(2 * π) * (C / t)) :
    (∫ v : ℝ, exp (-(1 / 2) * (v - y) ^ 2) / (√(x ^ 2 + v ^ 2)) ^ σ) ≤
      √(2 * π) * (1 + (B + C) / t) / (√(x ^ 2 + y ^ 2)) ^ σ := by
  let q := x ^ 2 + y ^ 2
  let L := √q
  let wgt : ℝ → ℝ := fun v => (L / √(x ^ 2 + v ^ 2)) ^ σ
  let g : ℝ → ℝ := fun w => exp (-(1 / 2) * w ^ 2)
  let F : ℝ → ℝ := fun w => g w * wgt (y + w)
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hL0 : 0 < L := sqrt_pos.mpr hq0
  have hLσ : 0 < L ^ σ := rpow_pos_of_pos hL0 _
  have hroot (v : ℝ) : x ≤ √(x ^ 2 + v ^ 2) :=
    le_sqrt_of_sq_le (by nlinarith only [sq_nonneg v])
  have hwgt (v : ℝ) : wgt v ≤ K := hCap v
  have hc : Continuous F := by
    dsimp [F, g, wgt]
    apply Continuous.mul (by fun_prop)
    refine (Continuous.div (by fun_prop) (by fun_prop) (fun v => ?_)).rpow_const ?_
    · exact (hx.trans_le (hroot _)).ne'
    · intro v
      exact Or.inl (div_pos hL0 (hx.trans_le (hroot _))).ne'
  have hg : Integrable g := integrable_exp_neg_mul_sq (by norm_num)
  have hF : Integrable F := by
    refine (hg.mul_const K).mono' hc.aestronglyMeasurable (.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (by dsimp [F, g, wgt]; positivity)]
    exact mul_le_mul_of_nonneg_left (hwgt _) (exp_pos _).le
  have hF' : Integrable (fun w => F (-w)) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hF
  have hpair : (∫ w : ℝ, F w) =
      ∫ w : ℝ in Ioi 0, g w * (wgt (y + w) + wgt (y - w)) := by
    rw [← integral_add_compl measurableSet_Ioi hF, compl_Ioi, ← neg_zero,
      ← integral_comp_neg_Ioi]
    rw [neg_zero, ← integral_add hF.integrableOn hF'.integrableOn]
    congr 1 with z
    simp only [F, g, neg_sq, sub_eq_add_neg]
    ring
  let base : ℝ → ℝ := fun z => g z * (2 * (1 + B * z ^ 2 / q))
  let tail : ℝ → ℝ := (Ioi (y / 2)).indicator (fun z => g z * (2 * K))
  have hi₂ : Integrable (fun z : ℝ => z ^ 2 * g z) μ := by
    change IntegrableOn _ (Ioi (0 : ℝ))
    simpa only [g, Real.rpow_two] using
      (integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (s := 2) (by norm_num) (by norm_num))
  have hbase : Integrable base μ := by
    have he : base = fun z => 2 * g z + (2 * B / q) * (z ^ 2 * g z) := by
      funext z
      dsimp [base]
      ring
    rw [he]
    exact (hg.integrableOn.const_mul _).add (hi₂.const_mul _)
  have htail : Integrable tail μ :=
    ((hg.integrableOn (s := Ioi (0 : ℝ))).mul_const _).indicator measurableSet_Ioi
  have hbound : (∫ w : ℝ, F w) ≤ (∫ z, base z ∂μ) + ∫ z, tail z ∂μ := by
    rw [hpair, ← integral_add hbase htail]
    refine integral_mono_of_nonneg (.of_forall fun z => by
      dsimp [g, wgt]; positivity) (hbase.add htail) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz0 : 0 < z := hz
    by_cases hzy : z ≤ y / 2
    · have hp := hPair z hz0.le hzy
      simp only [tail, indicator_of_notMem (show z ∉ Ioi (y / 2) from not_lt.mpr hzy), add_zero]
      exact mul_le_mul_of_nonneg_left hp (exp_pos _).le
    · have hh := add_le_add (hwgt (y + z)) (hwgt (y - z))
      have hg0 : 0 ≤ g z := (exp_pos _).le
      have hbase0 : 0 ≤ base z := by dsimp [base]; positivity
      simp only [tail, indicator_of_mem (show z ∈ Ioi (y / 2) from lt_of_not_ge hzy)]
      have hsum : wgt (y + z) + wgt (y - z) ≤ 2 * K := by linarith only [hh]
      exact (mul_le_mul_of_nonneg_left hsum hg0).trans
        (le_add_of_nonneg_left hbase0)
  have hbv : (∫ z, base z ∂μ) = √(2 * π) * (1 + B / q) := by
    have he : base = fun z => 2 * g z + (2 * B / q) * (z ^ 2 * g z) := by
      funext z
      dsimp [base]
      ring
    rw [he, integral_add (hg.integrableOn.const_mul _) (hi₂.const_mul _)]
    simp only [integral_const_mul, g, book_gaussian_second_moment]
    rw [integral_gaussian_Ioi, show π / (1 / 2) = 2 * π by ring]
    ring
  have htv : (∫ z, tail z ∂μ) = 2 * K * ∫ z in Ioi (y / 2), g z := by
    dsimp only [tail]
    rw [integral_indicator measurableSet_Ioi]
    have hs : Ioi (y / 2) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (by positivity)
    dsimp only [μ]
    rw [Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr hs, integral_mul_const]
    ring
  rw [hbv, htv] at hbound
  have h1 : B / q ≤ B / t :=
    div_le_div_of_nonneg_left hB ht htq
  have hsum : (∫ w : ℝ, F w) ≤ √(2 * π) * (1 + (B + C) / t) := by
    have h2 := mul_le_mul_of_nonneg_left (add_le_add_left h1 1) (sqrt_nonneg (2 * π))
    linarith only [hbound, hTail, h2,
      show √(2 * π) * (C / t) + √(2 * π) * (1 + B / t) =
        √(2 * π) * (1 + (B + C) / t) by ring]
  change _ ≤ _ / L ^ σ
  apply (le_div_iff₀ hLσ).mpr
  rw [← integral_mul_const]
  have hm : (fun v : ℝ => exp (-(1 / 2) * (v - y) ^ 2) / (√(x ^ 2 + v ^ 2)) ^ σ * L ^ σ) =
      fun v => F (v - y) := by
    funext v
    simp only [F, wgt, g]
    rw [show y + (v - y) = v by ring, Real.div_rpow hL0.le (sqrt_nonneg _)]
    ring
  rw [hm, integral_sub_right_eq_self]
  exact hsum

/-- LEAF. Class MEDIUM. Helfgott Part IV pages 404 and 407, the weighted Gaussian estimate
in Corollary 15.13 and display 15.61. Use the paired quadratic bound on the central half
window and the reciprocal radius bound on its two tails. -/
theorem book_weighted_gaussian_integral {x y t σ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : 40 ≤ t) (hyt : t / 2 ≤ y ^ 2) (htq : t ≤ x ^ 2 + y ^ 2)
    (hRatio : (4 / 3 : ℝ) ≤ x * y / √(x ^ 2 + y ^ 2)) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hgauss : (∫ w : ℝ in Ioi (y / 2), exp (-(1 / 2) * w ^ 2)) ≤
      exp (-(1 / 2) * (y / 2) ^ 2) / (y / 2)) :
    (∫ v : ℝ, exp (-(1 / 2) * (v - y) ^ 2) / (√(x ^ 2 + v ^ 2)) ^ σ) ≤
      √(2 * π) * (1 + (16 / 3) / t) / (√(x ^ 2 + y ^ 2)) ^ σ := by
  let L := √(x ^ 2 + y ^ 2)
  have hL : 0 < L := by dsimp [L]; positivity
  have hroot (v : ℝ) : x ≤ √(x ^ 2 + v ^ 2) :=
    le_sqrt_of_sq_le (by nlinarith only [sq_nonneg v])
  have hCap (v : ℝ) : (L / √(x ^ 2 + v ^ 2)) ^ σ ≤ L / x := by
    apply le_trans (Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left hL.le hx (hroot v)) hσ0)
    exact rpow_le_self_of_one_le ((one_le_div hx).mpr (hroot y)) hσ1
  convert book_weighted_gaussian_integral_of_budgets
    (B := 4 / 3) (C := 4) hx hy (by linarith) htq
    (by norm_num) hCap (fun _ hw hwy => book_gaussian_center_pair hx hy hw hwy hσ0 hσ1)
    (book_gaussian_half_window_tail hx hy ht hyt hRatio hgauss) using 1 <;> try with_reducible_and_instances rfl
  norm_num

end

section

open Real MeasureTheory Set

/-- LEAF. Class EASY. Helfgott Part IV pages 407 and 408.
At height at least forty, the far vertical contour fits the stated remainder 0.00104
after the common saddle exponential has been factored out. -/
theorem book_far_gaussian_tail {t y : ℝ} (ht : 40 ≤ t) (hy : 0 < y)
    (hyt : t / 2 ≤ y ^ 2)
    (hgauss : (∫ v : ℝ in Ioi (2 * y), exp (-(1 / 2) * v ^ 2)) ≤
      exp (-(1 / 2) * (2 * y) ^ 2) / (2 * y)) :
    exp (y ^ 2 / 2 - π * t / 2) * (∫ v : ℝ in Iic (-2 * y), exp (-(1 / 2) * v ^ 2)) ≤
      √(2 * π) * (0.00104 / t ^ 2) := by
  have ht0 : 0 < t := by linarith
  have hyy : 1 ≤ 2 * y := by
    by_contra! h
    nlinarith only [ht, hyt, mul_nonneg hy.le (show 0 ≤ 1 / 2 - y by linarith)]
  have hX : exp (-t) ≤ 0.001 / t ^ 2 := by
    have hexp : t ^ 6 / (720 : ℝ) ≤ exp t := by
      have h := Real.sum_le_exp_of_nonneg ht0.le 7
      refine le_trans ?_ h
      have hterm := Finset.single_le_sum (f := fun n : ℕ => t ^ n / n.factorial)
        (fun n _ => by positivity) (Finset.mem_range.mpr (show 6 < 7 by decide))
      norm_num [Nat.factorial] at hterm
      exact hterm
    rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by positivity)]
    have hb : t ^ 2 ≤ 0.001 * (t ^ 6 / 720) := by
      have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 40) ht 4
      have hh := mul_le_mul_of_nonneg_left hpow (sq_nonneg t)
      nlinarith only [hh]
    simpa only [one_mul] using hb.trans (mul_le_mul_of_nonneg_left hexp (by norm_num))
  have hA : (∫ v : ℝ in Iic (-2 * y), exp (-(1 / 2) * v ^ 2)) =
      ∫ v : ℝ in Ioi (2 * y), exp (-(1 / 2) * v ^ 2) := by
    rw [← show -(2 * y) = -2 * y by ring, ← integral_comp_neg_Ioi]
    simp only [neg_sq]
  rw [hA]
  calc
    _ ≤ exp (y ^ 2 / 2 - π * t / 2) * (exp (-(1 / 2) * (2 * y) ^ 2) / (2 * y)) :=
      mul_le_mul_of_nonneg_left hgauss (exp_pos _).le
    _ = exp (-(3 / 2) * y ^ 2 - π * t / 2) / (2 * y) := by
      rw [← mul_div_assoc, ← exp_add]
      congr 2
      ring
    _ ≤ exp (-t) := by
      have he : exp (-(3 / 2) * y ^ 2 - π * t / 2) ≤ exp (-t) := by
        apply exp_le_exp.mpr
        have hp := mul_le_mul_of_nonneg_right Real.pi_gt_three.le ht0.le
        linarith only [hyt, hp, ht0]
      exact (div_le_self (exp_pos _).le hyy).trans he
    _ ≤ 0.001 / t ^ 2 := hX
    _ ≤ √(2 * π) * (0.00104 / t ^ 2) := by
      have h1 : (1 : ℝ) ≤ √(2 * π) := le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
      calc
        _ ≤ 0.00104 / t ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
        _ ≤ _ := le_mul_of_one_le_left (by positivity) h1

end

section

open Real MeasureTheory Set

/-- LEAF. Class EASY. Helfgott Part IV pages 394 and 407, displays 15.24 and 15.43.
The absolute vertical integrand is the real phase exponential divided by the radius power. -/
theorem book_vertical_integrand_norm (s : ℂ) {x : ℝ} (hx : 0 < x) (ℓ v : ℝ) :
    ‖Complex.exp (((x : ℂ) + (v : ℂ) * Complex.I) ^ 2 / 2 -
      (ℓ : ℂ) * Complex.I * ((x : ℂ) + (v : ℂ) * Complex.I)) *
      ((x : ℂ) + (v : ℂ) * Complex.I) ^ (-s)‖ =
        exp ((x ^ 2 - v ^ 2) / 2 + ℓ * v + s.im * arctan (v / x)) /
          (√(x ^ 2 + v ^ 2)) ^ s.re := by
  let z : ℂ := (x : ℂ) + (v : ℂ) * Complex.I
  have hzre : z.re = x := by simp [z, Complex.mul_re]
  have hzim : z.im = v := by simp [z, Complex.mul_im]
  have hz : z ≠ 0 := by
    intro hh
    have he := congrArg Complex.re hh
    simp [hzre, hx.ne'] at he
  change ‖Complex.exp (z ^ 2 / 2 - (ℓ : ℂ) * Complex.I * z) * z ^ (-s)‖ = _
  have hphase : (z ^ 2 / 2 - (ℓ : ℂ) * Complex.I * z).re = (x ^ 2 - v ^ 2) / 2 + ℓ * v := by
    rw [pow_two]
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hzre, hzim,
      mul_zero, zero_mul, sub_zero, mul_one, add_zero, zero_sub]
    ring
  rw [norm_mul, Complex.norm_exp, hphase, Complex.norm_cpow_of_ne_zero hz,
    Complex.neg_re, Complex.neg_im, book_arg_vertical hx v, Real.rpow_neg (norm_nonneg _),
    show arctan (v / x) * -s.im = -(s.im * arctan (v / x)) by ring, Real.exp_neg,
    Complex.norm_eq_sqrt_sq_add_sq, hzre, hzim, div_inv_eq_mul,
    show exp ((x ^ 2 - v ^ 2) / 2 + ℓ * v + s.im * arctan (v / x)) =
      exp ((x ^ 2 - v ^ 2) / 2 + ℓ * v) * exp (s.im * arctan (v / x)) by rw [exp_add]]
  ring

end

section

open Real MeasureTheory Set

/-- LEAF. Class MEDIUM. Helfgott Part IV pages 406 to 408, Proposition 15.16.
Add the upper Gaussian and lower contour allowances with explicit coefficients. -/
theorem book_vertical_contour_from_gaussian_budget (s : ℂ) {ℓ x y A B : ℝ} (hℓ : 0 < ℓ)
    (hx : 0 < x) (hy : 0 < y) (ht : 40 ≤ s.im) (hσ : 0 ≤ s.re)
    (hxy : x ^ 2 = y * (y - ℓ)) (hxt : x * (2 * y - ℓ) = s.im)
    (hW : (∫ v : ℝ, exp (-(1 / 2) * (v - y) ^ 2) / (√(x ^ 2 + v ^ 2)) ^ s.re) ≤
      √(2 * π) * (1 + A / s.im) / (√(x ^ 2 + y ^ 2)) ^ s.re)
    (hFar : exp (y ^ 2 / 2 - π * s.im / 2) *
      (∫ v : ℝ in Iic (-2 * y), exp (-(1 / 2) * v ^ 2)) ≤
      √(2 * π) * (0.00104 / s.im ^ 2))
    (hcoef : A / s.im + 0.00104 / s.im ^ 2 ≤ B / s.im) :
    ‖∫ v : ℝ, Complex.exp (((x : ℂ) + (v : ℂ) * Complex.I) ^ 2 / 2 -
        (ℓ : ℂ) * Complex.I * ((x : ℂ) + (v : ℂ) * Complex.I)) *
        ((x : ℂ) + (v : ℂ) * Complex.I) ^ (-s)‖ ≤
      exp ((x ^ 2 - y ^ 2) / 2 + ℓ * y + s.im * arctan (y / x)) *
        (√(2 * π) * (1 + B / s.im) / (√(x ^ 2 + y ^ 2)) ^ s.re) := by
  let S : ℝ := (x ^ 2 - y ^ 2) / 2 + ℓ * y + s.im * arctan (y / x)
  let R : ℝ → ℝ := fun v => √(x ^ 2 + v ^ 2)
  let L := (R y) ^ s.re
  let c : ℝ := y ^ 2 / 2 - π * s.im / 2
  let N : ℝ → ℝ := fun v => exp (-(1 / 2) * (v - y) ^ 2) / (R v) ^ s.re
  let M : ℝ → ℝ := (Iic (-2 * y)).indicator (fun v => exp (-(1 / 2) * v ^ 2))
  have ht0 : 0 < s.im := by linarith
  have hroot (v : ℝ) : x ≤ R v := le_sqrt_of_sq_le (by nlinarith only [sq_nonneg v])
  have hR (v : ℝ) : 0 < R v := hx.trans_le (hroot v)
  have hL : 0 < L := rpow_pos_of_pos (hR y) _
  have hyx : x ≤ y := (sq_le_sq₀ hx.le hy.le).mp (by
    nlinarith only [hxy, mul_nonneg hy.le hℓ.le])
  have hG : Integrable (fun v : ℝ => exp (-(1 / 2) * (v - y) ^ 2)) := by
    apply Integrable.of_integral_ne_zero
    rw [integral_sub_right_eq_self (fun v : ℝ => exp (-(1 / 2) * v ^ 2)),
      integral_gaussian]
    positivity
  have hN : Integrable N := by
    have hcont : Continuous N := by
      dsimp [N]
      refine Continuous.div (by fun_prop) ?_ (fun v => (rpow_pos_of_pos (hR v) _).ne')
      refine Continuous.rpow_const (by dsimp [R]; fun_prop) ?_
      exact fun v => Or.inl (hR v).ne'
    refine (hG.div_const (x ^ s.re)).mono' hcont.aestronglyMeasurable (.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (by dsimp [N]; positivity)]
    exact div_le_div_of_nonneg_left (exp_pos _).le (rpow_pos_of_pos hx _)
      (rpow_le_rpow hx.le (hroot v) hσ)
  have hM : Integrable M :=
    (integrable_exp_neg_mul_sq (by norm_num : 0 < (1 / 2 : ℝ))).indicator measurableSet_Iic
  have hmain : ‖∫ v : ℝ, Complex.exp (((x : ℂ) + (v : ℂ) * Complex.I) ^ 2 / 2 -
        (ℓ : ℂ) * Complex.I * ((x : ℂ) + (v : ℂ) * Complex.I)) *
        ((x : ℂ) + (v : ℂ) * Complex.I) ^ (-s)‖ ≤
      exp S * ((∫ v : ℝ, N v) + exp c / L * ∫ v : ℝ, M v) := by
    rw [← integral_const_mul, ← integral_add hN (hM.const_mul _), ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hN.add (hM.const_mul _)).const_mul _)
      (.of_forall fun v => ?_)
    rw [book_vertical_integrand_norm s hx ℓ v]
    rcases le_or_gt v (-2 * y) with hv | hv
    · have hr : R y ≤ R v := Real.sqrt_le_sqrt (by
        have hh := pow_le_pow_left₀ hy.le (show y ≤ -v by linarith) 2
        simpa only [neg_sq, add_comm] using add_le_add_left hh (x ^ 2))
      have hp := exp_le_exp.mpr (book_vertical_phase_far hℓ ht0 hx hyx hv)
      have hh : exp (S - (v ^ 2 - y ^ 2) / 2 - π * s.im / 2) / L =
          exp S * (exp c / L * M v) := by
        dsimp only [M, c]
        rw [indicator_of_mem (show v ∈ Iic (-2 * y) from hv), show
          S - (v ^ 2 - y ^ 2) / 2 - π * s.im / 2 =
            S + (y ^ 2 / 2 - π * s.im / 2) + -(1 / 2) * v ^ 2 by ring,
          exp_add, exp_add]
        ring
      exact ((div_le_div₀ (exp_pos _).le hp hL (rpow_le_rpow (sqrt_nonneg _) hr hσ)).trans_eq
          hh).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by dsimp [N]; positivity)) (exp_pos _).le)
    · have hp := exp_le_exp.mpr (book_vertical_phase_center hℓ ht0 hx hy hxy hxt hv.le)
      have hh : exp (S - (v - y) ^ 2 / 2) / (R v) ^ s.re = exp S * N v := by
        dsimp only [N]
        rw [show S - (v - y) ^ 2 / 2 = S + -(1 / 2) * (v - y) ^ 2 by ring, exp_add]
        ring
      have hzero : M v = 0 := indicator_of_notMem (show v ∉ Iic (-2 * y) from not_le.mpr hv) _
      rw [hzero, mul_zero, add_zero]
      exact (div_le_div_of_nonneg_right hp (rpow_nonneg (sqrt_nonneg _) _)).trans_eq hh
  change _ ≤ exp S * (√(2 * π) * (1 + B / s.im) / L)
  refine hmain.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  rw [show (∫ v : ℝ, M v) = ∫ v : ℝ in Iic (-2 * y), exp (-(1 / 2) * v ^ 2) by
    exact integral_indicator measurableSet_Iic]
  have hFar' := div_le_div_of_nonneg_right hFar hL.le
  have hcoef' := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_left hcoef 1) (sqrt_nonneg (2 * π))) hL.le
  change (∫ v : ℝ, N v) ≤ √(2 * π) * (1 + A / s.im) / L at hW
  calc
    _ ≤ (√(2 * π) * (1 + A / s.im) / L) + (√(2 * π) * (0.00104 / s.im ^ 2) / L) := by
      rw [div_mul_eq_mul_div]
      exact add_le_add hW hFar'
    _ = √(2 * π) * (1 + (A / s.im + 0.00104 / s.im ^ 2)) / L := by ring
    _ ≤ _ := by simpa only [add_comm] using hcoef'

/-- LEAF. Class MEDIUM. Helfgott Part IV pages 406 to 408, Proposition 15.16.
Combine the central Gaussian integral with the lower contour tail. -/
theorem book_vertical_contour_from_gaussian (s : ℂ) {ℓ x y : ℝ} (hℓ : 0 < ℓ)
    (hx : 0 < x) (hy : 0 < y) (ht : 40 ≤ s.im) (hσ : 0 ≤ s.re)
    (hxy : x ^ 2 = y * (y - ℓ)) (hxt : x * (2 * y - ℓ) = s.im)
    (hW : (∫ v : ℝ, exp (-(1 / 2) * (v - y) ^ 2) / (√(x ^ 2 + v ^ 2)) ^ s.re) ≤
      √(2 * π) * (1 + (16 / 3) / s.im) / (√(x ^ 2 + y ^ 2)) ^ s.re)
    (hFar : exp (y ^ 2 / 2 - π * s.im / 2) *
      (∫ v : ℝ in Iic (-2 * y), exp (-(1 / 2) * v ^ 2)) ≤
      √(2 * π) * (0.00104 / s.im ^ 2)) :
    ‖∫ v : ℝ, Complex.exp (((x : ℂ) + (v : ℂ) * Complex.I) ^ 2 / 2 -
        (ℓ : ℂ) * Complex.I * ((x : ℂ) + (v : ℂ) * Complex.I)) *
        ((x : ℂ) + (v : ℂ) * Complex.I) ^ (-s)‖ ≤
      exp ((x ^ 2 - y ^ 2) / 2 + ℓ * y + s.im * arctan (y / x)) *
        (√(2 * π) * (1 + 5.34309 / s.im) / (√(x ^ 2 + y ^ 2)) ^ s.re) := by
  have ht0 : 0 < s.im := by linarith
  refine book_vertical_contour_from_gaussian_budget s hℓ hx hy ht hσ hxy hxt hW hFar ?_
  apply (mul_le_mul_iff_of_pos_right ht0).mp
  field_simp
  linarith only [ht]

end

section

open Real MeasureTheory Set

/-- LEAF. Class MEDIUM. Helfgott Part I pages 64 to 66, Lemma 3.9 and Corollary 3.10.
At real part at least one the Binet integral used to control the Gamma remainder
is bounded by one over nine times the ordinate. -/
theorem book_binet_integral_vertical_le {z : ℂ} (hz : 1 ≤ z.re) (ht : 0 < z.im) :
    ‖∫ v : ℝ in Ioi 0, (v : ℂ) /
      (((v : ℂ) ^ 2 + z ^ 2) * ((Real.exp (2 * π * v) : ℂ) - 1))‖ ≤
      1 / (9 * z.im) := by
  have hπ := pi_pos
  have hπ3 := Real.pi_gt_three
  let g : ℝ → ℝ := fun v => exp (-π * v) / (π * z.im)
  have hg : IntegrableOn g (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (by linarith : -π < 0) 0).div_const _
  have hgintegral : (∫ v in Ioi 0, g v) = 1 / (π ^ 2 * z.im) := by
    dsimp [g]
    rw [integral_div, integral_exp_mul_Ioi (by linarith : -π < 0) 0]
    simp only [mul_zero, exp_zero, div_neg, neg_div, neg_neg]
    field_simp
  refine le_trans (norm_integral_le_of_norm_le hg ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : 0 < v := hv
    have hplus : z.im ≤ ‖z + (v : ℂ) * Complex.I‖ := by
      have him : (z + (v : ℂ) * Complex.I).im = z.im + v := by simp [Complex.mul_im]
      have hh := (le_abs_self _).trans (Complex.abs_im_le_norm (z + (v : ℂ) * Complex.I))
      rw [him] at hh
      linarith
    have hminus : (1 : ℝ) ≤ ‖z - (v : ℂ) * Complex.I‖ := by
      have hre : (z - (v : ℂ) * Complex.I).re = z.re := by simp [Complex.mul_re]
      have hh := (le_abs_self _).trans (Complex.abs_re_le_norm (z - (v : ℂ) * Complex.I))
      exact hz.trans (hre ▸ hh)
    have hnorm : z.im ≤ ‖(v : ℂ) ^ 2 + z ^ 2‖ := by
      have hh := mul_le_mul hplus hminus (by norm_num) (norm_nonneg _)
      rw [← norm_mul] at hh
      have he : (z + (v : ℂ) * Complex.I) * (z - (v : ℂ) * Complex.I) =
          (v : ℂ) ^ 2 + z ^ 2 := by
        linear_combination -((v : ℂ) ^ 2) * Complex.I_sq
      simpa only [mul_one, he] using hh
    have hE : π * v * exp (π * v) ≤ exp (2 * π * v) - 1 := by
      have hsmall := Real.add_one_le_exp (π * v)
      have hge : 1 ≤ exp (π * v) := Real.one_le_exp_iff.mpr (by positivity)
      rw [show 2 * π * v = π * v + π * v by ring, Real.exp_add]
      have hh := mul_le_mul_of_nonneg_left hsmall (exp_pos (π * v)).le
      linarith only [hh, hge]
    have hEpos : 0 < exp (2 * π * v) - 1 := (mul_pos (by positivity) (exp_pos _)).trans_le hE
    rw [norm_div, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hv0, abs_of_pos hEpos]
    calc
      _ ≤ v / (z.im * (π * v * exp (π * v))) := by
        exact div_le_div_of_nonneg_left hv0.le (by positivity)
          (mul_le_mul hnorm hE (by positivity) (norm_nonneg _))
      _ = g v := by
        dsimp [g]
        rw [show -π * v = -(π * v) by ring, Real.exp_neg]
        field_simp [hπ.ne', ht.ne', hv0.ne', (Real.exp_pos _).ne']
  · rw [hgintegral]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (π - 3), hπ3]) ht.le)

end

section

open Real MeasureTheory Set

/-- LEAF. Class EASY. Helfgott Part I page 66, the logarithm term of the proof of Corollary 3.10.
On a vertical line, the real part of the logarithm is within half the square of the
ratio of real part to ordinate from the logarithm of the ordinate. -/
theorem book_vertical_log_re {z : ℂ} (ht : 0 < z.im) :
    0 ≤ (Complex.log z).re - log z.im ∧
      (Complex.log z).re - log z.im ≤ z.re ^ 2 / (2 * z.im ^ 2) := by
  let r := z.re ^ 2 / z.im ^ 2
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have he : (Complex.log z).re - log z.im = log (1 + r) / 2 := by
    rw [Complex.log_re, Complex.norm_eq_sqrt_sq_add_sq, Real.log_sqrt (by positivity)]
    rw [show z.re ^ 2 + z.im ^ 2 = z.im ^ 2 * (1 + r) by
      dsimp [r]
      field_simp
      ring]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    ring
  rw [he]
  refine ⟨div_nonneg (Real.log_nonneg (by linarith)) (by norm_num), ?_⟩
  have hh := Real.log_le_sub_one_of_pos (show 0 < 1 + r by linarith)
  change log (1 + r) / 2 ≤ z.re ^ 2 / (2 * z.im ^ 2)
  rw [show z.re ^ 2 / (2 * z.im ^ 2) = r / 2 by dsimp [r]; ring]
  linarith only [hh]

end

section

open Real MeasureTheory Set

/-- LEAF. Class MEDIUM. Helfgott Part I pages 65 and 66, Corollary 3.10.
In the critical strip the real digamma remainder is controlled by shifting one
unit to the right and applying the Binet formula there. -/
theorem book_real_digamma_vertical_le {s : ℂ} (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1)
    (ht : 0 < s.im)
    (hB : Complex.digamma (s + 1) = Complex.log (s + 1) - 1 / (2 * (s + 1)) -
      2 * ∫ v : ℝ in Ioi 0, (v : ℂ) /
        (((v : ℂ) ^ 2 + (s + 1) ^ 2) * ((Real.exp (2 * π * v) : ℂ) - 1))) :
    |(Complex.digamma s).re - log s.im| ≤ 2 / (9 * s.im) + 4 / s.im ^ 2 := by
  let w := s + 1
  have hwi : w.im = s.im := by simp [w]
  have hwr : w.re = s.re + 1 := by simp [w]
  have hwp : 1 ≤ w.re := by rw [hwr]; linarith
  have hw2 : w.re ≤ 2 := by rw [hwr]; linarith
  have hpole (n : ℕ) : s ≠ -(n : ℂ) := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hrec := Complex.digamma_apply_add_one s hpole
  have hD := book_binet_integral_vertical_le hwp (hwi ▸ ht)
  rw [hwi] at hD
  generalize (∫ v : ℝ in Ioi 0, (v : ℂ) /
      (((v : ℂ) ^ 2 + w ^ 2) * ((Real.exp (2 * π * v) : ℂ) - 1))) = B at hD hB
  have hBre : |B.re| ≤ 1 / (9 * s.im) := (Complex.abs_re_le_norm _).trans hD
  have hLog := book_vertical_log_re (hwi ▸ ht : 0 < w.im)
  rw [hwi] at hLog
  have hlogU : (Complex.log w).re - log s.im ≤ 2 / s.im ^ 2 := by
    refine hLog.2.trans ?_
    have hh := pow_le_pow_left₀ (by linarith : 0 ≤ w.re) hw2 2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg s.im)]
  have hInv {z : ℂ} (hz : 0 ≤ z.re) (hi : z.im = s.im) :
      0 ≤ (1 / z).re ∧ (1 / z).re ≤ z.re / s.im ^ 2 := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply, hi]
    exact ⟨by positivity, div_le_div_of_nonneg_left hz (by positivity) (by nlinarith [sq_nonneg z.re])⟩
  obtain ⟨hsinv0, hsinv⟩ := hInv h0 rfl
  obtain ⟨hwinv0, hwinv⟩ := hInv (show 0 ≤ w.re by linarith) hwi
  have hsInv : (1 / s).re ≤ 1 / s.im ^ 2 :=
    hsinv.trans (div_le_div_of_nonneg_right h1 (sq_nonneg _))
  have hwInv : (1 / w).re ≤ 2 / s.im ^ 2 :=
    hwinv.trans (div_le_div_of_nonneg_right hw2 (sq_nonneg _))
  have hB' : Complex.digamma w = Complex.log w - (1 / w) / 2 - 2 * B := by
    change Complex.digamma w = Complex.log w - 1 / (2 * w) - 2 * B at hB
    rw [hB, div_div, mul_comm w]
  have hR := congrArg Complex.re (hrec.symm.trans hB')
  norm_num [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.div_ofNat_re, one_div] at hR
  simp only [one_div] at hsinv0 hwinv0 hwInv hsInv
  simp only [Complex.inv_re] at hsinv0 hwinv0 hwInv hsInv
  simp only [div_eq_mul_inv] at hsinv0 hwinv0 hsInv hwInv hR hBre hlogU ⊢
  rw [abs_le] at hBre ⊢
  constructor <;> linarith only [hR, hBre.1, hBre.2, hLog.1, hlogU, hwinv0, hsinv0,
    hwInv, hsInv, show 0 ≤ (s.im ^ 2)⁻¹ by positivity]

end

section

open Real MeasureTheory Set
open scoped RealInnerProductSpace

/-- LEAF. Class MEDIUM. Helfgott Part I pages 65 and 66, Corollary 3.10.
The horizontal derivative of the logarithm of the Gamma modulus is the real part of digamma. -/
theorem book_log_gamma_horizontal_deriv (a t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => log ‖Complex.Gamma ((x : ℂ) + (t : ℂ) * Complex.I)‖)
      (Complex.digamma ((a : ℂ) + (t : ℂ) * Complex.I)).re a := by
  let s : ℂ := (a : ℂ) + (t : ℂ) * Complex.I
  let g : ℝ → ℂ := fun x => Complex.Gamma ((x : ℂ) + (t : ℂ) * Complex.I)
  have hnp (n : ℕ) : s ≠ -(n : ℂ) := by
    intro h
    have hi := congrArg Complex.im h
    simp [s, Complex.mul_im] at hi
    linarith
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hnp
  have hd : HasDerivAt g (deriv Complex.Gamma s) a := by
    have hcomp := (Complex.differentiableAt_Gamma s hnp).hasDerivAt.comp (a : ℂ)
      ((hasDerivAt_id (a : ℂ)).add_const ((t : ℂ) * Complex.I))
    simpa only [Function.comp_apply, id_eq, mul_one] using hcomp.comp_ofReal
  have hlog : (fun x : ℝ => log ‖g x‖) = fun x => log (‖g x‖ ^ 2) / 2 := by
    funext x
    rw [Real.log_pow]
    ring
  change HasDerivAt (fun x => log ‖g x‖) (Complex.digamma s).re a
  rw [hlog]
  have hh := (hd.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hΓ))).div_const 2
  convert hh using 1 <;> try with_reducible_and_instances rfl
  change (logDeriv Complex.Gamma s).re =
    2 * ⟪g a, deriv Complex.Gamma s⟫ / ‖g a‖ ^ 2 / 2
  rw [logDeriv, Pi.div_apply, Complex.div_re, ← Complex.normSq_eq_norm_sq]
  simp only [g, s, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

end

section

open Real MeasureTheory Set

/-- LEAF. Class MEDIUM. Helfgott Part I pages 65 and 66, Corollary 3.10.
The explicit upper half plane Gamma estimate, restricted to real parts from zero to one.
The proof uses horizontal integration from the critical line. -/
theorem book_gamma_strip_upper_from_digamma (s : ℂ) (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1)
    (ht : 40 ≤ s.im)
    (hHalf : ‖Complex.Gamma ((1 / 2 : ℂ) + (s.im : ℂ) * Complex.I)‖ *
       exp (π * s.im / 2) ≤ √(2 * π))
    (hD : ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      |(Complex.digamma ((a : ℂ) + (s.im : ℂ) * Complex.I)).re - log s.im| ≤
        2 / (9 * s.im) + 4 / s.im ^ 2) :
    ‖Complex.Gamma s‖ * exp (π * s.im / 2) ≤
      (1 + 2 / (9 * s.im)) * (√(2 * π) * s.im ^ (s.re - 1 / 2)) := by
  let t := s.im
  let a := s.re
  let w : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  let f : ℝ → ℝ := fun x => log ‖Complex.Gamma ((x : ℂ) + (t : ℂ) * Complex.I)‖ - x * log t
  have ht' : 40 ≤ t := ht
  have ht0 : 0 < t := by linarith
  have hs : (a : ℂ) + (t : ℂ) * Complex.I = s := by
    exact Complex.re_add_im s
  have hderiv (x : ℝ) : HasDerivAt f
      ((Complex.digamma ((x : ℂ) + (t : ℂ) * Complex.I)).re - log t) x := by
    convert (book_log_gamma_horizontal_deriv x t ht0).sub ((hasDerivAt_id x).mul_const (log t))
      using 1 <;> try with_reducible_and_instances rfl
    · rfl
    · rw [one_mul]
  have hdist : |a - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]
    change 0 ≤ a at h0
    change a ≤ 1 at h1
    exact ⟨by linarith, by linarith⟩
  have hL := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (fun x _ => (hderiv x).hasDerivWithinAt)
    (fun x hx => by simpa only [Real.norm_eq_abs] using hD x hx.1 hx.2)
    (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num) (show a ∈ Icc 0 1 from ⟨h0, h1⟩)
  simp only [Real.norm_eq_abs] at hL
  have hF : f a - f (1 / 2) ≤ 1 / (6 * t) := by
    have hA := (le_abs_self _).trans hL
    have hB := mul_le_mul_of_nonneg_left hdist
      (show 0 ≤ 2 / (9 * t) + 4 / t ^ 2 by positivity)
    have hC : 2 / t ^ 2 ≤ 1 / (20 * t) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right ht' ht0.le]
    have hsum : (2 / (9 * t) + 4 / t ^ 2) * (1 / 2) ≤ 1 / (6 * t) := by
      have hd : (1 : ℝ) / (9 * t) + 1 / (20 * t) ≤ 1 / (6 * t) := by
        field_simp
        linarith
      calc
        _ = (1 : ℝ) / (9 * t) + 2 / t ^ 2 := by ring
        _ ≤ _ := by linarith only [hC, hd]
    exact hA.trans (hB.trans hsum)
  have hnLog : log ‖Complex.Gamma s‖ ≤ log ‖Complex.Gamma w‖ + (a - 1 / 2) * log t +
      1 / (6 * t) := by
    dsimp only [f] at hF
    rw [hs] at hF
    have hhalf : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; rfl
    rw [hhalf] at hF
    change log ‖Complex.Gamma s‖ - a * log t -
      (log ‖Complex.Gamma w‖ - 1 / 2 * log t) ≤ 1 / (6 * t) at hF
    linarith only [hF]
  have hGammaPos (z : ℂ) (hz : 0 < z.im) : 0 < ‖Complex.Gamma z‖ := by
    apply norm_pos_iff.mpr (Complex.Gamma_ne_zero _)
    intro n hn
    have := congrArg Complex.im hn
    simp at this
    linarith
  have hm : ‖Complex.Gamma s‖ ≤ ‖Complex.Gamma w‖ * t ^ (a - 1 / 2) *
      exp (1 / (6 * t)) := by
    have hh := exp_le_exp.mpr hnLog
    rw [exp_log (hGammaPos s ht0), exp_add, exp_add,
      exp_log (hGammaPos w (by simpa [w, Complex.mul_im] using ht0)),
      ] at hh
    rw [Real.rpow_def_of_pos ht0, mul_comm (log t) (a - 1 / 2)]
    exact hh
  have he : exp (1 / (6 * t)) ≤ 1 + 2 / (9 * t) := by
    have h0' : (0 : ℝ) ≤ 1 / (6 * t) := by positivity
    have hlt : (1 : ℝ) / (6 * t) < 1 := by rw [div_lt_iff₀ (by positivity)]; linarith
    refine (Real.exp_bound_div_one_sub_of_interval h0' hlt).trans ?_
    rw [div_le_iff₀ (sub_pos.mpr hlt)]
    field_simp
    nlinarith only [ht']
  calc
    _ ≤ (‖Complex.Gamma w‖ * t ^ (a - 1 / 2) * exp (1 / (6 * t))) * exp (π * t / 2) :=
      mul_le_mul_of_nonneg_right hm (exp_pos _).le
    _ = exp (1 / (6 * t)) * ((‖Complex.Gamma w‖ * exp (π * t / 2)) * t ^ (a - 1 / 2)) := by ring
    _ ≤ _ := mul_le_mul he (mul_le_mul_of_nonneg_right hHalf (by positivity)) (by positivity)
      (by positivity)

end

section

open Real MeasureTheory Set

/-- LEAF. Class EASY. Helfgott Part I pages 65 and 66, display 3.44.
The Gamma factor at positive ordinates in the critical strip. -/
theorem book_gamma_strip_upper (s : ℂ) (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1) (ht : 40 ≤ s.im) :
    ‖Complex.Gamma s‖ * exp (π * s.im / 2) ≤
      (1 + 2 / (9 * s.im)) * (√(2 * π) * s.im ^ (s.re - 1 / 2)) := by
  apply book_gamma_strip_upper_from_digamma s hσ0 hσ1 ht
    (LeanLab.PNTPort.ZetaZeros.norm_Gamma_half_mul_exp_le s.im)
  intro a ha0 ha1
  let z : ℂ := (a : ℂ) + (s.im : ℂ) * Complex.I
  have hr : z.re = a := by simp [z, Complex.mul_re]
  have hi : z.im = s.im := by simp [z, Complex.mul_im]
  have hp : 0 < (z + 1).re := by simp [hr]; linarith
  have hD := book_real_digamma_vertical_le (s := z) (hr ▸ ha0) (hr ▸ ha1)
    (hi ▸ (show 0 < s.im by linarith)) (Prep1122BinetSplit.binet_formula _ hp)
  simpa only [hi] using hD

end

section

open Real MeasureTheory Set

/-- LEAF. Class MEDIUM. Helfgott Part IV pages 408 and 409, display 15.66 and Corollary 15.17.
The vertical Mellin estimate with a supplied weighted Gaussian budget. -/
theorem book_mellin_vertical_bound_of_gaussian_budget (δ : ℝ) (s : ℂ)
    (hσ0 : 0 < s.re) (hδ : δ < 0) (ht : max (4 * π * |δ|) 40 ≤ s.im)
    {A B : ℝ} (hB : 0 ≤ B)
    (hcoef : A / s.im + 0.00104 / s.im ^ 2 ≤ B / s.im)
    (hWeight : ∀ {x y t : ℝ}, 0 < x → 0 < y → 40 ≤ t → t / 2 ≤ y ^ 2 →
      t ≤ x ^ 2 + y ^ 2 → (4 / 3 : ℝ) ≤ x * y / √(x ^ 2 + y ^ 2) →
      (∫ w : ℝ in Ioi (y / 2), exp (-(1 / 2) * w ^ 2)) ≤
        exp (-(1 / 2) * (y / 2) ^ 2) / (y / 2) →
      (∫ v : ℝ, exp (-(1 / 2) * (v - y) ^ 2) / (√(x ^ 2 + v ^ 2)) ^ s.re) ≤
        √(2 * π) * (1 + A / t) / (√(x ^ 2 + y ^ 2)) ^ s.re) :
    ‖gaussianMellin δ s‖ ≤
      (‖Complex.Gamma s‖ * exp (π * s.im / 2)) *
        exp (-BookE.E (s.im / (π * δ) ^ 2) * s.im) *
        ((1 + B / s.im) / (max (√s.im) (2 * π * |δ|)) ^ s.re) := by
  let ℓ := -2 * π * δ
  have hℓ : 0 < ℓ := by dsimp [ℓ]; nlinarith only [mul_pos pi_pos (neg_pos.mpr hδ)]
  have hℓabs : ℓ = 2 * π * |δ| := by rw [abs_of_neg hδ]; dsimp [ℓ]; ring
  have ht40 : 40 ≤ s.im := (le_max_right _ _).trans ht
  have ht0 : 0 < s.im := by linarith
  have htℓ : 2 * ℓ ≤ s.im := by
    rw [hℓabs, show 2 * (2 * π * |δ|) = 4 * π * |δ| by ring]
    exact (le_max_left _ _).trans ht
  obtain ⟨x, y, hx, hy, hxy, hxt, hyu⟩ := book_right_saddle_exists hℓ ht0
  obtain ⟨_, hyt, hSize⟩ := book_right_saddle_size hℓ hx hy hxy hxt
  have htq : s.im ≤ x ^ 2 + y ^ 2 := by
    have hz : (√s.im) ^ 2 ≤ (√(x ^ 2 + y ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (sqrt_nonneg _) ((le_max_left _ _).trans hSize) 2
    simpa only [sq_sqrt ht0.le, sq_sqrt (by positivity : 0 ≤ x ^ 2 + y ^ 2)] using hz
  have hRatio := book_right_saddle_ratio hℓ hx hy hxy hxt ht40 htℓ
  have hRate := book_vertical_saddle_rate hℓ ht0 hx hy hxy hyu
  have hArg : 4 * s.im / ℓ ^ 2 = s.im / (π * δ) ^ 2 := by
    dsimp [ℓ]
    field_simp [pi_ne_zero, hδ.ne]
    ring
  rw [hArg] at hRate
  have hGauss {a : ℝ} (ha : 0 < a) :
      (∫ v : ℝ in Ioi a, exp (-(1 / 2) * v ^ 2)) ≤ exp (-(1 / 2) * a ^ 2) / a := by
    have h := Decomp454b.gaussian_tail_le (1 / 2) a (by norm_num) ha
    rwa [show 2 * (1 / 2 : ℝ) * a = a by ring] at h
  have hW := hWeight hx hy ht40 hyt htq hRatio
    (hGauss (by positivity))
  have hFar := book_far_gaussian_tail ht40 hy hyt (hGauss (by positivity))
  have hJ := book_vertical_contour_from_gaussian_budget s hℓ hx hy ht40 hσ0.le hxy hxt hW hFar hcoef
  let L := (√(x ^ 2 + y ^ 2)) ^ s.re
  let M := (max (√s.im) (2 * π * |δ|)) ^ s.re
  let Q := √(2 * π)
  let P := (x ^ 2 - y ^ 2) / 2 + ℓ * y + s.im * arctan (y / x)
  let b := 1 + B / s.im
  have hb : 0 < b := by dsimp [b]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hM : 0 < M := by
    dsimp [M]
    exact rpow_pos_of_pos (lt_of_lt_of_le (sqrt_pos.mpr ht0) (le_max_left _ _)) _
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hMle : M ≤ L := by
    apply rpow_le_rpow (by positivity) _ hσ0.le
    rwa [hℓabs] at hSize
  rw [book_twisted_mellin_vertical δ s hσ0 hx]
  have he : ‖Complex.exp (-((2 * (π : ℂ) * δ) ^ 2) / 2)‖ = exp (-ℓ ^ 2 / 2) := by
    rw [Complex.norm_exp]
    congr 1
    have hh : (-(2 * (π : ℂ) * δ) ^ 2 / 2) = ((-ℓ ^ 2 / 2 : ℝ) : ℂ) := by
      dsimp [ℓ]
      push_cast
      ring
    rw [hh, Complex.ofReal_re]
  have heJ : (fun v : ℝ => Complex.exp (((x : ℂ) + (v : ℂ) * Complex.I) ^ 2 / 2 +
            (2 * (π : ℂ) * δ) * Complex.I * ((x : ℂ) + (v : ℂ) * Complex.I)) *
              ((x : ℂ) + (v : ℂ) * Complex.I) ^ (-s)) =
      fun v : ℝ => Complex.exp (((x : ℂ) + (v : ℂ) * Complex.I) ^ 2 / 2 -
        (-2 * (π : ℂ) * δ) * Complex.I * ((x : ℂ) + (v : ℂ) * Complex.I)) *
        ((x : ℂ) + (v : ℂ) * Complex.I) ^ (-s) := by
    funext v
    congr 2
    ring
  have hRateE : exp (-ℓ ^ 2 / 2) * exp P =
      exp (π * s.im / 2) * exp (-BookE.E (s.im / (π * δ) ^ 2) * s.im) := by
    rw [← exp_add, ← exp_add]
    congr 1
    change -ℓ ^ 2 / 2 + P = _ at hRate
    rw [hRate]
    ring
  rw [norm_mul, norm_div, norm_mul, he, Complex.norm_real, Real.norm_of_nonneg hQ.le, heJ]
  change _ ≤ (‖Complex.Gamma s‖ * exp (π * s.im / 2)) *
        exp (-BookE.E (s.im / (π * δ) ^ 2) * s.im) * (b / M)
  have hcast : (ℓ : ℂ) = -2 * (π : ℂ) * δ := by dsimp [ℓ]; push_cast; ring
  rw [hcast] at hJ
  change _ ≤ exp P * (Q * b / L) at hJ
  calc
    _ ≤ exp (-ℓ ^ 2 / 2) * ‖Complex.Gamma s‖ / Q * (exp P * (Q * b / L)) :=
      mul_le_mul_of_nonneg_left hJ (by positivity)
    _ = ‖Complex.Gamma s‖ * (exp (-ℓ ^ 2 / 2) * exp P) * (b / L) := by
      field_simp [hQ.ne', hL.ne']
    _ = (‖Complex.Gamma s‖ * exp (π * s.im / 2)) *
        exp (-BookE.E (s.im / (π * δ) ^ 2) * s.im) * (b / L) := by
      rw [hRateE]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hb.le hM hMle) (by positivity)

/-- LEAF. Class MEDIUM. Helfgott Part IV pages 408 and 409, display 15.66 and Corollary 15.17.
The normalized contour estimate before the explicit Gamma bound. -/
theorem book_mellin_vertical_before_gamma (δ : ℝ) (s : ℂ)
    (hσ0 : 0 < s.re) (hσ1 : s.re ≤ 1) (hδ : δ < 0)
    (ht : max (4 * π * |δ|) 40 ≤ s.im) :
    ‖gaussianMellin δ s‖ ≤
      (‖Complex.Gamma s‖ * exp (π * s.im / 2)) *
        exp (-BookE.E (s.im / (π * δ) ^ 2) * s.im) *
        ((1 + 5.34309 / s.im) / (max (√s.im) (2 * π * |δ|)) ^ s.re) := by
  have ht40 : 40 ≤ s.im := (le_max_right _ _).trans ht
  have ht0 : 0 < s.im := by linarith
  refine book_mellin_vertical_bound_of_gaussian_budget δ s hσ0 hδ ht
    (A := 16 / 3) (B := 5.34309) (by norm_num) ?_ ?_
  · apply (mul_le_mul_iff_of_pos_right ht0).mp
    field_simp
    linarith only [ht40]
  · intro x y t hx hy h40 hyt htq hr hG
    exact book_weighted_gaussian_integral hx hy h40 hyt htq hr hσ0.le hσ1 hG

end

section

open Real MeasureTheory Set
open scoped ComplexConjugate

/-- LEAF. Class EASY. Helfgott Part IV page 380, display 15.1, and pages 408 and 409, Corollary 15.17.
Conjugate the proved upper half plane estimate to obtain the negative ordinate estimate.
The raw Lean Mellin integral is zero on its nonintegrable boundary. -/
theorem book_mellin_negative_ordinate (δ : ℝ) (s : ℂ) (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1)
    (hδ : 0 < δ) (him : s.im < 0) (ht : max (4 * π * δ) 40 ≤ |s.im|) :
    ‖gaussianMellin δ s‖ ≤
      (1 + 5.6 / |s.im|) *
        (√(2 * π) * |s.im| ^ (s.re - 1 / 2) / (max (√|s.im|) (2 * π * δ)) ^ s.re) *
          exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) := by
  rcases hσ0.eq_or_lt with hσz | hσpos
  · rw [Decomp511a.raw_mellin_zero_re δ s hσz.symm, norm_zero]
    positivity
  have hcut : max (4 * π * |-δ|) 40 ≤ (conj s).im := by
    simpa only [abs_neg, abs_of_pos hδ, Complex.conj_im, abs_of_neg him] using ht
  have hV := book_mellin_vertical_before_gamma (-δ) (conj s)
    (by simpa only [Complex.conj_re] using hσpos)
    (by simpa only [Complex.conj_re] using hσ1) (neg_neg_of_pos hδ) hcut
  have hG := book_gamma_strip_upper (conj s) (by simpa only [Complex.conj_re] using hσ0)
    (by simpa only [Complex.conj_re] using hσ1) ((le_max_right _ _).trans hcut)
  have h := LeanLab.HelfgottMajor.book_opposite_mellin_positive_of_contour
    (-δ) (conj s) ((le_max_right _ _).trans hcut) hG hV
  have hn := congrArg norm (Decomp511b.twisted_mellin_conjugate δ s)
  rw [Complex.norm_conj] at hn
  simpa only [← hn, Complex.conj_re, Complex.conj_im, abs_neg, abs_of_pos hδ, abs_of_neg him,
    mul_neg, neg_sq] using h

end

section

open Real

/-- LEAF. Class EASY. Helfgott Part IV page 380, Theorem 15.1, display 15.1.
The opposite sign estimate on the closed critical strip for either sign of the shift. -/
theorem book_mellin_opposite_sign_closed_strip (δ : ℝ) (s : ℂ) (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1)
    (hδ : δ ≠ 0) (hsgn : δ * s.im < 0) (ht : max (4 * π * |δ|) 40 ≤ |s.im|) :
    ‖gaussianMellin δ s‖ ≤
      (1 + 5.6 / |s.im|) *
        (sqrt (2 * π) * |s.im| ^ (s.re - 1 / 2) / (max (sqrt |s.im|) (2 * π * |δ|)) ^ s.re) *
        exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) := by
  rcases lt_or_gt_of_ne hδ with hδneg | hδpos
  · have him : 0 < s.im := by
      by_contra! h
      exact hsgn.not_ge (mul_nonneg_of_nonpos_of_nonpos hδneg.le h)
    rw [abs_of_pos him] at ht ⊢
    rcases hσ0.eq_or_lt with hσz | hσpos
    · rw [Decomp511a.raw_mellin_zero_re δ s hσz.symm, norm_zero]
      positivity
    exact LeanLab.HelfgottMajor.book_opposite_mellin_positive_of_contour δ s
      ((le_max_right _ _).trans ht) (book_gamma_strip_upper s hσ0 hσ1 ((le_max_right _ _).trans ht))
      (book_mellin_vertical_before_gamma δ s hσpos hσ1 hδneg ht)
  · have him : s.im < 0 := by
      by_contra! h
      exact hsgn.not_ge (mul_nonneg hδpos.le h)
    rw [abs_of_pos hδpos] at ht ⊢
    exact book_mellin_negative_ordinate δ s hσ0 hσ1 hδpos him ht

end

section

open Real

/-- LEAF. Class EASY. Helfgott Part IV pages 404, 407 and 409, Corollary 15.13 and
display 15.61. Using the factor one over beta from Corollary 15.13 in the printed
coefficient calculation exceeds 5.6 at real part one and height forty. -/
theorem book_uncorrected_tail_budget_gt :
    (5.6 : ℝ) <
      2 / 9 + (1 + 2 / (9 * 40)) *
        (√(160 / π) * exp (-10 * (0.4899 : ℝ) ^ 2) * (3 / 4) * √20 / (2 * 0.4899) +
          24 / (8 * 40 * (1 - 0.4899) ^ 5) + 1 + 0.00104 / 40) := by
  have hs : (7.13 : ℝ) ≤ √(160 / π) := by
    apply le_sqrt_of_sq_le
    rw [le_div_iff₀ pi_pos]
    nlinarith only [Real.pi_lt_d6]
  have h20 : (4.47 : ℝ) ≤ √20 := le_sqrt_of_sq_le (by norm_num)
  have he : (0.0905 : ℝ) ≤ exp (-10 * (0.4899 : ℝ) ^ 2) := by
    have h := Real.exp_bound' (x := 0.8001) (by norm_num) (by norm_num) (n := 8) (by norm_num)
    have he' : exp (0.8001 : ℝ) ≤ 2.226 :=
      h.trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have h1 : exp (10 * (0.4899 : ℝ) ^ 2) ≤ (2.226 : ℝ) ^ 3 := by
      calc
        _ ≤ exp ((3 : ℕ) * 0.8001) := exp_le_exp.mpr (by norm_num)
        _ = exp (0.8001 : ℝ) ^ 3 := by rw [Real.exp_nat_mul]
        _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le he' 3
    rw [show -10 * (0.4899 : ℝ) ^ 2 = -(10 * (0.4899 : ℝ) ^ 2) by ring, exp_neg]
    rw [← one_div, le_div_iff₀ (exp_pos _)]
    exact
      ((mul_le_mul_of_nonneg_left h1 (by norm_num)).trans (by norm_num))
  have hmain : (7.13 : ℝ) * 0.0905 * (3 / 4) * 4.47 ≤
      √(160 / π) * exp (-10 * (0.4899 : ℝ) ^ 2) * (3 / 4) * √20 := by
    gcongr
  calc
    _ < (2 / 9 : ℝ) + (1 + 2 / (9 * 40)) *
        (7.13 * 0.0905 * (3 / 4) * 4.47 / (2 * 0.4899) +
          24 / (8 * 40 * (1 - 0.4899) ^ 5) + 1 + 0.00104 / 40) := by norm_num
    _ ≤ _ := by gcongr

end

section

open Real MeasureTheory Filter Set Asymptotics
open scoped Topology

/-- LEAF. Class MEDIUM. Helfgott Part IV page 380, display 15.1, and P0014 page 35,
display 4.14. The opposite sign bound holds for the continued Mellin transform. -/
theorem book_mellin_opposite_sign_continued
    (δ : ℝ) (s : ℂ) (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1)
    (hδ : δ ≠ 0) (hsgn : δ * s.im < 0) (ht : max (4 * π * |δ|) 40 ≤ |s.im|) :
    ‖(gaussianMellin δ (s + 2) -
       (2 * (π : ℂ) * Complex.I * δ) * gaussianMellin δ (s + 1)) / s‖ ≤
      (1 + 5.6 / |s.im|) *
        (sqrt (2 * π) * |s.im| ^ (s.re - 1 / 2) / (max (sqrt |s.im|) (2 * π * |δ|)) ^ s.re) *
        exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) := by
  let F : ℂ → ℂ := fun z => (gaussianMellin δ (z + 2) -
    (2 * (π : ℂ) * Complex.I * δ) * gaussianMellin δ (z + 1)) / z
  have hF (z : ℂ) (hz : 0 < z.re) : F z = gaussianMellin δ z := by
    have hne : z ≠ 0 := by
      intro h
      simp [h] at hz
    dsimp only [F]
    rw [← Decomp511b.twisted_mellin_recurrence δ z hz, mul_div_cancel_left₀ _ hne]
  change ‖F s‖ ≤ _
  rcases hσ0.eq_or_lt with hzero | hpos
  · let h : ℝ → ℂ := fun a => s + (a : ℂ)
    let B : ℝ → ℝ := fun a => (1 + 5.6 / |s.im|) *
      (sqrt (2 * π) * |s.im| ^ (a - 1 / 2) / (max (sqrt |s.im|) (2 * π * |δ|)) ^ a) *
      exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|)
    have ht0 : 0 < |s.im| := by linarith [(le_max_right (4 * π * |δ|) (40 : ℝ)).trans ht]
    have hs : s ≠ 0 := by
      intro he
      simp [he] at ht0
    have hdiff (z : ℂ) (hz : 0 < z.re) : DifferentiableAt ℂ (gaussianMellin δ) z := by
      let f : ℝ → ℂ := fun t => (Real.exp (-t ^ 2 / 2) : ℂ) * LeanLab.HelfgottArcs.e (δ * t)
      have hn (t : ℝ) : ‖f t‖ = Real.exp (-t ^ 2 / 2) := by
        have he : ‖LeanLab.HelfgottArcs.e (δ * t)‖ = 1 := by
          simp [LeanLab.HelfgottArcs.e, Complex.norm_exp, Complex.mul_re]
        dsimp only [f]
        rw [norm_mul, he, mul_one, Complex.norm_of_nonneg (exp_pos _).le]
      have hc : Continuous f := by unfold f LeanLab.HelfgottArcs.e; fun_prop
      have htop : f =O[atTop] (fun t : ℝ => Real.exp (-1 * t)) := by
        rw [← Asymptotics.isBigO_norm_left]
        simp_rw [hn]
        simpa only [one_mul, mul_one, neg_mul, mul_neg, div_eq_mul_inv, mul_comm] using
          (exp_neg_mul_sq_isLittleO_exp_neg (by norm_num : (0 : ℝ) < 1 / 2)).isBigO
      have hbot : f =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
        apply Asymptotics.isBigO_iff.mpr
        refine ⟨1, Eventually.of_forall fun t => ?_⟩
        simp only [hn, neg_zero, rpow_zero, norm_one, mul_one]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
      exact mellin_differentiableAt_of_isBigO_rpow_exp (by norm_num : (0 : ℝ) < 1)
        (hc.continuousOn.locallyIntegrableOn measurableSet_Ioi) htop hbot hz
    have hFc : ContinuousAt F s := by
      have h2 := ContinuousAt.comp (f := fun z : ℂ => z + 2)
        (hdiff (s + 2) (by simp; linarith)).continuousAt (by fun_prop)
      have h1 := ContinuousAt.comp (f := fun z : ℂ => z + 1)
        (hdiff (s + 1) (by simp; linarith)).continuousAt (by fun_prop)
      exact (h2.sub (h1.const_mul _)).div continuousAt_id hs
    have h0 : h 0 = s := by simp [h]
    have hh : ContinuousAt h 0 := by unfold h; fun_prop
    have htF : Tendsto (fun a => ‖F (h a)‖) (𝓝[>] 0) (𝓝 ‖F s‖) := by
      rw [← h0] at hFc ⊢
      exact (hFc.norm.comp hh).continuousWithinAt
    have hM : 0 < max (sqrt |s.im|) (2 * π * |δ|) :=
      (sqrt_pos.2 ht0).trans_le (le_max_left _ _)
    have hBc : ContinuousAt B 0 := by
      have hp : ContinuousAt (fun a : ℝ => |s.im| ^ (a - 1 / 2)) 0 :=
        continuousAt_const.rpow (by fun_prop) (Or.inl ht0.ne')
      have hq : ContinuousAt (fun a : ℝ => (max (sqrt |s.im|) (2 * π * |δ|)) ^ a) 0 :=
        continuousAt_const.rpow continuousAt_id (Or.inl hM.ne')
      dsimp only [B]
      exact (continuousAt_const.mul
        ((continuousAt_const.mul hp).div hq (rpow_pos_of_pos hM _).ne')).mul continuousAt_const
    have hle : ‖F s‖ ≤ B 0 := by
      refine le_of_tendsto_of_tendsto htF hBc.continuousWithinAt ?_
      have hnear : ∀ᶠ a : ℝ in 𝓝[>] 0, a < 1 :=
        eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num))
      filter_upwards [self_mem_nhdsWithin, hnear] with a ha ha1
      have hre : (h a).re = a := by simp [h, ← hzero]
      have him : (h a).im = s.im := by simp [h]
      have ha0 : 0 < a := ha
      have hp : 0 < (h a).re := by rwa [hre]
      rw [hF _ hp]
      simpa only [B, hre, him] using book_mellin_opposite_sign_closed_strip δ (h a)
        hp.le (by rw [hre]; exact ha1.le) hδ (by rwa [him]) (by rwa [him])
    simpa only [B, ← hzero] using hle
  · rw [hF _ hpos]
    exact book_mellin_opposite_sign_closed_strip δ s hσ0 hσ1 hδ hsgn ht

end

section

open Real Set

/-- LEAF. Class EASY. Helfgott Part IV page 399, display 15.45.
The sum of the two arctangents is bounded below by the stated rational function. -/
theorem book_arctan_endpoint {r : ℝ} (hr : 0 ≤ r) :
    3 * r / (1 + r ^ 2) ≤ arctan r + arctan (2 * r) := by
  let f : ℝ → ℝ := fun z => arctan z + arctan (2 * z) - 3 * z / (1 + z ^ 2)
  have hD (z : ℝ) : HasDerivAt f
      (18 * z ^ 4 / ((1 + z ^ 2) ^ 2 * (1 + 4 * z ^ 2))) z := by
    have h₁ := (hasDerivAt_arctan (2 * z)).comp z ((hasDerivAt_id z).const_mul 2)
    have h₂ := ((hasDerivAt_id z).const_mul 3).div
      (((hasDerivAt_id z).pow 2).const_add 1) (by change 1 + z ^ 2 ≠ 0; positivity)
    convert (((hasDerivAt_arctan z).add h₁).sub h₂) using 1 <;> try with_reducible_and_instances rfl
    · rfl
    · simp only [id_eq, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one, mul_one]
      field_simp
      ring
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun z => (hD z).continuousAt
  have hm : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) hc.continuousOn
      (fun z _ => (hD z).differentiableAt.differentiableWithinAt) (fun z _ => ?_)
    rw [(hD z).deriv]
    positivity
  have h := hm (show (0 : ℝ) ∈ Ici 0 by simp) hr hr
  have h0 : f 0 = 0 := by simp [f]
  rw [h0] at h
  exact sub_nonneg.mp h

end

section

open Real MeasureTheory Set
open scoped ComplexConjugate

/-- LEAF. Class MEDIUM. Helfgott Part IV pages 402 and 404, displays 15.49 and 15.57.
The paired reciprocal radius weight has a quadratic majorant up to real part two. -/
theorem book_gaussian_center_pair_to_two {x y w σ : ℝ} (hx : 0 < x) (hy : 0 < y) (hw : 0 ≤ w)
    (hwy : w ≤ y / 2) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 2) :
    (√(x ^ 2 + y ^ 2) / √(x ^ 2 + (y + w) ^ 2)) ^ σ +
      (√(x ^ 2 + y ^ 2) / √(x ^ 2 + (y - w) ^ 2)) ^ σ ≤
        2 * (1 + (16 / 3) * w ^ 2 / (x ^ 2 + y ^ 2)) := by
  let q := x ^ 2 + y ^ 2
  let L := √q
  let a := y * w / q
  obtain ⟨ha0, ha, ha2, hplus, hminus⟩ := book_center_radius_projection hx hy hw hwy
  change 0 ≤ a at ha0
  change a ≤ 1 / 2 at ha
  change a ^ 2 ≤ w ^ 2 / q at ha2
  have hpos : 0 < 1 - a ^ 2 := by
    nlinarith only [ha0, ha, mul_nonneg ha0 (sub_nonneg.mpr ha)]
  have hfrac : (1 / (1 + a)) ^ 2 + (1 / (1 - a)) ^ 2 =
      2 * (1 + a ^ 2 * ((3 - a ^ 2) / (1 - a ^ 2) ^ 2)) := by
    field_simp [show (1 + a) ≠ 0 by positivity, show (1 - a) ≠ 0 by linarith, hpos.ne']
    ring
  have hratio : (3 - a ^ 2) / (1 - a ^ 2) ^ 2 ≤ 16 / 3 := by
    rw [div_le_iff₀ (sq_pos_of_pos hpos)]
    have ha4 : a ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ ha0 ha 2
    have hLower : (3 / 4 : ℝ) ^ 2 ≤ (1 - a ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [ha4]) 2
    nlinarith only [sq_nonneg a, hLower]
  have hterm : a ^ 2 * ((3 - a ^ 2) / (1 - a ^ 2) ^ 2) ≤ (16 / 3) * w ^ 2 / q := by
    have hnon : 0 ≤ (3 - a ^ 2) / (1 - a ^ 2) ^ 2 := by
      have ha4 := pow_le_pow_left₀ ha0 ha 2
      exact div_nonneg (by linarith) (sq_nonneg _)
    calc
      _ ≤ (w ^ 2 / q) * (16 / 3) := mul_le_mul ha2 hratio hnon (by positivity)
      _ = _ := by ring
  have hlinear (z : ℝ) (hz : 0 < z) : z ^ σ ≤ 1 + (z ^ 2 - 1) * (σ / 2) := by
    have hh := rpow_one_add_le_one_add_mul_self (s := z ^ 2 - 1)
      (by nlinarith only [sq_nonneg z]) (show 0 ≤ σ / 2 by linarith)
      (show σ / 2 ≤ 1 by linarith)
    rw [show 1 + (z ^ 2 - 1) = z ^ 2 by ring, ← rpow_natCast_mul hz.le,
      show (2 : ℕ) * (σ / 2) = σ by push_cast; ring, mul_comm (σ / 2)] at hh
    exact hh
  change (L / _) ^ σ + (L / _) ^ σ ≤ _
  have hp := (Real.rpow_le_rpow (by positivity) hplus hσ0).trans
    (hlinear (1 / (1 + a)) (by positivity))
  have ham : 0 < 1 - a := by linarith
  have hm := (Real.rpow_le_rpow (by positivity) hminus hσ0).trans
    (hlinear (1 / (1 - a)) (div_pos zero_lt_one ham))
  have hsum : (1 / (1 + a)) ^ 2 + (1 / (1 - a)) ^ 2 - 2 ≤
      2 * ((16 / 3) * w ^ 2 / q) := by
    rw [hfrac]
    linarith only [hterm]
  have hscaled := mul_le_mul_of_nonneg_right hsum (show 0 ≤ σ / 2 by linarith)
  have hnonneg : 0 ≤ (16 / 3) * w ^ 2 / q := by positivity
  nlinarith only [hp, hm, hscaled, mul_nonneg hnonneg (sub_nonneg.mpr hσ1)]

end

section

open Real MeasureTheory Set
open scoped ComplexConjugate

/-- LEAF. Class MEDIUM. Helfgott Part IV pages 402 and 409, displays 15.51 and 15.67.
The squared reciprocal radius majorant preserves an explicit Gaussian tail budget. -/
theorem book_gaussian_half_window_tail_to_two {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : 40 ≤ t) (hyt : t / 2 ≤ y ^ 2)
    (hRatio : (4 / 3 : ℝ) ≤ x * y / √(x ^ 2 + y ^ 2))
    (hgauss : (∫ w : ℝ in Ioi (y / 2), exp (-(1 / 2) * w ^ 2)) ≤
      exp (-(1 / 2) * (y / 2) ^ 2) / (y / 2)) :
    2 * (√(x ^ 2 + y ^ 2) / x) ^ 2 * (∫ w : ℝ in Ioi (y / 2), exp (-(1 / 2) * w ^ 2)) ≤
      √(2 * π) * (14 / t) := by
  let L := √(x ^ 2 + y ^ 2)
  have ht0 : 0 < t := by linarith
  have hL : 0 < L := by dsimp [L]; positivity
  have hr : L / x ≤ 3 / 4 * y := by
    change (4 / 3 : ℝ) ≤ x * y / L at hRatio
    rw [le_div_iff₀ hL] at hRatio
    rw [div_le_iff₀ hx]
    linarith only [hRatio, show 3 / 4 * y * x = 3 / 4 * (x * y) by ring]
  have hc : y ^ 3 * exp (-y ^ 2 / 8) ≤ 90 * exp (-5 / 2) := by
    let r := y ^ 2 / 20
    have hr1 : 1 ≤ r := by dsimp [r]; linarith
    have hr0 : 0 < r := by linarith
    have hlog := Real.log_le_sub_one_of_pos hr0
    have hp : r ^ (3 / 2 : ℝ) ≤ exp ((y ^ 2 - 20) / 8) := by
      rw [Real.rpow_def_of_pos hr0]
      apply Real.exp_le_exp.mpr
      dsimp [r] at hr1 hlog
      linarith only [hr1, hlog]
    have hsqrt : √(20 : ℝ) ≤ 9 / 2 := by
      exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    have hpow : (20 : ℝ) ^ (3 / 2 : ℝ) ≤ 90 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        rpow_add (by norm_num), rpow_one, ← sqrt_eq_rpow]
      linarith only [hsqrt]
    have hrpow : r ^ (3 / 2 : ℝ) = y ^ 3 / (20 : ℝ) ^ (3 / 2 : ℝ) := by
      dsimp [r]
      rw [div_rpow (by positivity) (by norm_num), ← rpow_natCast_mul hy.le]
      norm_num [show (2 * (3 / 2) : ℝ) = 3 by norm_num]
    rw [hrpow, div_le_iff₀ (rpow_pos_of_pos (by norm_num) _)] at hp
    have hp' := mul_le_mul_of_nonneg_right hp (exp_pos (-y ^ 2 / 8)).le
    calc
      _ ≤ exp ((y ^ 2 - 20) / 8) * (20 : ℝ) ^ (3 / 2 : ℝ) * exp (-y ^ 2 / 8) := hp'
      _ = (20 : ℝ) ^ (3 / 2 : ℝ) * exp (-5 / 2) := by
        rw [mul_comm (exp _), mul_assoc, ← exp_add]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (exp_pos _).le
  have he : exp (-5 / 2) ≤ 1 / 12 := by
    rw [show -5 / (2 : ℝ) = -(5/2) by ring, exp_neg, one_div]
    apply (inv_le_inv₀ (exp_pos (5 / 2)) (by norm_num : (0 : ℝ) < 12)).2
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (x := 5 / 2) (by norm_num) 10)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hnorm : (5 / 2 : ℝ) ≤ √(2 * π) :=
    le_sqrt_of_sq_le (by linarith [pi_gt_d4])
  change 2 * (L / x) ^ 2 * _ ≤ _
  calc
    _ ≤ 2 * (3 / 4 * y) ^ 2 * (exp (-(1 / 2) * (y / 2) ^ 2) / (y / 2)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 2)
        (by norm_num)) hgauss (by positivity) (by positivity)
    _ = (9 / 4) * y * exp (-y ^ 2 / 8) := by
      rw [show -(1 / 2 : ℝ) * (y / 2) ^ 2 = -y ^ 2 / 8 by ring]
      field_simp [hy.ne']
      ring
    _ ≤ √(2 * π) * (14 / t) := by
      rw [← mul_div_assoc, le_div_iff₀ ht0]
      have hh := mul_le_mul_of_nonneg_left (by linarith only [hyt] : t ≤ 2 * y ^ 2)
        (show 0 ≤ (9 / 4 : ℝ) * y * exp (-y ^ 2 / 8) by positivity)
      have he' := mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 90)
      have ht' : (9 / 4 : ℝ) * y * exp (-y ^ 2 / 8) * (2 * y ^ 2) =
          (9 / 2) * (y ^ 3 * exp (-y ^ 2 / 8)) := by ring
      rw [ht'] at hh
      linarith only [hh, hc, he', hnorm]

end

section

open Real MeasureTheory Set
open scoped ComplexConjugate

/-- LEAF. Class MEDIUM. Helfgott Part IV pages 404 and 407, Corollary 15.13 and display 15.61.
Use the paired quadratic and tail allowances up to real part two. -/
theorem book_weighted_gaussian_integral_to_two {x y t σ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : 40 ≤ t) (hyt : t / 2 ≤ y ^ 2) (htq : t ≤ x ^ 2 + y ^ 2)
    (hRatio : (4 / 3 : ℝ) ≤ x * y / √(x ^ 2 + y ^ 2)) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 2)
    (hgauss : (∫ w : ℝ in Ioi (y / 2), exp (-(1 / 2) * w ^ 2)) ≤
      exp (-(1 / 2) * (y / 2) ^ 2) / (y / 2)) :
    (∫ v : ℝ, exp (-(1 / 2) * (v - y) ^ 2) / (√(x ^ 2 + v ^ 2)) ^ σ) ≤
      √(2 * π) * (1 + (58 / 3) / t) / (√(x ^ 2 + y ^ 2)) ^ σ := by
  let L := √(x ^ 2 + y ^ 2)
  have hL : 0 < L := by dsimp [L]; positivity
  have hroot (v : ℝ) : x ≤ √(x ^ 2 + v ^ 2) :=
    le_sqrt_of_sq_le (by nlinarith only [sq_nonneg v])
  have hCap (v : ℝ) : (L / √(x ^ 2 + v ^ 2)) ^ σ ≤ (L / x) ^ 2 := by
    apply le_trans (Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left hL.le hx (hroot v)) hσ0)
    simpa only [Real.rpow_two] using rpow_le_rpow_of_exponent_le ((one_le_div hx).mpr (hroot y)) hσ1
  convert book_weighted_gaussian_integral_of_budgets
    (B := 16 / 3) (C := 14) hx hy (by linarith) htq
    (by norm_num) hCap (fun _ hw hwy => book_gaussian_center_pair_to_two hx hy hw hwy hσ0 hσ1)
    (book_gaussian_half_window_tail_to_two hx hy ht hyt hRatio hgauss) using 1 <;> try with_reducible_and_instances rfl
  norm_num

end

section

open Real MeasureTheory Set
open scoped ComplexConjugate

/-- LEAF. Class MEDIUM. Helfgott Part IV pages 408 and 409, display 15.66.
The vertical contour budget up to real part two before the Gamma estimate. -/
theorem book_mellin_vertical_before_gamma_to_two (δ : ℝ) (s : ℂ)
    (hσ0 : 0 < s.re) (hσ1 : s.re ≤ 2) (hδ : δ < 0)
    (ht : max (4 * π * |δ|) 40 ≤ s.im) :
    ‖gaussianMellin δ s‖ ≤
      (‖Complex.Gamma s‖ * exp (π * s.im / 2)) *
        exp (-BookE.E (s.im / (π * δ) ^ 2) * s.im) *
        ((1 + 20 / s.im) / (max (√s.im) (2 * π * |δ|)) ^ s.re) := by
  have ht40 : 40 ≤ s.im := (le_max_right _ _).trans ht
  have ht0 : 0 < s.im := by linarith
  refine book_mellin_vertical_bound_of_gaussian_budget δ s hσ0 hδ ht
    (A := 58 / 3) (B := 20) (by norm_num) ?_ ?_
  · apply (mul_le_mul_iff_of_pos_right ht0).mp
    field_simp
    linarith only [ht40]
  · intro x y t hx hy h40 hyt htq hr hG
    exact book_weighted_gaussian_integral_to_two hx hy h40 hyt htq hr hσ0.le hσ1 hG

end

section

open Real MeasureTheory Set
open scoped ComplexConjugate

/-- LEAF. Class MEDIUM. Helfgott Part I pages 65 and 66, display 3.44.
The strip estimate above real part one follows from the Gamma recurrence. -/
theorem book_gamma_strip_upper_to_two (s : ℂ) (hσ0 : 1 ≤ s.re) (hσ1 : s.re ≤ 2)
    (ht : 40 ≤ s.im) :
    ‖Complex.Gamma s‖ * exp (π * s.im / 2) ≤
      (1 + 1 / (4 * s.im)) * (√(2 * π) * s.im ^ (s.re - 1 / 2)) := by
  let z := s - 1
  let t := s.im
  have ht' : 40 ≤ t := ht
  have ht0 : 0 < t := by linarith
  have hzi : z.im = t := by simp [z, t]
  have hzr : z.re = s.re - 1 := by simp [z]
  have hre0 : 0 ≤ z.re := by rw [hzr]; linarith
  have hre1 : z.re ≤ 1 := by rw [hzr]; linarith
  have hne : z ≠ 0 := by
    intro he
    rw [he] at hzi
    simp at hzi
    linarith
  have hΓ := book_gamma_strip_upper z hre0 hre1 (hzi ▸ ht')
  rw [hzi] at hΓ
  have hN : ‖z‖ ≤ t + 1 / (2 * t) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hzi]
    have hsq : z.re ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ hre0 hre1 2
    have htinv : 2 * t * (1 / (2 * t)) = 1 := by field_simp
    nlinarith only [hsq, htinv, sq_nonneg (1 / (2 * t))]
  have hcoef : (t + 1 / (2 * t)) * (1 + 2 / (9 * t)) ≤ t * (1 + 1 / (4 * t)) := by
    field_simp
    nlinarith only [ht', mul_le_mul_of_nonneg_right ht' ht0.le]
  have hΓeq : Complex.Gamma s = z * Complex.Gamma z := by
    rw [← Complex.Gamma_add_one z hne, show z + 1 = s by simp [z]]
  change _ ≤ (1 + 1 / (4 * t)) * (√(2 * π) * t ^ (s.re - 1 / 2))
  calc
    _ = ‖z‖ * (‖Complex.Gamma z‖ * exp (π * t / 2)) := by rw [hΓeq, norm_mul, mul_assoc]
    _ ≤ (t + 1 / (2 * t)) * ((1 + 2 / (9 * t)) * (√(2 * π) * t ^ (z.re - 1 / 2))) :=
      mul_le_mul hN hΓ (by positivity) (by positivity)
    _ = ((t + 1 / (2 * t)) * (1 + 2 / (9 * t))) * (√(2 * π) * t ^ (z.re - 1 / 2)) := by ring
    _ ≤ (t * (1 + 1 / (4 * t))) * (√(2 * π) * t ^ (z.re - 1 / 2)) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = _ := by
      rw [show s.re - 1 / 2 = (z.re - 1 / 2) + 1 by rw [hzr]; ring,
        rpow_add ht0, rpow_one]
      ring

end

section

open Real MeasureTheory Set
open scoped ComplexConjugate

/-- LEAF. Class MEDIUM. Helfgott Part IV page 380, display 15.1, and page 409,
Corollary 15.17. The opposite sign estimate for real part above one and at most two. -/
theorem book_mellin_opposite_sign_upper_strip (δ : ℝ) (s : ℂ) (hσ0 : 1 < s.re)
    (hσ1 : s.re ≤ 2) (hδ : δ ≠ 0) (hsgn : δ * s.im < 0)
    (ht : max (4 * π * |δ|) 40 ≤ |s.im|) :
    ‖gaussianMellin δ s‖ ≤
      (1 + 26.94 / |s.im|) *
        (sqrt (2 * π) * |s.im| ^ (s.re - 1 / 2) / (max (sqrt |s.im|) (2 * π * |δ|)) ^ s.re) *
        exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) := by
  have upper (d : ℝ) (z : ℂ) (h0 : 1 < z.re) (h1 : z.re ≤ 2) (hd : d < 0)
      (h : max (4 * π * |d|) 40 ≤ z.im) :
      ‖gaussianMellin d z‖ ≤
        (1 + 26.94 / z.im) *
          (√(2 * π) * z.im ^ (z.re - 1 / 2) / (max (√z.im) (2 * π * |d|)) ^ z.re) *
          exp (-BookE.E (z.im / (π * d) ^ 2) * z.im) := by
    let t := z.im
    let E := exp (-BookE.E (t / (π * d) ^ 2) * t)
    let M := (max (√t) (2 * π * |d|)) ^ z.re
    let S := √(2 * π) * t ^ (z.re - 1 / 2)
    have h40 : 40 ≤ t := (le_max_right _ _).trans h
    have ht0 : 0 < t := by linarith
    have hGa := book_gamma_strip_upper_to_two z h0.le h1 h40
    have hV := book_mellin_vertical_before_gamma_to_two d z (by linarith) h1 hd h
    have hb : (1 + 1 / (4 * t)) * (1 + 20 / t) ≤ 1 + 26.94 / t := by
      apply (mul_le_mul_iff_of_pos_right ht0).mp
      field_simp
      nlinarith only [h40, mul_le_mul_of_nonneg_right h40 ht0.le]
    change _ ≤ (1 + 26.94 / t) * (S / M) * E
    calc
      _ ≤ (‖Complex.Gamma z‖ * exp (π * t / 2)) * E * ((1 + 20 / t) / M) := hV
      _ ≤ ((1 + 1 / (4 * t)) * S) * E * ((1 + 20 / t) / M) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGa (by positivity))
          (by positivity)
      _ = ((1 + 1 / (4 * t)) * (1 + 20 / t)) * (S / M) * E := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity))
        (by positivity)
  rcases lt_or_gt_of_ne hδ with hδneg | hδpos
  · have him : 0 < s.im := by
      by_contra! h
      exact hsgn.not_ge (mul_nonneg_of_nonpos_of_nonpos hδneg.le h)
    rw [abs_of_pos him] at ht ⊢
    exact upper δ s hσ0 hσ1 hδneg ht
  · have him : s.im < 0 := by
      by_contra! h
      exact hsgn.not_ge (mul_nonneg hδpos.le h)
    have hv := upper (-δ) (conj s) (by simpa only [Complex.conj_re] using hσ0)
      (by simpa only [Complex.conj_re] using hσ1) (neg_neg_of_pos hδpos)
      (by simpa only [abs_neg, Complex.conj_im, abs_of_neg him] using ht)
    have hn := congrArg norm (Decomp511b.twisted_mellin_conjugate δ s)
    rw [Complex.norm_conj] at hn
    simpa only [← hn, Complex.conj_re, Complex.conj_im, abs_neg, abs_of_neg him,
      mul_neg, neg_sq] using hv

end

section

open Real MeasureTheory Set
open scoped ComplexConjugate

/-- LEAF. Class EASY. Helfgott Part IV page 380, Theorem 15.1, display 15.1.
The continued Mellin bound on the full opposite sign strip of real parts zero to two. -/
theorem book_mellin_opposite_sign_to_two (δ : ℝ) (s : ℂ) (hσ0 : 0 ≤ s.re) (hσ2 : s.re ≤ 2)
    (hδ : δ ≠ 0) (hsgn : δ * s.im < 0) (ht : max (4 * π * |δ|) 40 ≤ |s.im|) :
    ‖(gaussianMellin δ (s + 2) -
       (2 * (π : ℂ) * Complex.I * δ) * gaussianMellin δ (s + 1)) / s‖ ≤
      (1 + (if s.re ≤ 1 then 5.6 else 26.94) / |s.im|) *
        (sqrt (2 * π) * |s.im| ^ (s.re - 1 / 2) / (max (sqrt |s.im|) (2 * π * |δ|)) ^ s.re) *
        exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) := by
  by_cases hσ1 : s.re ≤ 1
  · rw [ite_eq_left hσ1]
    exact book_mellin_opposite_sign_continued δ s hσ0 hσ1 hδ hsgn ht
  · have hσ : 1 < s.re := lt_of_not_ge hσ1
    have hs : s ≠ 0 := by
      intro he
      norm_num [he] at hσ
    rw [ite_eq_right hσ1, ← Decomp511b.twisted_mellin_recurrence δ s (by linarith),
      mul_div_cancel_left₀ _ hs]
    exact book_mellin_opposite_sign_upper_strip δ s hσ hσ2 hδ hsgn ht

end

end LeanLab.HelfgottMajor.SplitGaussian123
