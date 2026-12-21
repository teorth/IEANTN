module

public import LeanLab.Compat.Arctan
public import Mathlib
public import LeanLab.HelfgottMajor.Route669
public import LeanLab.HelfgottMajor.Gaussian309
public import LeanLab.HelfgottMajor.BookL1523
public import LeanLab.HelfgottMajor.SPLIT_book_opposite_mellin_positive_of_contour
public import LeanLab.HelfgottMajor.Decomp511a
public import LeanLab.HelfgottMajor.Decomp511b
public import LeanLab.HelfgottMajor.BookE
public import LeanLab.HelfgottMajor.Gamma503
public import LeanLab.HardyLittlewood1923.ComplexGammaIdentity
public import LeanLab.RamareSaouter2003.Decomp579c
public import LeanLab.HelfgottMajor.BookZeroSplit1122
public import LeanLab.HelfgottMajor.UpperWeightedTail748

/-!
Helfgott Part IV, Chapters 15 and 16.
The vertical contour proof pairs displacements on opposite sides of the saddle.
At real part zero the sealed Mellin definition uses the raw integral.
The zeta specialization uses the cited count at heights at least 100. AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor.S16Split820
open Real

/-- LEAF. Class EASY. Part IV page 409, display 15.68.
At the book's choice of beta the quartic contribution to the coefficient
of the reciprocal height is at most 2.171625 throughout the unit strip. -/
theorem quartic_remainder_le {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    σ * (σ + 1) * (σ + 2) * (σ + 3) /
      (8 * 40 * (1 - 0.4899) ^ (σ + 4)) ≤ 2.171625 := by
  have hnum : σ * (σ + 1) * (σ + 2) * (σ + 3) ≤ 1 * 2 * 3 * 4 := by
    gcongr <;> linarith
  have hpow := Real.rpow_le_rpow_of_exponent_ge
    (by norm_num : (0 : ℝ) < 1 - 0.4899) (by norm_num : (1 : ℝ) - 0.4899 ≤ 1)
    (by linarith : σ + 4 ≤ (5 : ℝ))
  rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [hnum, hpow]

/-- LEAF. Class MEDIUM. Part IV page 409, display 15.67.
At beta equal to 0.4899 the Gaussian term in the contour error
coefficient is at most 2.171435 for every sigma at most one. -/
theorem gaussian_coefficient_le {σ : ℝ} (hσ : σ ≤ 1) :
    √(160 / π) * exp (-10 * (0.4899 : ℝ) ^ 2) * (3 / 4 : ℝ) ^ σ *
      (20 : ℝ) ^ (σ / 2) ≤ 2.171435 := by
  have hπ : √(160 / π) ≤ 7.136497 := by
    apply sqrt_le_iff.mpr
    refine ⟨by norm_num, (div_le_iff₀ pi_pos).mpr ?_⟩
    linarith only [pi_gt_d20]
  have hsum := sum_le_exp_of_nonneg (x := 10 * (0.4899 : ℝ) ^ 2) (by norm_num) 14
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
  norm_num at hsum
  have he : exp (-10 * (0.4899 : ℝ) ^ 2) ≤ 0.09071616 := by
    rw [neg_mul, exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
    linarith only [hsum]
  have hs : √(20 : ℝ) ≤ 4.472136 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hp : (3 / 4 : ℝ) ^ σ * (20 : ℝ) ^ (σ / 2) ≤ (3 / 4 : ℝ) * √20 := by
    rw [show σ / 2 = (1 / 2 : ℝ) * σ by ring, rpow_mul (by norm_num : (0 : ℝ) ≤ 20),
      ← sqrt_eq_rpow, ← mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 4) (sqrt_nonneg _)]
    have hbase : 1 ≤ (3 / 4 : ℝ) * √20 := by
      have : (2 : ℝ) ≤ √20 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      linarith
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hbase hσ
  calc
    _ = (√(160 / π) * exp (-10 * (0.4899 : ℝ)^2)) *
        ((3 / 4 : ℝ)^σ * (20 : ℝ)^(σ / 2)) := by ring
    _ ≤ (7.136497 * 0.09071616) * ((3 / 4 : ℝ) * 4.472136) := by
      apply mul_le_mul (mul_le_mul hπ he (exp_pos _).le (by norm_num))
        (hp.trans (mul_le_mul_of_nonneg_left hs (by norm_num))) (by positivity) (by norm_num)
    _ ≤ _ := by norm_num

/-- LEAF. Class EASY. Part IV page 409, after displays 15.67 and 15.68.
At beta equal to 0.4899 the full expression bounding the vertical
contour error coefficient is at most 5.34309 on the unit strip. -/
theorem contour_coefficient_le {σ t : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (ht : 40 ≤ t) :
    √(160 / π) * exp (-10 * (0.4899 : ℝ) ^ 2) * (3 / 4 : ℝ) ^ σ * (20 : ℝ) ^ (σ / 2) +
      σ * (σ + 1) * (σ + 2) * (σ + 3) / (8 * 40 * (1 - 0.4899) ^ (σ + 4)) +
      σ * (σ + 1) / 2 + 0.00104 / t ≤ 5.34309 := by
  have hquad : σ * (σ + 1) ≤ 1 * 2 := by gcongr <;> linarith
  have hlast : 0.00104 / t ≤ 0.00104 / 40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht
  linarith only [gaussian_coefficient_le h1, quartic_remainder_le h0 h1, hquad, hlast]

/-- LEAF. Class MEDIUM. Part IV page 409, display 15.67.
Above the saddle height the Gaussian factor absorbs the power of y.
The cutoff on beta is the squared condition in the book. -/
theorem saddle_height_tail_le {σ t y β : ℝ} (hσ : 0 ≤ σ) (ht : 40 ≤ t) (hy : 0 < y) (hty : t ≤ 2 * y ^ 2)
    (hβ : σ + 1 ≤ 20 * β ^ 2) :
    exp (-(β ^ 2) * y ^ 2 / 2) / y ^ (1 - σ) ≤
      2 * exp (-10 * β ^ 2) * (20 : ℝ) ^ ((σ + 1) / 2) / t := by
  have h20 : 20 ≤ y ^ 2 := by linarith
  have ht0 : 0 < t := by linarith
  have hy2 : 0 < y ^ 2 := sq_pos_of_pos hy
  have hr := log_le_sub_one_of_pos (div_pos hy2 (by norm_num : (0 : ℝ) < 20))
  rw [log_div hy2.ne' (by norm_num)] at hr
  have hmul := mul_le_mul_of_nonneg_left hr (show 0 ≤ (σ + 1) / 2 by linarith)
  have hdec : -(β ^ 2) * y ^ 2 / 2 + log (y ^ 2) * ((σ + 1) / 2) ≤
      -10 * β ^ 2 + log 20 * ((σ + 1) / 2) := by
    nlinarith only [hmul, mul_nonneg (sub_nonneg.mpr hβ) (sub_nonneg.mpr h20)]
  have he := exp_le_exp.mpr hdec
  rw [exp_add, exp_add, ← rpow_def_of_pos hy2, ← rpow_def_of_pos (by norm_num : (0:ℝ) < 20)] at he
  have hpow : y ^ (1 - σ) * (y ^ 2) ^ ((σ + 1) / 2) = y ^ 2 := by
    rw [← rpow_natCast y 2, ← rpow_mul hy.le, ← rpow_add hy]
    congr 1
    norm_num
    ring
  rw [div_le_div_iff₀ (rpow_pos_of_pos hy _) ht0]
  calc
    _ ≤ exp (-(β ^ 2) * y ^ 2 / 2) * (2 * y ^ 2) :=
      mul_le_mul_of_nonneg_left hty (exp_nonneg _)
    _ = 2 * (exp (-(β ^ 2) * y ^ 2 / 2) * (y ^ 2) ^ ((σ + 1) / 2)) * y ^ (1 - σ) := by
      linear_combination (-2 * exp (-(β ^ 2) * y ^ 2 / 2)) * hpow
    _ ≤ _ := by
      rw [mul_assoc (2 : ℝ) (exp (-10 * β ^ 2))]
      gcongr

/-- LEAF. Class EASY. Part IV page 431, display 16.20, with Part I page 73,
displays 3.62 and 3.63. Keep both endpoints. At height 100 the two
reciprocal errors allow 1.99835 in the logarithmic count majorant.
CONDITIONAL ON the stated Trudgian count on the tail. -/
theorem zeta_weighted_endpoint (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 100 ≤ T)
    (hcount : ∀ t, T ≤ t → |ZeroCount1623.bookCount χ t - ZeroCount1623.bookMain 1 t - 7/8| ≤
      0.17 * log t + 1.998 + 5 / (48 * π * t) + 0.068 / t ^ 3)
    (f : ℝ → ℝ) (hf : AntitoneOn f (Set.Ici T)) (hn : ∀ t, T ≤ t → 0 ≤ f t)
    (hi : MeasureTheory.IntegrableOn (fun t => f t * TailIntegral123.countDensity ((1 : ℕ) : ℝ) t)
      (Set.Ioi T)) :
    Summable (fun ρ : S11TailLemma43.UpIdx χ T => (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im) ∧
    (∑' ρ : S11TailLemma43.UpIdx χ T, (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im) ≤
      (∫ t in Set.Ioi T, f t * TailIntegral123.countDensity ((1 : ℕ) : ℝ) t) +
        2 * f T * (0.17 * log T + 1.99835) := by
  apply upper_weighted_tail_of_log_count χ (k := 7/8) hT (by norm_num) _ f hf hn hi
  intro t ht
  rw [← sub_sub]
  have ht100 := hT.trans ht
  have ha : (5 : ℝ) / (48 * π * t) ≤ 5 / 14400 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.mpr pi_gt_three.le) (show 0 ≤ t by linarith)]
  have hb : (0.068 : ℝ) / t ^ 3 ≤ 0.068 / 100 ^ 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) ht100 3)
  linarith only [hcount t ht, ha, hb]

/-- LEAF. Class MEDIUM. Part IV page 405, Lemma 15.15, display 15.58.
The product of the positive saddle coordinates divided by their
Euclidean norm is at least the smaller of the two printed bounds.
The two equations are the real and imaginary parts of display 15.25. -/
theorem saddle_product_lower {t ℓ x y : ℝ} (hℓ : 0 < ℓ) (hx : 0 < x) (hy : 0 < y)
    (hreal : x ^ 2 = y ^ 2 - ℓ * y) (him : t = x * (2 * y - ℓ)) :
    min (2 * t / (3 * ℓ)) (√t / 2) ≤ x * y / √(x ^ 2 + y ^ 2) := by
  let u := x / y
  have hu : 0 < u := div_pos hx hy
  have hxu : u * y = x := div_mul_cancel₀ _ hy.ne'
  have hu1 : u < 1 := by
    apply (div_lt_one hy).mpr
    nlinarith [mul_pos hℓ hy]
  have hℓ' : ℓ = y * (1-u^2) := by
    dsimp [u]
    field_simp
    nlinarith [hreal]
  have ht : t = u * y^2 * (1+u^2) := by rw [him, hℓ', ← hxu]; ring
  have he : √(x^2 + y^2) = y * √(1+u^2) := by
    rw [← hxu, show (u*y)^2 + y^2 = y^2 * (1+u^2) by ring,
      sqrt_mul (sq_nonneg _), sqrt_sq hy.le]
  let v := √(1+u^2)
  have hv : 0 < v := sqrt_pos.mpr (by positivity)
  have hv2 : v^2 = 1+u^2 := sq_sqrt (by positivity)
  rw [he, ← hxu]
  change min _ _ ≤ u*y*y/(y*v)
  rw [show u*y*y/(y*v) = u*y/v by field_simp]
  by_cases ha : u ≤ 1/3
  · apply (min_le_left _ _).trans
    rw [div_le_div_iff₀ (by positivity : 0 < 3*ℓ) hv, ht, hℓ']
    have hu2 : u^2 ≤ 1/9 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 1/3+u by linarith)]
    have hv' : v ≤ 10/9 := by nlinarith [sq_nonneg (v-10/9)]
    have hk : 2*(1+u^2)*v ≤ 3*(1-u^2) := by
      nlinarith [mul_le_mul (by linarith : 1+u^2 ≤ 10/9) hv' hv.le (by norm_num : 0 ≤ (10/9:ℝ))]
    nlinarith only [mul_le_mul_of_nonneg_left hk (mul_nonneg hu.le (sq_nonneg y))]
  · apply (min_le_right _ _).trans
    rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 2) hv]
    have hp : 0 ≤ (1-u)*(u^3+u^2+3*u-1) :=
      mul_nonneg (by linarith) (by nlinarith [sq_nonneg u, pow_nonneg hu.le 3])
    have hk : (1+u^2)^2 ≤ 4*u := by nlinarith only [hp]
    have hnon : 0 ≤ t := by rw [ht]; positivity
    have hs : (√t*v)^2 ≤ (u*y*2)^2 := by
      rw [mul_pow, sq_sqrt hnon, hv2, ht]
      nlinarith only [mul_le_mul_of_nonneg_left hk (mul_nonneg hu.le (sq_nonneg y))]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hs

/-- LEAF. Class MEDIUM. Part IV pages 405 and 409, displays 15.58 and 15.67.
The quadratic saddle equations give all three size bounds used in the tail. -/
theorem saddle_geometry {t ℓ : ℝ} (ht : 40 ≤ t) (hℓ : 0 < ℓ) (hcut : 2 * ℓ ≤ t)
    (u : ℂ) (hx : 0 < u.re) (hu : u ^ 2 = Complex.I * ℓ * u + Complex.I * t) :
    0 < u.im ∧ t ≤ 2 * u.im ^ 2 ∧ max (√t) ℓ ≤ ‖u‖ ∧ 4/3 * ‖u‖ ≤ u.re * u.im := by
  have hr := congrArg Complex.re hu
  have hi := congrArg Complex.im hu
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at hr hi
  have he1 : u.re ^ 2 = u.im ^ 2 - ℓ * u.im := by linarith only [hr]
  have he2 : t = u.re * (2*u.im - ℓ) := by linarith only [hi]
  have hy : 0 < u.im := by
    by_contra! hn
    nlinarith only [he2,ht,mul_nonpos_of_nonneg_of_nonpos hx.le hn,mul_pos hℓ hx]
  have hxy : u.re ≤ u.im := by nlinarith [mul_nonneg hℓ.le hy.le]
  have hly : ℓ ≤ u.im := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) hy,sq_nonneg u.re]
  have hn : ‖u‖^2 = u.re^2 + u.im^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hprod := saddle_product_lower hℓ hx hy he1 he2
  rw [← hn, sqrt_sq (norm_nonneg _)] at hprod
  have h1 : 4/3 ≤ 2*t/(3*ℓ) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have h2 : (4/3 : ℝ) ≤ √t/2 := by
    have : 4 ≤ √t := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    linarith
  refine ⟨hy, ?_, max_le ?_ ?_, ?_⟩
  · nlinarith only [he2,mul_nonneg hℓ.le hx.le,mul_nonneg (sub_nonneg.mpr hxy) hy.le]
  · apply sqrt_le_iff.mpr
    exact ⟨norm_nonneg _,by nlinarith [sq_nonneg (u.re-u.im),mul_nonneg hx.le hℓ.le]⟩
  · exact hly.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  · exact (le_div_iff₀ ((Complex.abs_im_le_norm _).trans_lt' ((le_abs_self _).trans_lt' hy))).mp
      ((le_min h1 h2).trans hprod)

/-- LEAF. Class MEDIUM. Part IV page 399, display 15.45.
At the negative endpoint the arctangent lies below its tangent. -/
theorem arctan_endpoint {r : ℝ} (hr : 0 ≤ r) : 3*r/(1+r^2) ≤ arctan r + arctan (2*r) := by
  let f := fun x : ℝ => arctan x + arctan (2*x) - 3*x/(1+x^2)
  have hd (x : ℝ) : HasDerivAt f (18*x^4/((1+x^2)^2*(4*x^2+1))) x := by
    have hd1 := ((hasDerivAt_id x).const_mul (2:ℝ)).arctan
    have hd2 := ((hasDerivAt_id x).const_mul (3:ℝ)).div
      (((hasDerivAt_id x).pow 2).const_add (1:ℝ)) (by dsimp; positivity)
    apply HasDerivAt.congr_deriv (((hasDerivAt_arctan x).add hd1).sub hd2)
    dsimp
    field_simp
    ring
  have hm := monotone_of_hasDerivAt_nonneg hd (fun x => by positivity)
  have h := hm hr
  simpa [f] using (sub_nonneg.mp (show 0 ≤ f r by simpa [f] using h))

/-- LEAF. Class MEDIUM. Part IV page 399, display 15.44.
The tangent at a nonnegative point bounds the arctangent down to minus twice that point. -/
theorem arctan_tangent {a x : ℝ} (ha : 0 ≤ a) (hx : -2*a ≤ x) :
    arctan x ≤ arctan a + (x-a)/(1+a^2) := by
  let f := fun y : ℝ => arctan a + (y-a)/(1+a^2) - arctan y
  let d := fun y : ℝ => 1/(1+a^2) - 1/(1+y^2)
  have hd (y : ℝ) : HasDerivAt f (d y) y :=
    ((((hasDerivAt_id y).sub_const a).div_const (1+a^2)).const_add (arctan a)).sub (hasDerivAt_arctan y)
  have hc := fun y : ℝ => (hd y).continuousAt
  have hp {y : ℝ} (h : a^2 ≤ y^2) : 0 ≤ d y := by
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hm {y : ℝ} (h : y^2 ≤ a^2) : d y ≤ 0 := by
    exact sub_nonpos.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hz : f a = 0 := by simp [f]
  apply sub_nonneg.mp (show 0 ≤ f x from ?_)
  by_cases hright : a ≤ x
  · have hmono : MonotoneOn f (Set.Ici a) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) (fun y _ => (hc y).continuousWithinAt)
        (fun y _ => (hd y).hasDerivWithinAt)
      intro y hy
      have hy' : a ≤ y := interior_subset hy
      exact hp (pow_le_pow_left₀ ha hy' 2)
    rw [← hz]
    exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hright) hright
  by_cases hleft : x ≤ -a
  · have hmono : MonotoneOn f (Set.Iic (-a)) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic _) (fun y _ => (hc y).continuousWithinAt)
        (fun y _ => (hd y).hasDerivWithinAt)
      intro y hy
      have hy' : y ≤ -a := Set.mem_Iic.mp (interior_subset hy)
      apply hp
      nlinarith [mul_nonneg (show 0 ≤ -y-a by linarith) (show 0 ≤ -y+a by linarith)]
    have he : 0 ≤ f (-2*a) := by
      dsimp [f]
      rw [neg_mul, arctan_neg]
      have h := arctan_endpoint ha
      linear_combination h
    exact he.trans (hmono (show -2*a ≤ -a by linarith) hleft hx)
  · have hmono : AntitoneOn f (Set.Icc (-a) a) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (fun y _ => (hc y).continuousWithinAt)
        (fun y _ => (hd y).hasDerivWithinAt)
      intro y hy
      have hy' : -a ≤ y ∧ y ≤ a := Set.mem_Icc.mp (interior_subset hy)
      apply hm
      nlinarith [mul_nonneg (sub_nonneg.mpr hy'.2) (show 0 ≤ a+y by linarith [hy'.1])]
    rw [← hz]
    exact hmono ⟨by linarith,by linarith⟩ ⟨by linarith,le_rfl⟩ (by linarith)

/-- LEAF. Class MEDIUM. Part IV page 407, display 15.60.
On the central range the real phase drops by at least half the squared distance to the saddle. -/
theorem saddle_phase_drop {x y y₀ ℓ t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) (hy₀ : 0 < y₀)
    (hreal : x ^ 2 = y₀ ^ 2 - ℓ * y₀) (him : t = x * (2*y₀-ℓ))
    (hy : -2*y₀ ≤ y) :
    (x^2-y^2)/2 + ℓ*y + t*arctan (y/x) ≤
      (x^2-y₀^2)/2 + ℓ*y₀ + t*arctan (y₀/x) - (y-y₀)^2/2 := by
  have hcut : -2*(y₀/x) ≤ y/x := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hy hx.le
  have htan := mul_le_mul_of_nonneg_left (arctan_tangent (div_nonneg hy₀.le hx.le) hcut) ht
  have hslope : t*x = (y₀-ℓ)*(x^2+y₀^2) := by
    rw [him]
    linear_combination y₀ * hreal
  have he : t*((y/x-y₀/x)/(1+(y₀/x)^2)) = (y₀-ℓ)*(y-y₀) := by
    field_simp
    linear_combination (y-y₀)*hslope
  rw [mul_add, he] at htan
  linarith only [htan]

/-- LEAF. Class MEDIUM. Part IV page 409, display 15.67.
The off-saddle term normalized by the main scale costs at most 2.171435 over the height. -/
theorem off_saddle_error_le {σ t x y m : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (ht : 40 ≤ t)
    (hx : 0 < x) (hy : 0 < y) (hm : 0 ≤ m) (hprod : 4/3*m ≤ x*y) (hty : t ≤ 2*y^2) :
    √(2/π) * exp (-(0.4899 : ℝ)^2*y^2/2) * (m/x)^σ / y ≤ 2.171435/t := by
  have hmp : m/x ≤ 3/4*y := (div_le_iff₀ hx).mpr (by linarith only [hprod])
  have hp := rpow_le_rpow (div_nonneg hm hx.le) hmp h0
  rw [mul_rpow (by norm_num : 0 ≤ (3/4:ℝ)) hy.le] at hp
  have htail := saddle_height_tail_le (β := 0.4899) h0 ht hy hty (by linarith)
  have he : (20:ℝ)^((σ+1)/2) = 20^(σ/2)*√20 := by
    rw [show (σ+1)/2 = σ/2+1/2 by ring, rpow_add (by norm_num : (0:ℝ)<20), ← sqrt_eq_rpow]
  have hc : √(160 / π) = 2 * √(2 / π) * √20 := by
    have eq : 160 / π = (2:ℝ)^2 * (2 / π) * 20 := by ring
    rw [eq,sqrt_mul (by positivity),sqrt_mul (sq_nonneg _),sqrt_sq (by norm_num)]
  calc
    _ ≤ √(2/π) * exp (-(0.4899 : ℝ)^2*y^2/2) * ((3/4:ℝ)^σ * y^σ) / y := by gcongr
    _ = (√(2/π) * (3/4:ℝ)^σ) * (exp (-(0.4899 : ℝ)^2*y^2/2) / y^(1-σ)) := by
      rw [rpow_sub hy,rpow_one]
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring
    _ ≤ (√(2/π) * (3/4:ℝ)^σ) * (2 * exp (-10*(0.4899:ℝ)^2) * 20^((σ+1)/2) / t) := by gcongr
    _ = (√(160/π) * exp (-10*(0.4899:ℝ)^2) * (3/4:ℝ)^σ * 20^(σ/2))/t := by
      rw [he,hc]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (gaussian_coefficient_le h1) (by linarith)

/-- LEAF. Class EASY. Part IV pages 406 to 409, displays 15.59 and 15.66 to 15.68.
The two errors in the vertical estimate contribute at most 5.34309 over the height
after the saddle norm is factored out. -/
theorem vertical_error_budget {σ t x y m ε : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (ht : 40 ≤ t)
    (hx : 0 < x) (hy : 0 < y) (hm : 0 < m) (hprod : 4/3*m ≤ x*y) (hty : t ≤ 2*y^2)
    (hε : ε ≤ σ*(σ+1)/(2*t) +
      σ*(σ+1)*(σ+2)*(σ+3)/(8*(1-0.4899)^(σ+4)*t^2) + 0.00104/t^2) :
    (1+ε)/m^σ + √(2/π)*exp (-(0.4899:ℝ)^2*y^2/2)/(x^σ*y) ≤
      (1+5.34309/t)/m^σ := by
  have ht0 : 0 < t := by linarith
  let p := (1-0.4899:ℝ)^(σ+4)
  have hp : 0 < p := rpow_pos_of_pos (by norm_num) _
  let Q := σ*(σ+1)*(σ+2)*(σ+3)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hq : Q/(8*40*p) ≤ 2.171625 := quartic_remainder_le h0 h1
  have hq' : Q/(8*p*t) ≤ 2.171625 := (div_le_div_of_nonneg_left hQ (by positivity)
    (show 8*40*p ≤ 8*p*t by nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr ht)])).trans hq
  have hquad : σ*(σ+1) ≤ 1*2 := by gcongr <;> linarith
  have hlast := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 0.00104)
    (by norm_num : (0:ℝ) < 40) ht
  change ε ≤ σ*(σ+1)/(2*t) + Q/(8*p*t^2) + 0.00104/t^2 at hε
  have he := mul_le_mul_of_nonneg_right hε ht0.le
  have hid : (σ*(σ+1)/(2*t) + Q/(8*p*t^2) + 0.00104/t^2)*t =
      σ*(σ+1)/2 + Q/(8*p*t) + 0.00104/t := by field_simp
  rw [hid] at he
  have he' : ε ≤ 3.171651/t := (le_div_iff₀ ht0).mpr (by linarith only [he,hquad,hq',hlast])
  have hf := off_saddle_error_le h0 h1 ht hx hy hm.le hprod hty
  rw [div_rpow hm.le hx.le] at hf
  apply (le_div_iff₀ (rpow_pos_of_pos hm _)).mpr
  calc
    _ = 1+ε + √(2/π)*exp (-(0.4899:ℝ)^2*y^2/2)*(m^σ/x^σ)/y := by
      field_simp [ne_of_gt (rpow_pos_of_pos hm σ)]
    _ ≤ 1+3.171651/t+2.171435/t := by linarith only [he',hf]
    _ ≤ _ := by
      rw [add_assoc, ← add_div]
      gcongr <;> norm_num

open MeasureTheory Set in
/-- LEAF. Class MEDIUM. Part I page 65, Corollary 3.10, display 3.44.
This is the upper Gamma estimate used on Part IV page 408 after display
15.66, for real part from zero to two and height at least 40. -/
theorem gamma_strip_upper (s : ℂ) (h0 : 0 ≤ s.re) (h1 : s.re ≤ 2) (ht : 40 ≤ s.im) :
    ‖Complex.Gamma s‖ * exp (π * s.im / 2) ≤
      (1 + 2 / (9 * s.im)) * (√(2 * π) * s.im ^ (s.re - 1 / 2)) := by
  have ht0 : 0 < s.im := by linarith
  have harg := LeanLab.RamareSaouter2003.Stirling518.arg_upper_half_plane s h0 ht0
  have hmain : ((s - 1/2) * Complex.log s - s).re ≤
      (s.re - 1/2) * log s.im - π * s.im / 2 + 3 / s.im ^ 2 := by
    have hratio : 0 ≤ s.re / s.im := div_nonneg h0 ht0.le
    have harg' := mul_le_mul_of_nonneg_left (arctan_le_self hratio) ht0.le
    rw [show s.im * (s.re / s.im) = s.re by field_simp] at harg'
    have hs : ‖s‖ ^ 2 = s.im ^ 2 * (1 + (s.re / s.im) ^ 2) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      field_simp
      ring
    have hlog := congrArg log hs
    rw [log_pow, log_mul (by positivity) (by positivity), log_pow] at hlog
    have hl0 : 0 ≤ log (1 + (s.re / s.im) ^ 2) := log_nonneg (by nlinarith [sq_nonneg (s.re / s.im)])
    have hl := log_le_sub_one_of_pos (by positivity : 0 < 1 + (s.re / s.im) ^ 2)
    have hB : (s.re / s.im) ^ 2 ≤ 4 / s.im ^ 2 := by
      rw [div_pow, div_le_div_iff_of_pos_right (sq_pos_of_pos ht0)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 2+s.re by linarith)]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.log_re,
      Complex.log_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re,
      Complex.one_im, zero_div, sub_zero, harg]
    have hgap : log ‖s‖ - log s.im ≤ 2 / s.im ^ 2 := by
      rw [show 4/s.im^2 = 2*(2/s.im^2) by ring] at hB
      norm_num only [Nat.cast_ofNat] at hlog
      linarith only [hB,hlog,hl]
    have hnonneg : 0 ≤ log ‖s‖ - log s.im := by linarith
    rw [show 3/s.im^2 = (3/2)*(2/s.im^2) by ring]
    nlinarith only [harg', hgap, mul_nonneg (show 0 ≤ 3/2 - (s.re - 1/2) by linarith) hnonneg]
  let J := ∫ x : ℝ in Set.Ioi (0 : ℝ),
    (bernoulliFun 4 (Int.fract x) : ℂ) / (s + x) ^ 4
  have hst := LeanLab.RamareSaouter2003.Decomp579c.gamma_log_norm_stirling s h0 ht0
  change log ‖Complex.Gamma s‖ = _ + log (√(2*π)) + (s⁻¹).re/12 - (s⁻¹^3).re/360 - J.re/4 at hst
  have hJ : ‖J‖ ≤ 2 / (45 * s.im ^ 3) := by
    obtain ⟨hi, hv⟩ := LeanLab.RamareSaouter2003.Decomp579c.shifted_inverse_four s.im ht0
    have bound := MeasureTheory.norm_integral_le_of_norm_le (hi.const_mul (2/15 : ℝ)) (f := fun x : ℝ =>
      (bernoulliFun 4 (Int.fract x) : ℂ) / (s + x) ^ 4) (by
        filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with x hx
        have h := LeanLab.RamareSaouter2003.Decomp579c.fourth_kernel_bound s.re s.im x h0 ht0 hx.le
        simpa only [LeanLab.RamareSaouter2003.Decomp579c.periodicB4_eq_mathlib,
          Complex.re_add_im] using h)
    rw [MeasureTheory.integral_const_mul, hv] at bound
    exact bound.trans_eq (by ring)
  have hnorm : s.im ≤ ‖s‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
  have hi : ‖s⁻¹‖ ≤ 1 / s.im := by
    rw [norm_inv, ← one_div]
    exact one_div_le_one_div_of_le ht0 hnorm
  have hi3 := pow_le_pow_left₀ (norm_nonneg _) hi 3
  rw [← norm_pow, one_div_pow] at hi3
  have he1 := (le_abs_self _).trans (Complex.abs_re_le_norm s⁻¹)
  have he2 := (neg_le_abs (s⁻¹ ^ 3).re).trans (Complex.abs_re_le_norm _)
  have he3 := (neg_le_abs J.re).trans (Complex.abs_re_le_norm _)
  have hbudget : 3/s.im^2 + (1/s.im)/12 + (1/s.im^3)/360 +
      (2/(45*s.im^3))/4 ≤ 1/(6*s.im) := by
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ s.im - 40 by linarith) ht0.le]
  have hlog : log ‖Complex.Gamma s‖ + π * s.im / 2 ≤
      log (√(2*π)) + log s.im * (s.re-1/2) + 1/(6*s.im) := by
    linarith only [hmain,hst,he1.trans hi,he2.trans hi3,he3.trans hJ,hbudget]
  have hsmall : 1/(6*s.im) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hexp := exp_bound_div_one_sub_of_interval (by positivity : 0 ≤ 1/(6*s.im)) hsmall
  have hrat : 1/(1-1/(6*s.im)) ≤ 1+2/(9*s.im) := by
    rw [div_le_iff₀ (sub_pos.mpr hsmall)]
    field_simp
    nlinarith
  have hn : 0 < ‖Complex.Gamma s‖ := norm_pos_iff.mpr (Complex.Gamma_ne_zero (by
    intro n hn
    have := congrArg Complex.im hn
    simp at this
    linarith))
  have hx := exp_le_exp.mpr hlog
  rw [exp_add, exp_log hn, exp_add, exp_add, exp_log (by positivity),
    ← rpow_def_of_pos ht0] at hx
  exact hx.trans (by rw [mul_comm (1 + _)]; gcongr; exact hexp.trans hrat)

/-- LEAF. Class MEDIUM. Part IV page 392, display 15.22.
This is the inner Fourier Gaussian integral on a vertical line in the Mellin representation. -/
theorem vertical_gaussian_integral (c d v : ℝ) :
    (∫ y : ℝ, Complex.exp (((c : ℂ) + y * Complex.I)^2 / 2 + Complex.I*d*(c+y*Complex.I) - (c+y*Complex.I)*v)) =
      (√(2*π) : ℝ) * Complex.exp ((d:ℂ)^2/2 - (v:ℂ)^2/2 + Complex.I*d*v) := by
  let b : ℂ := -1/2
  let a : ℂ := Complex.I*c-d-Complex.I*v
  let k : ℂ := (c:ℂ)^2/2 + Complex.I*d*c - c*v
  have hQ := integral_cexp_quadratic (b := b) (by norm_num [b]) a k
  have hlin (y : ℝ) : ((c:ℂ)+y*Complex.I)^2/2 + Complex.I*d*(c+y*Complex.I) - (c+y*Complex.I)*v =
      b*y^2+a*y+k := by
    dsimp [a,b,k]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hconst : k - a^2/(4*b) = (d:ℂ)^2/2 - (v:ℂ)^2/2 + Complex.I*d*v := by
    dsimp [a,b,k]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hroot : ((π:ℂ) / -b) ^ (1/2:ℂ) = (√(2*π):ℝ) := by
    rw [sqrt_eq_rpow, Complex.ofReal_cpow (by positivity : (0:ℝ) ≤ 2*π)]
    push_cast
    congr 1
    dsimp [b]
    ring
  simp_rw [hlin]
  rw [hQ,hroot,hconst]

open Complex MeasureTheory Set in
/-- LEAF. Class MEDIUM. Part IV page 392, display 15.22.
On the open right half plane the Fourier Gaussian and the Gamma Laplace
transform give the vertical integral on any line of positive real part. -/
theorem vertical_mellin_identity {s : ℂ} (hs : 0 < s.re) {c : ℝ} (hc : 0 < c) (δ : ℝ) :
    (∫ y : ℝ, Complex.exp (((c:ℂ)+y*I)^2/2+I*(2*π*δ : ℝ)*(c+y*I))*((c:ℂ)+y*I)^(-s)) *
      Complex.Gamma s =
    ((√(2*π):ℝ):ℂ) * Complex.exp (((2*π*δ : ℝ):ℂ)^2/2) *
      SplitGaussian123.gaussianMellin δ s := by
  let d := 2*π*δ
  have hLap := fun (z : ℂ) (hz : 0 < z.re) =>
    LeanLab.HardyLittlewood1923.Task52.gammaLaplace_eq hs hz
  have hInt := LeanLab.HardyLittlewood1923.Task52.gammaLaplace_integrable
    (s := s) (z := (c:ℂ)) hs (by simpa using hc)
  let z := fun y : ℝ => (c:ℂ)+y*I
  let K := fun y : ℝ => Complex.exp ((z y)^2/2+I*d*z y)
  let A := fun v : ℝ => (v:ℂ)^(s-1)
  let F := fun y v : ℝ => K y*(A v*Complex.exp (-z y*v))
  have hK : Integrable K := by
    have h := integrable_cexp_quadratic' (b := (-1/2:ℂ)) (by norm_num) (I*c-d) ((c:ℂ)^2/2+I*d*c)
    apply h.congr
    filter_upwards [] with y
    dsimp [K,z]
    congr 1
    ring_nf
    simp [I_sq]
    ring
  let phase := fun p : ℝ × ℝ => Complex.exp (-I*p.1*p.2)
  have hphase : Continuous phase := by dsimp [phase]; fun_prop
  have hB (p : ℝ × ℝ) : ‖phase p‖ ≤ 1 := by simp [phase,Complex.norm_exp]
  have hprod := (hK.mul_prod hInt).mul_bdd hphase.aestronglyMeasurable (Filter.Eventually.of_forall hB)
  have hF : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi 0))) := by
    apply hprod.congr
    filter_upwards [] with p
    dsimp [F,Function.uncurry,phase,z,A]
    rw [mul_assoc, mul_assoc, ← Complex.exp_add]
    congr 3
    ring
  have swap := integral_integral_swap hF
  have lhs (y : ℝ) : (∫ v : ℝ in Ioi 0, F y v) = (K y*(z y)^(-s))*Complex.Gamma s := by
    rw [show (∫ v : ℝ in Ioi 0, F y v) =
      K y * ∫ v : ℝ in Ioi 0, A v*Complex.exp (-z y*v) by
        exact integral_const_mul _ _]
    rw [show (∫ v : ℝ in Ioi 0, A v*Complex.exp (-z y*v)) = (z y)^(-s)*Complex.Gamma s
      from hLap _ (by simpa [z] using hc)]
    ring
  have rhs (v : ℝ) : (∫ y : ℝ, F y v) = ((√(2*π):ℝ):ℂ)*Complex.exp ((d:ℂ)^2/2) *
      (A v*Complex.exp (-(v:ℂ)^2/2+I*d*v)) := by
    have hi (y : ℝ) : F y v = A v * Complex.exp ((z y)^2/2+I*d*z y-z y*v) := by
      dsimp [F,K]
      rw [sub_eq_add_neg, Complex.exp_add ((z y)^2/2+I*d*z y), neg_mul]
      ring
    simp_rw [hi]
    rw [integral_const_mul, show (∫ y : ℝ, Complex.exp ((z y)^2/2+I*d*z y-z y*v)) = _
      from vertical_gaussian_integral c d v]
    rw [← mul_assoc, show (d:ℂ)^2/2-(v:ℂ)^2/2+I*d*v =
      (d:ℂ)^2/2+(-(v:ℂ)^2/2+I*d*v) by ring, Complex.exp_add]
    ring
  simp_rw [lhs,rhs] at swap
  rw [integral_mul_const, integral_const_mul] at swap
  have hmel : SplitGaussian123.gaussianMellin δ s =
      ∫ v : ℝ in Ioi 0, A v*Complex.exp (-(v:ℂ)^2/2+I*d*v) := by
    unfold SplitGaussian123.gaussianMellin mellin
    apply integral_congr_ae
    filter_upwards [] with v
    simp only [smul_eq_mul, LeanLab.HelfgottArcs.e, Complex.exp_add]
    rw [Complex.ofReal_exp]
    dsimp [d,A]
    push_cast
    congr 3 <;> ring
  rw [hmel]
  exact swap

/-- LEAF. Class MEDIUM. Part IV pages 394 and 395, displays 15.31 and 15.33,
and page 408, displays 15.64 and 15.65. The positive saddle coordinates
satisfy the quadratic equations and give the decay exponent in display 15.63. -/
theorem exists_saddle_with_phase {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x^2 = y^2-ℓ*y ∧ t = x*(2*y-ℓ) ∧
      -(ℓ^2)/2+(x^2-y^2)/2+ℓ*y+t*arctan (y/x) = π*t/2-BookE.E (4*t/ℓ^2)*t := by
  let r := 4*t/ℓ^2
  let v := BookE.ups r
  let w := √((√(1+r^2)-1)/2)
  have hr : 0 < r := by dsimp [r]; positivity
  have hj : 1 < √(1+r^2) := (lt_sqrt (by norm_num)).mpr (by nlinarith [sq_pos_of_pos hr])
  have hv : 0 < v := by dsimp [v,BookE.ups]; positivity
  have hw : 0 < w := sqrt_pos.mpr (by linarith)
  have hv2 : v^2 = (1+√(1+r^2))/2 := sq_sqrt (by positivity)
  have hw2 : w^2 = (√(1+r^2)-1)/2 := sq_sqrt (by linarith)
  have hdiff : v^2-w^2 = 1 := by linarith
  have hprod : 2*v*w = r := by
    apply (sq_eq_sq₀ (by positivity) hr.le).mp
    rw [mul_pow,mul_pow,hv2,hw2]
    nlinarith only [sq_sqrt (show 0 ≤ 1+r^2 by positivity)]
  let x := ℓ*w/2
  let y := ℓ*(1+v)/2
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < y := by dsimp [y]; positivity
  have hreal : x^2 = y^2-ℓ*y := by
    dsimp [x,y]
    linear_combination (-(ℓ^2)/4)*hdiff
  have him : t = x*(2*y-ℓ) := by
    have he : ℓ^2*r = 4*t := by dsimp [r]; field_simp
    dsimp [x,y]
    linear_combination -(ℓ^2/4)*hprod - he/4
  let a := x/y
  have ha : 0 < a := div_pos hx hy
  have haeq : a = w/(1+v) := by dsimp [a,x,y]; field_simp
  have hcos : cos (2*arctan a) = 1/v := by
    rw [cos_two_mul,cos_sq_arctan,haeq]
    field_simp
    linear_combination (v+1)*hdiff
  have hang := congrArg arccos hcos
  rw [arccos_cos (by positivity : 0 ≤ 2*arctan a)
    (by linarith [arctan_lt_pi_div_two a])] at hang
  have hinv := arctan_inv_of_pos ha
  change arctan (x/y)⁻¹ = _ at hinv
  rw [inv_div] at hinv
  have hR : t/r = ℓ^2/4 := by dsimp [r]; field_simp
  refine ⟨x,y,hx,hy,hreal,him,?_⟩
  change _ = π*t/2 - (arccos (1/v)/2 - (v-1)/r)*t
  rw [← hang, hinv,hreal]
  dsimp only [y]
  linear_combination -(v-1)*hR

/-- LEAF. Class MEDIUM. Part IV page 404, Corollary 15.13, and page 407, display 15.61.
For opposite Gaussian displacements up to half the saddle norm the sum of
the two normalized weights is at most two plus six times the squared relative displacement. -/
theorem paired_inverse_powers {a b σ : ℝ} (ha : 0 ≤ a) (hc : a ≤ 1/4) (hb : b^2 ≤ 4*a)
    (hplus : 0 < 1+a+b) (hminus : 0 < 1+a-b) (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    (1/(1+a+b))^(σ/2) + (1/(1+a-b))^(σ/2) ≤ 2+6*a := by
  have hprod : (1-a)^2 ≤ (1+a+b)*(1+a-b) := by nlinarith only [hb]
  have hnum : 2*(1+a) ≤ (2+12*a)*(1-a)^2 := by
    nlinarith only [mul_nonneg ha (show 0 ≤ 6-22*a by linarith), pow_nonneg ha 3]
  have hsum : 1/(1+a+b) + 1/(1+a-b) ≤ 2+12*a := by
    rw [div_add_div _ _ hplus.ne' hminus.ne', div_le_iff₀ (mul_pos hplus hminus)]
    linarith only [hnum.trans (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 2+12*a))]
  have hpow {z : ℝ} (hz : 0 ≤ z) : z^(σ/2) ≤ 1+σ/2*(z-1) := by
    simpa only [show 1+(z-1) = z by ring] using rpow_one_add_le_one_add_mul_self
      (s := z-1) (by linarith) (by linarith : 0 ≤ σ/2) (by linarith)
  have hp := hpow (show 0 ≤ 1/(1+a+b) by positivity)
  have hm := hpow (show 0 ≤ 1/(1+a-b) by positivity)
  nlinarith only [hp,hm,mul_le_mul_of_nonneg_left hsum (show 0 ≤ σ/2 by linarith),
    mul_nonneg (sub_nonneg.mpr h1) ha]

/-- LEAF. Class EASY. Part IV page 407, display 15.61.
Apply the paired inverse power estimate to the actual radii on the vertical line.
The normalization is by the saddle norm. -/
theorem paired_vertical_weights {x y m h σ : ℝ} (hx : 0 < x) (hm : 0 < m)
    (hm2 : m^2 = x^2+y^2) (hh : |h| ≤ m/2) (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    (m/√(x^2+(y+h)^2))^σ + (m/√(x^2+(y-h)^2))^σ ≤ 2+6*(h/m)^2 := by
  let a := (h/m)^2
  let b := 2*y*h/m^2
  have ha : 0 ≤ a := sq_nonneg _
  have hc : a ≤ 1/4 := by
    dsimp [a]
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hm)]
    nlinarith [(sq_le_sq₀ (abs_nonneg h) (show 0 ≤ m/2 by positivity)).mpr hh, sq_abs h]
  have hb : b^2 ≤ 4*a := by
    dsimp [a,b]
    field_simp
    nlinarith only [mul_nonneg (sq_nonneg h) (sq_nonneg x),
      congrArg (fun a : ℝ => a*h^2) hm2]
  have hsq (k : ℝ) : 0 < x^2+(y+k)^2 := by positivity
  have hratio (k : ℝ) :
      (m/√(x^2+(y+k)^2))^σ = (1/((x^2+(y+k)^2)/m^2))^(σ/2) := by
    have he : (m/√(x^2+(y+k)^2))^2 = 1/((x^2+(y+k)^2)/m^2) := by
      rw [div_pow,sq_sqrt (hsq k).le,one_div_div]
    rw [← he, ← rpow_natCast (m/√(x^2+(y+k)^2)) 2, ← rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  have heplus : (x^2+(y+h)^2)/m^2 = 1+a+b := by dsimp [a,b]; field_simp; nlinarith only [hm2]
  have heminus : (x^2+(y+ -h)^2)/m^2 = 1+a-b := by dsimp [a,b]; field_simp; nlinarith only [hm2]
  have hp := div_pos (hsq h) (sq_pos_of_pos hm)
  have hn := div_pos (hsq (-h)) (sq_pos_of_pos hm)
  rw [heplus] at hp
  rw [heminus] at hn
  rw [sub_eq_add_neg y h, hratio h, hratio (-h),heplus,heminus]
  exact paired_inverse_powers ha hc hb hp hn h0 h1

/-- LEAF. Class EASY. Part IV pages 407 and 408, Proposition 15.16.
Above height 40 an exponent at least one eighth of the height absorbs twice the height. -/
theorem twice_height_le_exp {A t : ℝ} (ht : 40 ≤ t) (hA : t/8 ≤ A) : 2*t ≤ exp A := by
  have h5 := sum_le_exp_of_nonneg (x := (5:ℝ)) (by norm_num) 6
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.factorial] at h5
  norm_num at h5
  have hrem := add_one_le_exp (A-5)
  rw [show A = 5+(A-5) by ring, exp_add]
  have := mul_le_mul (show 80 ≤ exp 5 by linarith only [h5]) hrem
      (by linarith : 0 ≤ A-5+1) (exp_nonneg 5)
  linarith

/-- LEAF. Class EASY. Part IV page 407, after display 15.61.
Below minus twice the saddle ordinate the increase of the quadratic term
controls the phase. The twist and arctangent terms both decrease. -/
theorem far_phase_drop {x y Y ℓ t : ℝ} (hx : 0 < x) (hY : 0 < Y) (hℓ : 0 ≤ ℓ)
    (ht : 0 ≤ t) (hy : y ≤ -2*Y) :
    (x^2-y^2)/2+ℓ*y+t*arctan (y/x) - ((x^2-Y^2)/2+ℓ*Y+t*arctan (Y/x)) ≤
      -y^2/4-Y^2/2 := by
  have hle : y ≤ Y := by linarith
  have hangle := arctan_le_arctan_iff.mpr (div_le_div_of_nonneg_right hle hx.le)
  nlinarith only [mul_le_mul_of_nonneg_left hangle ht,mul_le_mul_of_nonneg_left hle hℓ,
    mul_nonneg (show 0 ≤ -y-2*Y by linarith) (show 0 ≤ -y+2*Y by linarith)]

/-- LEAF. Class EASY. Part IV pages 407 and 408, lower part of the vertical contour.
The Gaussian majorant below minus twice the saddle ordinate costs at most
one over the height after division by the full Gaussian mass. -/
theorem far_gaussian_budget {Y t : ℝ} (ht : 40 ≤ t) (hY : t ≤ 2*Y^2) :
    (∫ y : ℝ, exp (-y^2/4-Y^2/2)) ≤ √(2*π)/t := by
  have ht0 : 0 < t := by linarith
  have he := twice_height_le_exp ht (show t/8 ≤ Y^2/2 by linarith)
  have hval : (∫ y : ℝ, exp (-y^2/4-Y^2/2)) = √(π/(1/4))/exp (Y^2/2) := by
    simp_rw [sub_eq_add_neg, exp_add, exp_neg (Y^2/2),
      show ∀ y : ℝ, -y^2/4 = -(1/4:ℝ)*y^2 by intro y; ring]
    rw [MeasureTheory.integral_mul_const, integral_gaussian]
    rfl
  rw [hval, div_le_div_iff₀ (exp_pos _) ht0]
  have hs : √(π/(1/4)) ≤ 2*√(2*π) := by
    rw [← sqrt_sq (by norm_num : (0:ℝ) ≤ 2), ← sqrt_mul (by positivity)]
    apply sqrt_le_sqrt
    linarith [pi_pos]
  calc
    _ ≤ (2*√(2*π))*t := mul_le_mul_of_nonneg_right hs ht0.le
    _ = √(2*π)*(2*t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (sqrt_nonneg _)

open MeasureTheory Set in
/-- LEAF. Class EASY. Part IV pages 401 to 404, displays 15.50 and 15.53.
The standard Gaussian and its second moment on the positive half line
both integrate to half the square root of two pi. -/
theorem gaussian_half_moments :
    (∫ h : ℝ in Ioi 0, exp (-h^2/2)) = √(2*π)/2 ∧
    (∫ h : ℝ in Ioi 0, h^2*exp (-h^2/2)) = √(2*π)/2 := by
  constructor
  · simpa only [neg_mul,show ∀ h : ℝ, -((1/2)*h^2) = -h^2/2 by intro h; ring,
      show π/(1/2:ℝ) = 2*π by ring] using integral_gaussian_Ioi (1/2:ℝ)
  · have hm := Decomp511b.gaussian_power_moment 3 (1/2) (by norm_num) (by norm_num)
    rw [show (3:ℝ)/2 = 1/2+1 by norm_num, Gamma_add_one (by norm_num : (1/2:ℝ) ≠ 0),
      Gamma_one_half_eq, one_div_div, div_one, rpow_add_one (by norm_num : (2:ℝ) ≠ 0),
      ← sqrt_eq_rpow] at hm
    norm_num only [show (3:ℝ)-1 = ((2:ℕ):ℝ) by norm_num, rpow_natCast] at hm
    simp_rw [show ∀ h : ℝ, -((1/2)*h^2) = -h^2/2 by intro h; ring] at hm
    rw [sqrt_mul (by norm_num)]
    convert hm using 1 <;> try with_reducible_and_instances rfl
    · congr 1
      ext h
      norm_num [rpow_two]
    · ring

open MeasureTheory Set in
/-- LEAF. Class EASY. Part IV page 407, display 15.61.
Outside half the saddle norm the Gaussian tail from both sides,
each with weight at most the saddle norm, costs at most one over the height
after division by the Gaussian mass. -/
theorem gaussian_outer_budget {m t : ℝ} (hm : 0 < m) (ht : 40 ≤ t) (htm : t ≤ m^2) :
    2*m*(∫ h : ℝ in Ioi (m/2), exp (-h^2/2)) ≤ √(2*π)/t := by
  have ht0 : 0 < t := by linarith
  have htail := (Decomp511a.gaussian_tail_bound 1 (m/2) (by norm_num) (by norm_num)
    (by positivity)).2
  norm_num [rpow_neg_one] at htail
  have hexp := twice_height_le_exp ht (show t/8 ≤ m^2/8 by linarith)
  have hpi : 2 ≤ √(2*π) := (le_sqrt (by norm_num) (by positivity)).mpr (by linarith [pi_gt_three])
  calc
    _ ≤ 2*m*((2/m)*exp (-(m/2)^2/2)) := by gcongr
    _ = 4/exp (m^2/8) := by
      rw [show -(m/2)^2/2 = -(m^2/8) by ring, exp_neg]
      field_simp
      <;> ring
    _ ≤ 2/t := by rw [div_le_div_iff₀ (exp_pos _) ht0]; linarith
    _ ≤ _ := div_le_div_of_nonneg_right hpi ht0.le

open MeasureTheory Set in
/-- LEAF. Class MEDIUM. Part IV page 407, display 15.61, on the unit strip.
Integrate the paired bounds against the Gaussian. A global weight bound
covers the region beyond half the norm. -/
theorem paired_gaussian_integral {m t : ℝ} (hm : 0 < m) (ht : 40 ≤ t) (htm : t ≤ m^2)
    (f : ℝ → ℝ) (hf : ∀ h, 0 ≤ f h ∧ f h ≤ m)
    (hp : ∀ h, 0 ≤ h → h ≤ m/2 → f h+f (-h) ≤ 2+6*(h/m)^2) :
    (∫ h : ℝ, exp (-h^2/2)*f h) ≤ √(2*π)*(1+4/t) := by
  let G := fun h : ℝ => exp (-h^2/2)
  let F := fun h : ℝ => G h*f h
  change (∫ h, F h) ≤ _
  by_cases hi : Integrable F
  swap
  · rw [integral_undef hi]
    positivity
  have ht0 : 0 < t := by linarith
  have hG : Integrable G := by
    simpa only [G,show ∀ h : ℝ, -(1/2:ℝ)*h^2 = -h^2/2 by intro h; ring] using
      integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)
  have hG2 : Integrable (fun h : ℝ => h^2*G h) := by
    simpa only [G,rpow_two,show ∀ h : ℝ, -(1/2:ℝ)*h^2 = -h^2/2 by intro h; ring] using
      integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2) (by norm_num : (-1:ℝ) < 2)
  let P := fun h : ℝ => 2*G h + (6/m^2)*(h^2*G h)
  let H := (Ioi (m/2)).indicator (fun h : ℝ => (2*m)*G h)
  have hP : Integrable P := (hG.const_mul 2).add (hG2.const_mul _)
  have hH : Integrable H := (hG.const_mul _).indicator measurableSet_Ioi
  have hcomp : (∫ h, F h) = ∫ h in Ioi 0, F h+F (-h) := by
    rw [integral_add hi.integrableOn hi.comp_neg.integrableOn, integral_comp_neg_Ioi, neg_zero]
    simpa only [compl_Ioi] using (integral_add_compl (s := Ioi 0) measurableSet_Ioi hi).symm
  have hle : (∫ h, F h) ≤ ∫ h in Ioi 0, P h+H h := by
    rw [hcomp]
    apply integral_mono_ae (hi.integrableOn.add hi.comp_neg.integrableOn) (hP.add hH).integrableOn
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with h hh
    have hge : 0 ≤ G h := exp_nonneg _
    have he : G (-h) = G h := by simp [G]
    dsimp only [F,P,Pi.add_apply]
    rw [he, ← mul_add]
    by_cases hc : h ≤ m/2
    · have hz : H h = 0 := indicator_of_notMem (not_lt.mpr hc) _
      rw [hz, add_zero]
      calc
        _ ≤ G h*(2+6*(h/m)^2) := mul_le_mul_of_nonneg_left (hp h hh.le hc) hge
        _ = _ := by ring
    · have hfull : H h = 2*m*G h := indicator_of_mem (lt_of_not_ge hc) _
      rw [hfull]
      have hsum : f h+f (-h) ≤ 2*m := by linarith only [(hf h).2,(hf (-h)).2]
      nlinarith only [mul_le_mul_of_nonneg_left hsum hge, hge,
        mul_nonneg (show 0 ≤ 6/m^2 by positivity) (mul_nonneg (sq_nonneg h) hge)]
  have hmom := gaussian_half_moments
  have hHval : (∫ h in Ioi 0, H h) = 2*m*(∫ h in Ioi (m/2),G h) := by
    rw [show (∫ h in Ioi 0,H h) =
      ∫ h in Ioi 0 ∩ Ioi (m/2),2*m*G h from setIntegral_indicator measurableSet_Ioi]
    rw [inter_eq_right.mpr (Ioi_subset_Ioi (by positivity)), integral_const_mul]
  rw [integral_add hP.integrableOn hH.integrableOn,hHval] at hle
  dsimp only [P] at hle
  rw [integral_add (hG.const_mul _).integrableOn (hG2.const_mul _).integrableOn,
    integral_const_mul,integral_const_mul] at hle
  have htail := gaussian_outer_budget hm ht htm
  dsimp only [G] at hle
  rw [hmom.1,hmom.2] at hle
  apply hle.trans
  calc
    _ ≤ 2*(√(2*π)/2) + (6/t)*(√(2*π)/2) + √(2*π)/t := by
      apply add_le_add _ htail
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) ht0 htm) (by positivity)
    _ = _ := by ring

open MeasureTheory in
/-- LEAF. Class MEDIUM. Part IV pages 406 and 407, Proposition 15.16.
Integrate the normalized real phase on the full vertical line. On the unit
strip the two Gaussian bounds give an error of at most five over the height. -/
theorem vertical_phase_integral {x Y m ℓ t σ : ℝ} (hx : 0 < x) (hY : 0 < Y) (hm : 0 < m)
    (hℓ : 0 < ℓ) (ht : 40 ≤ t) (h0 : 0 ≤ σ) (h1 : σ ≤ 1)
    (hm2 : m^2 = x^2+Y^2) (htm : t ≤ m^2) (htY : t ≤ 2*Y^2)
    (hprod : 4/3*m ≤ x*Y) (hr : x^2 = Y^2-ℓ*Y) (hi : t = x*(2*Y-ℓ)) :
    (∫ y : ℝ, exp (((x^2-y^2)/2+ℓ*y+t*arctan (y/x)) -
      ((x^2-Y^2)/2+ℓ*Y+t*arctan (Y/x))) * (m/√(x^2+y^2))^σ) ≤ √(2*π)*(1+5/t) := by
  let W := fun y : ℝ => (m/√(x^2+y^2))^σ
  let C := fun y : ℝ => exp (-(y-Y)^2/2)*W y
  let D := fun y : ℝ => exp (-y^2/4-Y^2/2)
  let P := fun y : ℝ => (x^2-y^2)/2+ℓ*y+t*arctan (y/x)
  have ht0 : 0 < t := by linarith
  have hmy : Y ≤ m := (sq_le_sq₀ hY.le hm.le).mp (by nlinarith [sq_nonneg x])
  have hx1 : 1 ≤ x := by
    by_contra! h
    nlinarith only [hprod, mul_lt_mul_of_pos_right h hY, hmy,hm]
  have hm1 : 1 ≤ m := by nlinarith [sq_nonneg (m-1)]
  have hW (y : ℝ) : 0 ≤ W y ∧ W y ≤ m := by
    have hden : 1 ≤ √(x^2+y^2) := (le_sqrt (by norm_num) (by positivity)).mpr
      (by nlinarith [sq_nonneg y, sq_nonneg (x-1)])
    constructor
    · dsimp [W]; positivity
    · apply (rpow_le_rpow (by positivity : 0 ≤ m/√(x^2+y^2)) (div_le_self hm.le hden) h0).trans
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hm1 h1
  have hG : Integrable (fun h : ℝ => exp (-h^2/2)) := by
    simpa only [show ∀ h : ℝ, -(1/2:ℝ)*h^2 = -h^2/2 by intro h; ring] using
      integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)
  have hC : Integrable C := by
    have hg : Integrable (fun y : ℝ => exp (-(y-Y)^2/2)) := by
      simpa only [sub_eq_add_neg] using hG.comp_add_right (-Y)
    apply hg.mul_bdd (g := W) (c := m)
    · have hc : Continuous W := by dsimp [W]; fun_prop (disch := (intro z; positivity))
      exact hc.aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun y => by simpa [Real.norm_eq_abs,abs_of_nonneg (hW y).1] using (hW y).2)
  have hD : Integrable D := by
    simp only [D,sub_eq_add_neg,exp_add,show ∀ y : ℝ, -y^2/4 = -(1/4:ℝ)*y^2 by intro y; ring]
    exact (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)).mul_const _
  have hsum : (∫ y : ℝ, exp (P y-P Y)*W y) ≤ ∫ y : ℝ, C y+D y := by
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun y => mul_nonneg (exp_nonneg _) (hW y).1))
      (hC.add hD)
    filter_upwards [] with y
    change exp (P y-P Y)*W y ≤ C y + D y
    by_cases hy : -2*Y ≤ y
    · have hp := saddle_phase_drop hx ht0.le hY hr hi hy
      have hh : P y-P Y ≤ -(y-Y)^2/2 := by dsimp [P]; linarith only [hp]
      exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hh) (hW y).1).trans
        (le_add_of_nonneg_right (exp_nonneg _))
    · have hp := far_phase_drop hx hY hℓ.le ht0.le (le_of_not_ge hy)
      have hsq : m^2 ≤ x^2+y^2 := by
        nlinarith only [hm2,mul_nonneg (show 0 ≤ -y-Y by linarith) (show 0 ≤ -y+Y by linarith)]
      have hW1 : W y ≤ 1 := rpow_le_one (by positivity) ((div_le_one (by positivity)).mpr
        ((le_sqrt hm.le (by positivity)).mpr hsq)) h0
      have hd : exp (P y-P Y)*W y ≤ D y := by
        simpa only [mul_one] using mul_le_mul (exp_le_exp.mpr hp) hW1 (hW y).1 (exp_nonneg _)
      exact hd.trans (le_add_of_nonneg_left (mul_nonneg (exp_nonneg _) (hW y).1))
  have hci : (∫ y, C y) ≤ √(2*π)*(1+4/t) := by
    rw [← integral_add_left_eq_self C Y]
    have he : (fun h => C (Y+h)) = fun h => exp (-h^2/2)*W (Y+h) := by ext h; simp [C]
    rw [he]
    apply paired_gaussian_integral hm ht htm _ (fun h => hW (Y+h))
    intro h hh hc
    simpa only [← sub_eq_add_neg] using paired_vertical_weights hx hm hm2
      (show |h| ≤ m/2 by rwa [abs_of_nonneg hh]) h0 h1
  rw [integral_add hC hD] at hsum
  exact hsum.trans ((add_le_add hci (far_gaussian_budget ht htY)).trans_eq (by ring))

/-- LEAF. Class EASY. Part IV pages 392 and 399, displays 15.24 and 15.43.
The norm of the vertical integrand is the exponential of the real phase
divided by the radius raised to the real part. -/
theorem vertical_integrand_norm (s : ℂ) {x : ℝ} (hx : 0 < x) (ℓ y : ℝ) :
    ‖Complex.exp (((x:ℂ)+y*Complex.I)^2/2-Complex.I*ℓ*(x+y*Complex.I))*
      ((x:ℂ)+y*Complex.I)^(-s)‖ =
    exp ((x^2-y^2)/2+ℓ*y+s.im*arctan (y/x)) / (√(x^2+y^2))^s.re := by
  let z := (x:ℂ)+y*Complex.I
  have hre : z.re = x := by simp [z]
  have him : z.im = y := by simp [z]
  have hrpos : 0 < z.re := hre ▸ hx
  have hnz : z ≠ 0 := fun h => by simpa [h] using hrpos
  have harg : z.arg = arctan (y/x) := by
    have ha := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hrpos)
    rw [← him, ← hre, ← Complex.tan_arg]
    exact (arctan_tan (abs_lt.mp ha).1 (abs_lt.mp ha).2).symm
  have hnorm : ‖z‖ = √(x^2+y^2) := by
    rw [← sqrt_sq (norm_nonneg z),Complex.sq_norm,Complex.normSq_apply,hre,him]
    ring_nf
  have hphase : (z^2/2-Complex.I*ℓ*z).re = (x^2-y^2)/2 + ℓ*y := by
    simp [sq,Complex.mul_re,Complex.mul_im,hre,him]
    <;> ring
  change ‖Complex.exp (z^2/2-Complex.I*ℓ*z)*z^(-s)‖ = _
  rw [norm_mul,Complex.norm_exp,hphase,Complex.norm_cpow_of_ne_zero hnz,
    Complex.neg_re,Complex.neg_im,harg,hnorm,rpow_neg (sqrt_nonneg _),
    mul_neg,exp_neg,div_inv_eq_mul,exp_add ((x^2-y^2)/2+ℓ*y), mul_comm (arctan (y/x)) s.im]
  ring

open MeasureTheory in
/-- LEAF. Class EASY. Part IV pages 406 and 407, Proposition 15.16.
The complex vertical integral is bounded by the saddle amplitude times
the Gaussian mass and the normalized real phase budget. -/
theorem vertical_contour_norm (s : ℂ) {x Y m ℓ : ℝ} (hx : 0 < x) (hY : 0 < Y) (hm : 0 < m)
    (hℓ : 0 < ℓ) (ht : 40 ≤ s.im) (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1)
    (hm2 : m^2 = x^2+Y^2) (htm : s.im ≤ m^2) (htY : s.im ≤ 2*Y^2)
    (hprod : 4/3*m ≤ x*Y) (hr : x^2 = Y^2-ℓ*Y) (hi : s.im = x*(2*Y-ℓ)) :
    ‖∫ y : ℝ, Complex.exp (((x:ℂ)+y*Complex.I)^2/2-Complex.I*ℓ*(x+y*Complex.I))*
      ((x:ℂ)+y*Complex.I)^(-s)‖ ≤
    exp ((x^2-Y^2)/2+ℓ*Y+s.im*arctan (Y/x))/m^s.re * (√(2*π)*(1+5/s.im)) := by
  let P := fun y : ℝ => (x^2-y^2)/2+ℓ*y+s.im*arctan (y/x)
  let K := fun y : ℝ => Complex.exp (((x:ℂ)+y*Complex.I)^2/2-Complex.I*ℓ*(x+y*Complex.I))*
    ((x:ℂ)+y*Complex.I)^(-s)
  let f := fun y : ℝ => exp (P y-P Y)*(m/√(x^2+y^2))^s.re
  have he (y : ℝ) : ‖K y‖ = (exp (P Y)/m^s.re)*f y := by
    rw [show ‖K y‖ = exp (P y)/(√(x^2+y^2))^s.re from vertical_integrand_norm s hx ℓ y]
    dsimp only [f]
    rw [exp_sub, div_rpow hm.le (sqrt_nonneg _)]
    field_simp [ne_of_gt (rpow_pos_of_pos hm s.re)]
  change ‖∫ y, K y‖ ≤ _
  calc
    _ ≤ ∫ y, ‖K y‖ := norm_integral_le_integral_norm _
    _ = (exp (P Y)/m^s.re)* ∫ y, f y := by simp_rw [he]; exact integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (vertical_phase_integral hx hY hm hℓ ht h0 h1 hm2 htm htY hprod hr hi) (by positivity)

/-- LEAF. Class MEDIUM. Part IV pages 408 and 409, Corollary 15.17.
On the closed unit strip a negative twist and positive ordinate give the
printed constant 5.6. At real part zero the sealed raw integral is zero. -/
theorem opposite_mellin_positive (δ : ℝ) (s : ℂ) (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1)
    (hδ : δ < 0) (ht : max (4*π*|δ|) 40 ≤ s.im) :
    ‖SplitGaussian123.gaussianMellin δ s‖ ≤ (1+5.6/s.im)*
      (√(2*π)*s.im^(s.re-1/2)/(max (√s.im) (2*π*|δ|))^s.re)*
        exp (-BookE.E (s.im/(π*δ)^2)*s.im) := by
  have h40 := (le_max_right _ _).trans ht
  have ht0 : 0 < s.im := by linarith
  rcases eq_or_lt_of_le h0 with hz | hs
  · rw [Decomp511a.raw_mellin_zero_re δ s hz.symm,norm_zero]
    positivity
  let ℓ := 2*π*|δ|
  have hℓ : 0 < ℓ := mul_pos (by positivity) (abs_pos.mpr hδ.ne)
  have hd : 2*π*δ = -ℓ := by dsimp [ℓ]; rw [abs_of_neg hδ]; ring
  obtain ⟨x,Y,hx,hY,hr,hi,hphase⟩ := exists_saddle_with_phase hℓ ht0
  let u := (x:ℂ)+Y*Complex.I
  have hux : u.re = x := by simp [u]
  have huy : u.im = Y := by simp [u]
  have hu : u^2 = Complex.I*ℓ*u+Complex.I*s.im := by
    apply Complex.ext <;> simp only [sq,Complex.mul_re,Complex.mul_im,Complex.add_re,
      Complex.add_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,hux,huy]
      <;> nlinarith only [hr,hi]
  have hcut : 2*ℓ ≤ s.im := by dsimp [ℓ]; linarith only [(le_max_left _ _).trans ht]
  obtain ⟨_,htY,hmx,hprod⟩ := saddle_geometry h40 hℓ hcut u (hux ▸ hx) hu
  rw [huy] at htY
  rw [hux,huy] at hprod
  let m := ‖u‖
  have hms : max (√s.im) ℓ ≤ m := hmx
  have hm : 0 < m := (lt_max_of_lt_right hℓ).trans_le hms
  have hm2 : m^2 = x^2+Y^2 := by
    dsimp only [m]
    rw [Complex.sq_norm,Complex.normSq_apply,hux,huy]
    ring
  have htm := (sqrt_le_iff.mp ((le_max_left _ _).trans hms)).2
  let P := (x^2-Y^2)/2+ℓ*Y+s.im*arctan (Y/x)
  let K := fun y : ℝ => Complex.exp (((x:ℂ)+y*Complex.I)^2/2-Complex.I*ℓ*(x+y*Complex.I))*
    ((x:ℂ)+y*Complex.I)^(-s)
  have hc : ‖∫ y, K y‖ ≤ exp P/m^s.re * (√(2*π)*(1+5/s.im)) :=
    vertical_contour_norm s hx hY hm hℓ h40 h0 h1 hm2 htm htY hprod hr hi
  have hid := congrArg norm (vertical_mellin_identity hs hx δ)
  have hz (y : ℝ) : ((x:ℂ)+y*Complex.I)^2/2+Complex.I*(2*π*δ:ℝ)*(x+y*Complex.I) =
      ((x:ℂ)+y*Complex.I)^2/2-Complex.I*ℓ*(x+y*Complex.I) := by rw [hd]; push_cast; ring
  simp_rw [hz] at hid
  have hid' : ‖∫ y, K y‖ * ‖Complex.Gamma s‖ =
      √(2*π)*exp (ℓ^2/2)*‖SplitGaussian123.gaussianMellin δ s‖ := by
    rw [hd] at hid
    simpa only [K,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
      Complex.norm_exp,Complex.ofReal_neg,neg_sq, ← Complex.ofReal_pow, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_div, Complex.ofReal_re] using hid
  have hnorm : ‖SplitGaussian123.gaussianMellin δ s‖ ≤
      ‖Complex.Gamma s‖*exp (P-ℓ^2/2)*((1+5/s.im)/m^s.re) := by
    apply le_of_mul_le_mul_left _ (mul_pos (sqrt_pos.mpr (by positivity : 0 < 2*π)) (exp_pos (ℓ^2/2)))
    rw [← hid']
    calc
      _ ≤ (exp P/m^s.re * (√(2*π)*(1+5/s.im)))*‖Complex.Gamma s‖ :=
        mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ = _ := by rw [exp_sub]; field_simp
  have hrat : 4*s.im/ℓ^2 = s.im/(π*δ)^2 := by dsimp [ℓ]; rw [abs_of_neg hδ]; ring
  rw [hrat] at hphase
  have hphase' : P-ℓ^2/2 = π*s.im/2 + (-BookE.E (s.im/(π*δ)^2)*s.im) := by
    dsimp [P]
    linarith only [hphase]
  rw [hphase',exp_add,← mul_assoc] at hnorm
  apply book_opposite_mellin_positive_of_contour δ s h40 (gamma_strip_upper s h0 (by linarith) h40)
  apply hnorm.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact div_le_div₀ (by positivity) (by gcongr <;> norm_num)
    (rpow_pos_of_pos (lt_max_of_lt_right hℓ) _) (rpow_le_rpow (le_max_right _ _ |>.trans' hℓ.le) hms h0)

/-- LEAF. Class EASY. Part IV pages 404, 407 and 409, Corollary 15.13 and
displays 15.61 and 15.68. At the printed beta the reciprocal factor in
Corollary 15.13 exceeds two. -/
theorem reciprocal_printed_beta_gt_two : (2:ℝ) < 1/0.4899 := by
  norm_num

open Filter Topology Set BookL1523 in
/-- LEAF. Class MEDIUM. Part IV page 381, after Theorem 15.1 and display 15.3.
At a small positive ratio the decay function divided by the ratio tends to
one eighth. -/
theorem book_decay_small_ratio :
    Tendsto (fun r : ℝ => BookE.E r/r) (𝓝[>] 0) (𝓝 (1/8)) := by
  have hF0 : Ft 0 = 0 := by simp [Ft,gt]
  have hf : HasDerivAt Ft (1/2) 0 := by convert hasDerivAt_Ft 0 using 1 <;> (try with_reducible_and_instances rfl) <;> norm_num
  have hg : HasDerivAt Rt 4 0 := by
    convert hasDerivAt_Rt (x := 0) (by norm_num) using 1 <;> (try with_reducible_and_instances rfl) <;> norm_num
  have hq := hf.tendsto_slope_zero_right.div hg.tendsto_slope_zero_right (by norm_num : (4:ℝ) ≠ 0)
  have hlim : Tendsto (fun t : ℝ => Ft t/Rt t) (𝓝[>] 0) (𝓝 (1/8)) := by
    rw [show (1/8:ℝ) = (1/2)/4 by norm_num]
    apply hq.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    simp only [Pi.div_apply,zero_add,hF0,Rt_zero,sub_zero,smul_eq_mul]
    field_simp
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
  intro ε hε
  obtain ⟨d,hd,hnear⟩ := hlim ε hε
  refine ⟨d,hd,?_⟩
  intro r hr hrd
  obtain ⟨t,ht,he⟩ := Rt_surj (show 0 < r from hr)
  obtain ⟨ht0, ht1⟩ := ht
  have htr : t ≤ r := by
    rw [← he,Rt,le_div_iff₀ (sq_pos_of_pos (show 0 < 1-t^2 by nlinarith))]
    have hsq : (1-t^2)^2 ≤ 1 := by
      nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 2-t^2 by nlinarith)]
    nlinarith [mul_le_mul_of_nonneg_left hsq ht0.le, pow_nonneg ht0.le 3]
  rw [← he,E_Rt ht0 ht1]
  apply hnear ht0
  simpa [Real.dist_eq,abs_of_pos ht0,abs_of_pos (show 0 < r from hr)] using
    htr.trans_lt (show r < d by simpa [Real.dist_eq,abs_of_pos (show 0 < r from hr)] using hrd)

open Filter Topology Set in
/-- LEAF. Class EASY. Part IV page 381, small ratio sentence after Theorem 15.1.
The decay function from display 15.2 tends to zero. The quotient by the ratio
has the limit one eighth used in the very next exponent. -/
theorem book_decay_zero_limit :
    Tendsto BookE.E (𝓝[>] 0) (𝓝 0) ∧ ¬ Tendsto BookE.E (𝓝[>] 0) (𝓝 (1/8)) := by
  have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := book_decay_small_ratio.mul hi
  simp only [mul_zero] at h
  have hz : Tendsto BookE.E (𝓝[>] 0) (𝓝 0) := by
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_mul_cancel₀ _ (ne_of_gt (show 0 < r from hr))
  refine ⟨hz,fun hbad => ?_⟩
  have he := tendsto_nhds_unique hz hbad
  norm_num at he

open Filter Topology Set BookL1523 in
/-- LEAF. Class EASY. Part IV page 381, after Theorem 15.1 and display 15.3.
At large positive ratios the decay function tends to pi over four. -/
theorem book_decay_large_ratio : Tendsto BookE.E atTop (𝓝 (π/4)) := by
  have hF : ContinuousAt Ft 1 := (hasDerivAt_Ft 1).continuousAt
  rw [Metric.continuousAt_iff] at hF
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨d,hd,hnear⟩ := hF ε hε
  let b := max (1/2 : ℝ) (1-d/2)
  have hb : b ∈ Ico (0:ℝ) 1 := ⟨(by dsimp [b]; positivity),max_lt (by norm_num) (by linarith)⟩
  filter_upwards [eventually_gt_atTop (Rt b),eventually_gt_atTop (0:ℝ)] with r hRb hr
  obtain ⟨t,ht,he⟩ := Rt_surj hr
  have hbt : b < t := by
    by_contra! hn
    exact hRb.not_ge (he ▸ Rt_strictMono.monotoneOn ⟨ht.1.le,ht.2⟩ hb hn)
  rw [← he,E_Rt ht.1 ht.2]
  have hdist : dist t 1 < d := by
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr ht.2)]
    linarith only [hbt,le_max_right (1/2:ℝ) (1-d/2),hd]
  simpa [Ft,gt,arctan_one] using hnear hdist

open Filter Topology Set in
/-- LEAF. Class EASY. Part IV pages 381 and 417, Theorem 15.1 and Lemma 15.23.
The small ratio limit and the monotonicity of the quotient give a global
linear upper bound on the book decay function. -/
theorem book_decay_le_eighth {r : ℝ} (hr : 0 < r) : BookE.E r ≤ r/8 := by
  have hnear : ∀ᶠ u : ℝ in 𝓝[>] 0, BookE.E r/r ≤ BookE.E u/u := by
    filter_upwards [self_mem_nhdsWithin,
      ((eventually_lt_nhds hr).filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))] with u hu hur
    exact BookL1523.lemma_15_23 hu hr hur.le
  have h := le_of_tendsto_of_tendsto tendsto_const_nhds book_decay_small_ratio hnear
  exact (div_le_iff₀ hr).mp h |>.trans_eq (by ring)

/-- LEAF. Class EASY. Part IV page 381, the first paragraph after the figure.
With the ratio from Theorem 15.1 the equivalent exponent has denominator eight.
The printed denominator two gives a different value at every nonzero height and twist. -/
theorem small_ratio_exponent_normalization {t δ : ℝ} (ht : t ≠ 0) (hδ : δ ≠ 0) :
    -(|t|/(π*δ)^2)*|t|/8 = -(t/(π*δ))^2/8 ∧
    -(|t|/(π*δ)^2)*|t|/8 ≠ -(t/(π*δ))^2/2 := by
  have he : -(|t|/(π*δ)^2)*|t|/8 = -(t/(π*δ))^2/8 := by
    rw [div_pow, ← sq_abs t]
    ring
  refine ⟨he, ?_⟩
  rw [he]
  have hpos := sq_pos_of_ne_zero (div_ne_zero ht (mul_ne_zero pi_ne_zero hδ))
  linarith

/-- LEAF. Class MEDIUM. Part IV page 381, after display 15.5.
For a positive ordinate the zero twist Mellin norm divided by its leading
Stirling term differs from one by at most the inverse squared ordinate. -/
theorem zero_twist_relative_error {σ t : ℝ} (hσ : 0 < σ) (h1 : σ ≤ 1) (ht : 50 ≤ t) :
    |‖SplitGaussian123.gaussianMellin 0 ((σ:ℂ)+t*Complex.I)‖ /
      (√π*t^((σ-1)/2)*exp (-π*t/4)) - 1| ≤ 1/t^2 := by
  let s : ℂ := σ+t*Complex.I
  have hs : s.re = σ := by simp [s]
  have hform := congrArg norm (Gaussian309.mellin_zero_shift s (hs ▸ hσ))
  have hp : ‖(2:ℂ)^(s/2)‖ = (2:ℝ)^(σ/2) := by
    simpa [hs] using Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ)<2) (s/2)
  change ‖SplitGaussian123.gaussianMellin 0 s‖ =
    ‖(1/2:ℂ)*(2:ℂ)^(s/2)*Complex.Gamma (s/2)‖ at hform
  rw [norm_mul,norm_mul,hp] at hform
  norm_num only [norm_div,norm_one,Complex.norm_ofNat] at hform
  let d := (σ-1)/2
  let C := √π*t^d*exp (-π*t/4)
  have ht0 : 0 < t := by linarith
  have hC : 0 < C := by dsimp [C]; positivity
  have hc : (1/2:ℝ)*2^(σ/2)*(√(2*π)*(t/2)^d*exp (-π*t/4)) = C := by
    have he : σ/2=d+1/2 := by dsimp [d]; ring
    rw [he,rpow_add (by norm_num : (0:ℝ)<2),← sqrt_eq_rpow,sqrt_mul (by norm_num),
      div_rpow ht0.le (by norm_num)]
    dsimp only [C]
    field_simp [ne_of_gt (rpow_pos_of_pos (by norm_num : (0:ℝ)<2) d)]
    ring_nf
    simp [sq_sqrt]
  obtain ⟨hl,hu⟩ := LeanLab.RamareSaouter2003.Decomp579c.gamma_relative σ t ⟨hσ.le,h1⟩ ht
  let w := (1/2:ℝ)*2^(σ/2)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have mulG (a : ℝ) : w*(√(2*π)*(t/2)^d*exp (-π*t/4)*a)=C*a := by
    rw [← mul_assoc]; exact congrArg (·*a) hc
  have hl' := mul_le_mul_of_nonneg_left hl hw
  have hu' := mul_le_mul_of_nonneg_left hu hw
  change w*(_*(1-1/t^2)) ≤ w*‖Complex.Gamma (s/2)‖ at hl'
  change w*‖Complex.Gamma (s/2)‖ ≤ w*(_*(1+1/t^2)) at hu'
  rw [mulG,← hform] at hl'
  rw [mulG,← hform] at hu'
  change |‖SplitGaussian123.gaussianMellin 0 s‖/C-1| ≤ _
  rw [abs_le]
  constructor
  · have := (le_div_iff₀ hC).mpr (by linarith only [hl'] :
        (1-1/t^2)*C ≤ ‖SplitGaussian123.gaussianMellin 0 s‖)
    linarith
  · have := (div_le_iff₀ hC).mpr (by linarith only [hu'] :
        ‖SplitGaussian123.gaussianMellin 0 s‖ ≤ (1+1/t^2)*C)
    linarith

open Filter Topology in
/-- LEAF. Class EASY. Part IV page 381, zero twist after display 15.5.
For a fixed positive real part in the unit strip the ratio of the zero
twist Mellin norm to its stated leading term tends to one in both directions. -/
theorem zero_twist_asymptotic {σ : ℝ} (hσ : 0 < σ) (h1 : σ ≤ 1) :
    Tendsto (fun t : ℝ => ‖SplitGaussian123.gaussianMellin 0 ((σ:ℂ)+t*Complex.I)‖ /
      (√π*|t|^((σ-1)/2)*exp (-π*|t|/4))) (comap abs atTop) (𝓝 1) := by
  have htend : Tendsto (abs : ℝ → ℝ) (comap abs atTop) atTop := tendsto_comap
  have hlim : Tendsto (fun t : ℝ => 1/|t|^2) (comap abs atTop) (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero.comp htend).pow 2
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [htend.eventually (eventually_ge_atTop 50),hlim.eventually_lt_const hε] with t ht he
  have hn : ‖SplitGaussian123.gaussianMellin 0 ((σ:ℂ)+t*Complex.I)‖ =
      ‖SplitGaussian123.gaussianMellin 0 ((σ:ℂ)+(|t| : ℝ)*Complex.I)‖ := by
    rcases le_or_gt 0 t with hp | hn
    · rw [abs_of_nonneg hp]
    · let s : ℂ := σ+t*Complex.I
      have hc := congrArg norm (Decomp511b.twisted_mellin_conjugate 0 s)
      have hc' : (starRingEnd ℂ) s = (σ:ℂ)+(-t:ℝ)*Complex.I := by simp [s]
      rw [abs_of_neg hn]
      simpa [s,hc',Complex.norm_conj] using hc
  rw [Real.dist_eq,hn]
  exact (zero_twist_relative_error hσ h1 ht).trans_lt he

open Filter Topology in
/-- LEAF. Class EASY. Part IV page 380, display 15.1, and page 392, display 15.22.
A continuous majorant on a horizontal segment of the open strip also bounds
the continued Mellin norm at the nonzero imaginary endpoint. -/
theorem continued_mellin_boundary (δ t : ℝ) (ht : t ≠ 0) (B : ℝ → ℝ) (hB : ContinuousAt B 0)
    (h : ∀ a : ℝ, 0 < a → a ≤ 1 →
      ‖SplitGaussian123.gaussianMellin δ ((a:ℂ)+t*Complex.I)‖ ≤ B a) :
    ‖MainLemma41Split123.contMellin δ ((t:ℂ)*Complex.I)‖ ≤ B 0 := by
  let z : ℝ → ℂ := fun a => a+t*Complex.I
  have hz : Continuous z := by dsimp [z]; fun_prop
  have hd := Route669.contMellin_differentiableAt δ (z 0)
    (by simp [z]) (by simpa [z] using ht)
  have hL := (hd.continuousAt.comp hz.continuousAt).norm.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have hi : ∀ᶠ a : ℝ in 𝓝[>] 0, ‖MainLemma41Split123.contMellin δ (z a)‖ ≤ B a := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with a ha ha1
    have ha' : 0 < a := ha
    rw [Route669.contMellin_eq_gaussianMellin δ (z a) (by simpa [z] using ha')]
    exact h a ha' ha1.le
  simpa [z] using le_of_tendsto_of_tendsto hL (hB.tendsto.mono_left nhdsWithin_le_nhds) hi

/-- LEAF. Class MEDIUM. Part IV page 380, Theorem 15.1, display 15.1.
The opposite sign estimate holds for the continued Mellin transform on
the closed unit strip, including its value on the imaginary axis. -/
theorem book_opposite_mellin_continued (δ : ℝ) (s : ℂ) (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1)
    (hsgn : δ*s.im < 0) (ht : max (4*π*|δ|) 40 ≤ |s.im|) :
    ‖MainLemma41Split123.contMellin δ s‖ ≤ (1+5.6/|s.im|)*
      (√(2*π)*|s.im|^(s.re-1/2)/(max (√|s.im|) (2*π*|δ|))^s.re)*
      exp (-BookE.E (|s.im|/(π*δ)^2)*|s.im|) := by
  let B := fun a : ℝ => (1+5.6/|s.im|)*
    (√(2*π)*|s.im|^(a-1/2)/(max (√|s.im|) (2*π*|δ|))^a)*
    exp (-BookE.E (|s.im|/(π*δ)^2)*|s.im|)
  have hpos : 0 < |s.im| := by linarith only [(le_max_right _ _).trans ht]
  have hm : 0 < max (√|s.im|) (2*π*|δ|) := (sqrt_pos.mpr hpos).trans_le (le_max_left _ _)
  have hraw (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
      ‖SplitGaussian123.gaussianMellin δ ((a:ℂ)+s.im*Complex.I)‖ ≤ B a := by
    let z : ℂ := a+s.im*Complex.I
    have hr : z.re=a := by simp [z]
    have hi : z.im=s.im := by simp [z]
    rcases lt_or_gt_of_ne (abs_pos.mp hpos) with hn | hp
    · have hd : δ > 0 := by
        by_contra! h
        exact hsgn.not_ge (mul_nonneg_of_nonpos_of_nonpos h hn.le)
      have hh := opposite_mellin_positive (-δ) (starRingEnd ℂ z) (by simpa [hr] using ha.le)
        (by simpa [hr] using ha1) (neg_neg_of_pos hd)
        (by simpa [hi,abs_of_neg hn] using ht)
      have he := congrArg norm (Decomp511b.twisted_mellin_conjugate δ z)
      rw [Complex.norm_conj] at he
      simpa only [← he,hr,hi,Complex.conj_re,Complex.conj_im,abs_neg,abs_of_neg hn,
        mul_neg,neg_sq,B] using hh
    · have hd : δ < 0 := by
        by_contra! h
        exact hsgn.not_ge (mul_nonneg h hp.le)
      have hh := opposite_mellin_positive δ z (hr ▸ ha.le) (hr ▸ ha1) hd
        (by simpa [hi,abs_of_pos hp] using ht)
      simpa only [hr,hi,B,abs_of_pos hp] using hh
  change ‖MainLemma41Split123.contMellin δ s‖ ≤ B s.re
  rcases eq_or_lt_of_le hσ0 with he | hs
  · have hB : ContinuousAt B 0 := by
      dsimp only [B]
      fun_prop (disch := positivity)
    have hz := continued_mellin_boundary δ s.im (abs_pos.mp hpos) B hB hraw
    have hs : s = (s.im:ℂ)*Complex.I := by
      have hz := Complex.re_add_im s
      simpa [← he] using hz.symm
    rw [← he]
    exact (congrArg (fun v => ‖MainLemma41Split123.contMellin δ v‖) hs).le.trans hz
  · rw [Route669.contMellin_eq_gaussianMellin δ s hs]
    change ‖SplitGaussian123.gaussianMellin δ s‖ ≤ B s.re
    simpa only [Complex.re_add_im] using hraw s.re hs hσ1

open Filter Topology in
/-- LEAF. Class MEDIUM. Part IV page 381, after display 15.5.
The continued transform with zero twist has relative error at most the
inverse squared ordinate on the closed unit strip above absolute height fifty. -/
theorem continued_zero_twist_relative_error {σ t : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (ht : 50 ≤ |t|) :
    |‖MainLemma41Split123.contMellin 0 ((σ:ℂ)+t*Complex.I)‖ /
      (√π*|t|^((σ-1)/2)*exp (-π*|t|/4)) - 1| ≤ 1/t^2 := by
  let z := fun a : ℝ => (a:ℂ)+t*Complex.I
  let C := fun a : ℝ => √π*|t|^((a-1)/2)*exp (-π*|t|/4)
  have ht0 : 0 < |t| := by linarith
  have hraw (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
      |‖MainLemma41Split123.contMellin 0 (z a)‖/C a-1| ≤ 1/t^2 := by
    rw [Route669.contMellin_eq_gaussianMellin 0 (z a) (by simpa [z] using ha)]
    have hn : ‖SplitGaussian123.gaussianMellin 0 (z a)‖ =
        ‖SplitGaussian123.gaussianMellin 0 ((a:ℂ)+(|t|:ℝ)*Complex.I)‖ := by
      rcases le_or_gt 0 t with hp | hn
      · rw [abs_of_nonneg hp]
      · have hc := congrArg norm (Decomp511b.twisted_mellin_conjugate 0 (z a))
        have hc' : (starRingEnd ℂ) (z a) = (a:ℂ)+(-t:ℝ)*Complex.I := by simp [z]
        rw [abs_of_neg hn]
        simpa [hc',Complex.norm_conj] using hc
    change |‖SplitGaussian123.gaussianMellin 0 (z a)‖/C a-1| ≤ 1/t^2
    rw [hn]
    simpa only [C,sq_abs] using zero_twist_relative_error ha ha1 ht
  rcases eq_or_lt_of_le h0 with hz | ha
  · subst σ
    have hd := Route669.contMellin_differentiableAt 0 (z 0)
      (by simp [z]) (by simpa [z] using abs_pos.mp ht0)
    have hz : Continuous z := by dsimp [z]; fun_prop
    have hc : ContinuousAt C 0 := by dsimp [C]; fun_prop (disch := positivity)
    have hh : ContinuousAt (fun a : ℝ => |‖MainLemma41Split123.contMellin 0 (z a)‖/C a-1|) 0 :=
      (((hd.continuousAt.comp hz.continuousAt).norm.div hc
        (by dsimp [C]; positivity)).sub continuousAt_const).abs
    have hlim := hh.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with a ha ha1
    exact hraw a ha ha1.le
  · exact hraw σ ha h1

open Filter Topology in
/-- LEAF. Class EASY. Part IV page 381, after display 15.5.
On the entire closed unit strip the continued zero twist Mellin transform
has the printed leading constant, the square root of pi, in both height directions. -/
theorem continued_zero_twist_asymptotic {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    Tendsto (fun t : ℝ => ‖MainLemma41Split123.contMellin 0 ((σ:ℂ)+t*Complex.I)‖ /
      (√π*|t|^((σ-1)/2)*exp (-π*|t|/4))) (comap abs atTop) (𝓝 1) := by
  have htend : Tendsto (abs : ℝ → ℝ) (comap abs atTop) atTop := tendsto_comap
  have hlim : Tendsto (fun t : ℝ => 1/t^2) (comap abs atTop) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => 1/|t|^2) (comap abs atTop) (𝓝 0) := by
      simpa [one_div] using (tendsto_inv_atTop_zero.comp htend).pow 2
    simpa only [sq_abs] using h
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [htend.eventually (eventually_ge_atTop 50),hlim.eventually_lt_const hε] with t ht he
  exact (continued_zero_twist_relative_error h0 h1 ht).trans_lt he

end LeanLab.HelfgottMajor.S16Split820








































