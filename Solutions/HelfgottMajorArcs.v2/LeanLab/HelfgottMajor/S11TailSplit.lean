module

public import LeanLab.HelfgottMajor.Gaussian123Base

/-!
S11 tail unit, split of `SplitGaussian123.tail_mass_of_corollary` in Gaussian123Base.lean.
P0014, Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897v4, Lemma 4.5, page 41,
displays 4.33 to 4.35, with Theorem 3.1, pages 9 and 10, display 3.3, and Lemma 4.3, page 38.

The printed proof pairs a zero rho with 1 - rho in display 4.33. For complex chi that is a zero
of L of s and chi bar, so the pairing is not available, see the QUESTION in Gaussian123Base.
This split replaces the pairing by the one sided smallness of display 3.3: if sgn delta equals
sgn tau, or delta = 0, then the norm of F_delta at sigma + i tau with sigma in [0, 1] and
abs tau at least 2 is at most e^(pi/2) abs tau^(sigma/2) / 2 times
1 + 2 pi^(3/2) abs delta / sqrt abs tau, times e^(- pi abs tau / 4).
So the zeros on that SMALL side carry a negligible mass, and only the zeros of the other half
plane, the LARGE side, carry the main term of display 4.35.

Contents:
* `display_3_3`: Theorem 3.1, display 3.3, at sigma in [0, 1], verbatim.
* the decreasing majorant `smallEnv` of display 3.3 and the small side allowance `smallBound`.
* PROVED `smallEnv_nonneg` and `small_side_pointwise`: on the small side each zero above T
  costs at most its multiplicity times `smallEnv` at its height.

AI wrote this Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor.S11TailSplit
open Real LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.SplitGaussian123

/-- The index type of the sealed sum: zeros in the open strip above height T, both signs,
P0014 page 41, the left side of display 4.33. -/
abbrev TailIdx {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : Type :=
  {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}

/-- The majorant of display 3.3, P0014 page 10, Theorem 3.1, at sigma in [0, 1], with
abs tau^(sigma/2) bounded by abs tau^(1/2) for abs tau at least 1:
e^(pi/2) sqrt t / 2 times (1 + 2 pi^(3/2) abs delta / sqrt t) times e^(- pi t / 4). -/
noncomputable def smallEnv (δ t : ℝ) : ℝ :=
  exp (π / 2) * sqrt t / 2 * (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ| / sqrt t) * exp (-(π / 4) * t)

/-- The small side allowance: display 3.3 summed by Lemma 4.3, page 38, with the boundary term
2 f(T) E(T) kept, E the book error ZeroCount1623.bookError of the one sided count, and a
factor 2 for the two half planes, both small when delta = 0. -/
noncomputable def smallBound (q : ℕ) (δ T : ℝ) : ℝ :=
  2 * ((∫ t in Set.Ioi T, smallEnv δ t * TailIntegral123.countDensity q t) +
    2 * smallEnv δ T * ZeroCount1623.bookError q T)

/-- The large side of the tail, P0014 Theorem 3.1: zeros whose ordinate has sign opposite to
delta, the case sgn(delta) not equal to sgn(tau) of display 3.1. Empty when delta = 0. -/
def largeSide {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ) :
    Set (TailIdx χ T) :=
  {ρ | δ ≠ 0 ∧ δ * ρ.val.im < 0}

/-- Angle choice of display 3.66 at every height at least two. P0014 page 26 chooses alpha
equal to half the arcsine of two over the height; this is `Decomp511b.rotation_angle_choice`
with the height floor lowered from 100 to 2. -/
private theorem angle_choice_low (t : ℝ) (ht : 2 ≤ t) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < π / 4 ∧ cos (2 * θ) = 2 / t ∧ (π / 4 - θ) * t ≤ π / 2 := by
  rcases lt_or_eq_of_le ht with ht' | ht'
  · have htpos : 0 < t := by linarith
    have hx : 0 < 2 / t := div_pos (by norm_num) htpos
    have hx1 : 2 / t < 1 := (div_lt_one htpos).mpr (by linarith)
    have ha0 : 0 < arcsin (2 / t) := arcsin_pos.mpr hx
    have ha1 : arcsin (2 / t) < π / 2 := arcsin_lt_pi_div_two.mpr hx1
    refine ⟨π / 4 - arcsin (2 / t) / 2, by linarith, by linarith, ?_, ?_⟩
    · rw [show 2 * (π / 4 - arcsin (2 / t) / 2) = π / 2 - arcsin (2 / t) by ring,
        cos_pi_div_two_sub, sin_arcsin (by linarith : -1 ≤ 2 / t) hx1.le]
    · have hJ := mul_le_sin ha0.le ha1.le
      rw [sin_arcsin (by linarith : -1 ≤ 2 / t) hx1.le] at hJ
      have hA : arcsin (2 / t) * t ≤ π := by
        calc arcsin (2 / t) * t
            = (π / 2) * ((2 / π * arcsin (2 / t)) * t) := by field_simp
          _ ≤ (π / 2) * 2 :=
              mul_le_mul_of_nonneg_left ((le_div_iff₀ htpos).mp hJ) (by positivity)
          _ = π := by ring
      nlinarith only [hA]
  · subst ht'
    exact ⟨0, le_refl 0, by positivity, by simp, by linarith⟩

/-- The exact contour identity of display 3.66 at height at least two with nonnegative shift.
`Decomp511b.positive_ray_rotation` with the shift allowed to vanish and the height floor
lowered from 100 to the positivity of the height. -/
private theorem ray_identity_low (δ θ : ℝ) (s : ℂ) (hδ : 0 ≤ δ) (hσ : 0 < s.re)
    (him : 0 < s.im) (hθ0 : 0 ≤ θ) (hθ1 : θ < π / 4) :
    gaussianMellin δ s = Complex.exp ((θ : ℂ) * Complex.I * s) *
      (∫ x : ℝ in Set.Ioi 0, Decomp511b.rotatedKernel δ θ s x) := by
  have hcos : 0 < cos (2 * θ) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hphase : 0 ≤ δ * sin θ :=
    mul_nonneg hδ (sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [pi_pos]))
  have hp (x : ℝ) : Ray640.logKernel δ s (x + (θ : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I * s) *
        (exp x • Decomp511b.rotatedKernel δ θ s (exp x)) := by
    simpa only [Decomp511b.rotatedKernel, Complex.real_smul, smul_eq_mul, mul_assoc] using
      Ray640.logarithmic_ray_pullback δ θ x s
  have hreal : MeasureTheory.Integrable (fun x : ℝ => Ray640.logKernel δ s x) := by
    simp_rw [Ray640.logarithmic_real_pullback]
    exact (MeasureTheory.integrable_comp_exp _).mpr
      (Decomp511b.twisted_mellin_integrable δ s hσ)
  have hrotated : MeasureTheory.Integrable
      (fun x : ℝ => Ray640.logKernel δ s (x + (θ : ℂ) * Complex.I)) := by
    simp_rw [hp]
    exact ((MeasureTheory.integrable_comp_exp _).mpr
      (Decomp511b.rotated_ray_majorant δ θ s hσ hcos hphase).1).const_mul _
  have h := Ray640.logarithmic_rotation δ θ s hσ hδ him.le hθ0 hθ1 hreal hrotated
  simp_rw [Ray640.logarithmic_real_pullback, hp] at h
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_comp_exp] at h
  rw [MeasureTheory.integral_comp_exp (fun t : ℝ => (t : ℂ) ^ (s - 1) •
    ((exp (-t ^ 2 / 2) : ℂ) * e (δ * t)))] at h
  simpa only [gaussianMellin, mellin] using h

/-- Display 3.66 with the Gamma factor kept, at every height at least two and nonnegative
shift. This is `Decomp511b.positive_raised_of_rotation` with the height floor lowered. -/
private theorem raised_of_nonneg (δ : ℝ) (hδ : 0 ≤ δ) (s : ℂ) (hσ : 0 < s.re)
    (ht : 2 ≤ s.im) :
    ‖gaussianMellin δ s‖ ≤ exp (π / 2) / 2 * s.im ^ (s.re / 2) * Gamma (s.re / 2) *
      exp (-(π / 4) * s.im) := by
  have htpos : 0 < s.im := by linarith
  obtain ⟨θ, hθ0, hθ1, hc, hcost⟩ := angle_choice_low s.im ht
  have hcos : 0 < cos (2 * θ) := by rw [hc]; positivity
  have hphase : 0 ≤ δ * sin θ :=
    mul_nonneg hδ (sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [pi_pos]))
  have hr := Decomp511b.rotated_ray_majorant δ θ s hσ hcos hphase
  have hi : 1 / (cos (2 * θ) / 2) = s.im := by rw [hc]; field_simp
  have he : exp (-θ * s.im) ≤ exp (π / 2) * exp (-(π / 4) * s.im) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    nlinarith only [hcost]
  rw [ray_identity_low δ θ s hδ hσ htpos hθ0 hθ1]
  rw [norm_mul, Decomp511b.rotated_prefactor_norm]
  calc
    _ ≤ exp (-θ * s.im) *
        ((1 / 2 : ℝ) * (1 / (cos (2 * θ) / 2)) ^ (s.re / 2) * Gamma (s.re / 2)) :=
      mul_le_mul_of_nonneg_left hr.2 (exp_nonneg _)
    _ = exp (-θ * s.im) * ((1 / 2 : ℝ) * s.im ^ (s.re / 2) * Gamma (s.re / 2)) := by rw [hi]
    _ ≤ (exp (π / 2) * exp (-(π / 4) * s.im)) *
        ((1 / 2 : ℝ) * s.im ^ (s.re / 2) * Gamma (s.re / 2)) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by ring

/-- Display 3.66 with the Gamma factor kept, at every height of absolute value at least two,
on the side where the twist has the same sign as the height. This is
`Decomp511b.same_raised_contour` with the height floor lowered from 100 to 2 and the zero
shift case added, by conjugation in the lower half plane. -/
private theorem raised_same_sign (δ : ℝ) (s : ℂ) (hσ : 0 < s.re) (ht : 2 ≤ |s.im|)
    (hsgn : δ = 0 ∨ 0 < δ * s.im) :
    ‖gaussianMellin δ s‖ ≤ exp (π / 2) / 2 * |s.im| ^ (s.re / 2) * Gamma (s.re / 2) *
      exp (-(π / 4) * |s.im|) := by
  by_cases htpos : 0 < s.im
  · have him : 2 ≤ s.im := by rw [← abs_of_pos htpos]; exact ht
    have hd : 0 ≤ δ := by
      rcases hsgn with h | h
      · exact le_of_eq h.symm
      · by_contra hcon
        have hneg' : δ ≤ 0 := (not_le.mp hcon).le
        have := mul_nonpos_of_nonpos_of_nonneg hneg' htpos.le
        linarith
    simpa only [abs_of_pos htpos] using raised_of_nonneg δ hd s hσ him
  · have hneg : s.im < 0 := by
      rcases lt_or_eq_of_le (le_of_not_gt htpos) with h | h
      · exact h
      · exfalso
        rw [h, abs_zero] at ht
        linarith
    have him : 2 ≤ -s.im := by rw [← abs_of_neg hneg]; exact ht
    have hd : 0 ≤ -δ := by
      rcases hsgn with h | h
      · rw [h]; norm_num
      · by_contra hcon
        have hpos : 0 ≤ δ := by linarith [not_le.mp hcon]
        have := mul_nonpos_of_nonneg_of_nonpos hpos hneg.le
        linarith
    have hconj : ‖gaussianMellin δ s‖ = ‖gaussianMellin (-δ) (starRingEnd ℂ s)‖ := by
      simpa using congrArg norm (Decomp511b.twisted_mellin_conjugate δ s)
    have hre : 0 < (starRingEnd ℂ s).re := by simpa using hσ
    have himc : 2 ≤ (starRingEnd ℂ s).im := by simpa using him
    have hb := raised_of_nonneg (-δ) hd (starRingEnd ℂ s) hre himc
    rw [hconj]
    simpa [abs_of_neg hneg] using hb

/-- LEAF: P0014 Theorem 3.1, display 3.3, page 10, for sigma in [0, 1]. HARD.
If sgn(delta) = sgn(tau), or delta = 0, and abs tau >= 2, then
abs F_delta(s) <= C' e^(- pi abs tau / 4) with
C' <= e^(pi/2) abs tau^(sigma/2) / 2 times (1 + 2 pi^(3/2) abs delta / sqrt abs tau).
Here sgn delta = sgn tau with delta nonzero is written 0 < delta tau. At real part 0 the Lean
Mellin integral is not integrable and takes the value 0, which only weakens the claim.
Proof in the paper: section 3, the saddle point analysis, case sgn delta = sgn tau, where
there is no saddle on the positive axis and the contour is rotated. -/
theorem display_3_3 (δ : ℝ) (s : ℂ) (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1) (hτ : 2 ≤ |s.im|)
    (hsgn : δ = 0 ∨ 0 < δ * s.im) :
    ‖gaussianMellin δ s‖ ≤
      exp (π / 2) * |s.im| ^ (s.re / 2) / 2 *
        (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ| / sqrt |s.im|) * exp (-(π / 4) * |s.im|) := by
  by_cases hσ : 0 < s.re
  · have ht0 : 0 < |s.im| := by linarith
    have him2 : (s + 2).im = s.im := by simp
    have hre2 : (s + 2).re = s.re + 2 := by simp
    have him1 : (s + 1).im = s.im := by simp
    have hre1 : (s + 1).re = s.re + 1 := by simp
    have hσ2 : 0 < (s + 2).re := by rw [hre2]; linarith
    have hσ1' : 0 < (s + 1).re := by rw [hre1]; linarith
    have ht2 : 2 ≤ |(s + 2).im| := by rw [him2]; exact hτ
    have ht1 : 2 ≤ |(s + 1).im| := by rw [him1]; exact hτ
    have hs2 : δ = 0 ∨ 0 < δ * (s + 2).im := by rw [him2]; exact hsgn
    have hs1 : δ = 0 ∨ 0 < δ * (s + 1).im := by rw [him1]; exact hsgn
    have hb2 := raised_same_sign δ (s + 2) hσ2 ht2 hs2
    have hb1 := raised_same_sign δ (s + 1) hσ1' ht1 hs1
    have hb2' : ‖gaussianMellin δ (s + 2)‖ ≤
        exp (π / 2) / 2 * |s.im| ^ ((s.re + 2) / 2) * Gamma ((s.re + 2) / 2) *
          exp (-(π / 4) * |s.im|) := by
      rw [him2, hre2] at hb2
      exact hb2
    have hb1' : ‖gaussianMellin δ (s + 1)‖ ≤
        exp (π / 2) / 2 * |s.im| ^ ((s.re + 1) / 2) * Gamma ((s.re + 1) / 2) *
          exp (-(π / 4) * |s.im|) := by
      rw [him1, hre1] at hb1
      exact hb1
    have hnorm : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
    have hrec := Decomp511b.twisted_recurrence_norm δ s hσ
    have hG2 : 0 ≤ Gamma ((s.re + 2) / 2) := (Gamma_pos_of_pos (by linarith)).le
    have hG1 : 0 ≤ Gamma ((s.re + 1) / 2) := (Gamma_pos_of_pos (by linarith)).le
    have hnum : 0 ≤ exp (π / 2) / 2 * |s.im| ^ ((s.re + 2) / 2) * Gamma ((s.re + 2) / 2) *
          exp (-(π / 4) * |s.im|) +
        (2 * π * |δ|) * (exp (π / 2) / 2 * |s.im| ^ ((s.re + 1) / 2) *
          Gamma ((s.re + 1) / 2) * exp (-(π / 4) * |s.im|)) := by positivity
    have hmain := Decomp511a.gamma_recurrence_coefficient s.re |s.im| (2 * π * |δ|)
      hσ0 hσ1 ht0 (by positivity)
    have hpi32 : π ^ ((3 : ℝ) / 2) = π * sqrt π := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, rpow_add pi_pos, rpow_one,
        sqrt_eq_rpow]
    calc
      ‖gaussianMellin δ s‖ ≤
          (‖gaussianMellin δ (s + 2)‖ + (2 * π * |δ|) * ‖gaussianMellin δ (s + 1)‖) /
            ‖s‖ := hrec
      _ ≤ (exp (π / 2) / 2 * |s.im| ^ ((s.re + 2) / 2) * Gamma ((s.re + 2) / 2) *
              exp (-(π / 4) * |s.im|) +
            (2 * π * |δ|) * (exp (π / 2) / 2 * |s.im| ^ ((s.re + 1) / 2) *
              Gamma ((s.re + 1) / 2) * exp (-(π / 4) * |s.im|))) / ‖s‖ :=
        div_le_div_of_nonneg_right
          (add_le_add hb2' (mul_le_mul_of_nonneg_left hb1' (by positivity)))
          (norm_nonneg s)
      _ ≤ (exp (π / 2) / 2 * |s.im| ^ ((s.re + 2) / 2) * Gamma ((s.re + 2) / 2) *
              exp (-(π / 4) * |s.im|) +
            (2 * π * |δ|) * (exp (π / 2) / 2 * |s.im| ^ ((s.re + 1) / 2) *
              Gamma ((s.re + 1) / 2) * exp (-(π / 4) * |s.im|))) / |s.im| :=
        div_le_div_of_nonneg_left hnum ht0 hnorm
      _ = exp (π / 2) / 2 * exp (-(π / 4) * |s.im|) *
            ((|s.im| ^ ((s.re + 2) / 2) * Gamma ((s.re + 2) / 2) +
              2 * π * |δ| * |s.im| ^ ((s.re + 1) / 2) * Gamma ((s.re + 1) / 2)) /
              |s.im|) := by
        field_simp
      _ ≤ exp (π / 2) / 2 * exp (-(π / 4) * |s.im|) *
            (|s.im| ^ (s.re / 2) * (1 + sqrt π * (2 * π * |δ|) / sqrt |s.im|)) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
      _ = exp (π / 2) * |s.im| ^ (s.re / 2) / 2 *
            (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ| / sqrt |s.im|) * exp (-(π / 4) * |s.im|) := by
        rw [hpi32]
        ring
  · have hs0 : s.re = 0 := le_antisymm (le_of_not_gt hσ) hσ0
    rw [Decomp511a.raw_mellin_zero_re δ s hs0, norm_zero]
    positivity

/-- PROVED. The majorant of display 3.3 is nonnegative for t >= 0. -/
theorem smallEnv_nonneg (δ : ℝ) {t : ℝ} (_ht : 0 ≤ t) : 0 ≤ smallEnv δ t := by
  unfold smallEnv
  have h1 : 0 ≤ 1 + 2 * π ^ ((3 : ℝ) / 2) * |δ| / sqrt t := by positivity
  have h2 : 0 ≤ exp (π / 2) * sqrt t / 2 := by positivity
  exact mul_nonneg (mul_nonneg h2 h1) (exp_pos _).le

/-- PROVED from the LEAF `display_3_3`: on the small side, the multiplicity weighted Mellin norm
of a zero above height T is at most its multiplicity times `smallEnv` at its height,
using abs tau^(sigma/2) <= abs tau^(1/2) for abs tau >= 1 and sigma <= 1. -/
theorem small_side_pointwise {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) (ρ : TailIdx χ T)
    (hρ : ρ ∈ (largeSide χ δ T)ᶜ) :
    mellinMassTerm χ δ ρ.val ≤ (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im| := by
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have him : T < |ρ.val.im| := ρ.property.2.2.2
  have h2 : (2 : ℝ) ≤ |ρ.val.im| := by linarith
  have hsgn : δ = 0 ∨ 0 < δ * ρ.val.im := by
    simp only [largeSide, Set.mem_compl_iff, Set.mem_setOf_eq, not_and, not_lt] at hρ
    by_cases hδ : δ = 0
    · exact Or.inl hδ
    · right
      have hle := hρ hδ
      have hne : ρ.val.im ≠ 0 := by
        intro h; rw [h, abs_zero] at him; linarith
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exact absurd h.symm (mul_ne_zero hδ hne)
  have hF := display_3_3 δ ρ.val ρ.property.2.1.le ρ.property.2.2.1.le h2 hsgn
  have hpow : |ρ.val.im| ^ (ρ.val.re / 2) ≤ sqrt |ρ.val.im| := by
    rw [sqrt_eq_rpow]
    apply rpow_le_rpow_of_exponent_le (by linarith)
    linarith [ρ.property.2.2.1]
  have hF' : ‖gaussianMellin δ ρ.val‖ ≤ smallEnv δ |ρ.val.im| := by
    refine hF.trans ?_
    unfold smallEnv
    have h1 : 0 ≤ 1 + 2 * π ^ ((3 : ℝ) / 2) * |δ| / sqrt |ρ.val.im| := by positivity
    have he := (exp_pos (-(π / 4) * |ρ.val.im|)).le
    have hc : 0 ≤ exp (π / 2) / 2 := by positivity
    have := mul_le_mul_of_nonneg_left hpow hc
    calc exp (π / 2) * |ρ.val.im| ^ (ρ.val.re / 2) / 2 *
          (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ| / sqrt |ρ.val.im|) * exp (-(π / 4) * |ρ.val.im|)
        = (exp (π / 2) / 2 * |ρ.val.im| ^ (ρ.val.re / 2)) *
          (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ| / sqrt |ρ.val.im|) * exp (-(π / 4) * |ρ.val.im|) := by
          ring
      _ ≤ (exp (π / 2) / 2 * sqrt |ρ.val.im|) *
          (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ| / sqrt |ρ.val.im|) * exp (-(π / 4) * |ρ.val.im|) := by
          gcongr
      _ = _ := by ring
  unfold mellinMassTerm
  exact mul_le_mul_of_nonneg_left hF' (Nat.cast_nonneg _)

end LeanLab.HelfgottMajor.S11TailSplit

