module

public import LeanLab.HelfgottMajor.S16LargeCount

/-!
S16 large side unit, step CLOUD-S16-large-envmono, built on branch large-closed-p9. Split of the
MEDIUM LEAF `S16LargeCount.bookEnv_antitone`: the function phi of book Part IV draft of
2020-04-01, Lemma 16.14, display 16.34, page 437, decreases for t >= T >= max(4 pi abs delta, 40),
the last claim of the lemma, proof on pages 438 and 439.

* LEAF `rE_mono`, MEDIUM: r E(r) is nondecreasing on r > 0, the content of "E is increasing"
  that the book uses on the range where the min is 1.
* LEAF `sqrt_exp_antitone_low`, MEDIUM: sqrt t e^(- E(r) t) decreases on
  4 pi abs delta <= t <= (2 pi delta)^2, the range where the min is sqrt t / (2 pi abs delta).
* PROVED `exp_E_antitone`: e^(- E(r) t) decreases in t > 0, from `rE_mono`.
* PROVED `bookEnv_antitone_S16`, the exact statement of the LEAF, rfl check, from the two
  LEAFs by the three cases of the book: both points above (2 pi delta)^2, both below, or one on
  each side, chained through (2 pi delta)^2; the factor 1 + 5.6/t decreases.

AI wrote this Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor.S16EnvMono
open Real
open LeanLab.HelfgottMajor.S16LargeSide

/-! ### Private helpers, transplanted from the closed form of the same lemmas in
`S16LargeCount` (that file cannot be imported back here): the five ingredients of the two LEAFs. -/

/-- PROVED. Derivative of H_c(x) = ((x - c) sin x - cos x) / cos^2 x. -/
private theorem H_hasDeriv_aux (c : ℝ) {x : ℝ} (hc : 0 < cos x) :
    HasDerivAt (fun y : ℝ => ((y - c) * sin y - cos y) / cos y ^ 2)
      (((1 * sin x + (x - c) * cos x - -sin x) * cos x ^ 2 -
      ((x - c) * sin x - cos x) * (2 * cos x ^ (2 - 1) * -sin x)) / (cos x ^ 2) ^ 2) x :=
  (((((hasDerivAt_id x).sub_const c).mul (hasDerivAt_sin x)).sub (hasDerivAt_cos x)).div
    ((hasDerivAt_cos x).pow 2) (by positivity))

/-- PROVED. H_c is nondecreasing on [c, pi/2): its derivative is
(x - c) cos x (cos^2 x + 2 sin^2 x) / cos^4 x. -/
private theorem H_mono_aux (c : ℝ) (hc0 : 0 ≤ c) :
    MonotoneOn (fun y : ℝ => ((y - c) * sin y - cos y) / cos y ^ 2) (Set.Ico c (π / 2)) := by
  have hcos : ∀ x ∈ Set.Ico c (π / 2), 0 < cos x := fun x hx =>
    cos_pos_of_mem_Ioo ⟨by have := pi_pos; linarith [hx.1], hx.2⟩
  apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
  · intro x hx
    exact (H_hasDeriv_aux c (hcos x hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    exact (H_hasDeriv_aux c (hcos x ⟨hx.1.le, hx.2⟩)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    have hc := hcos x ⟨hx.1.le, hx.2⟩
    rw [(H_hasDeriv_aux c hc).deriv]
    apply div_nonneg _ (by positivity)
    have h1 : (1 * sin x + (x - c) * cos x - -sin x) * cos x ^ 2 -
        ((x - c) * sin x - cos x) * (2 * cos x ^ (2 - 1) * -sin x) =
        (x - c) * cos x * (cos x ^ 2 + 2 * sin x ^ 2) := by
      norm_num
      ring
    rw [h1]
    have := hx.1
    have h2 : 0 ≤ x - c := by linarith
    positivity

/-- PROVED. Angle form: with x = arccos(1/upsilon(r)), cos x > 0,
r = 2 sin x / cos^2 x and r E(r) = (x sin x - cos x) / cos^2 x + 1. -/
private theorem ang_aux {r : ℝ} (hr : 0 < r) :
    0 < cos (arccos (1 / BookE.ups r)) ∧
    r = 2 * sin (arccos (1 / BookE.ups r)) / cos (arccos (1 / BookE.ups r)) ^ 2 ∧
    r * BookE.E r = (arccos (1 / BookE.ups r) * sin (arccos (1 / BookE.ups r)) -
      cos (arccos (1 / BookE.ups r))) / cos (arccos (1 / BookE.ups r)) ^ 2 + 1 := by
  have hu : 1 < BookE.ups r := by
    unfold BookE.ups
    have hw : 1 < √(1 + r ^ 2) := by
      rw [lt_sqrt (by norm_num)]
      nlinarith
    rw [lt_sqrt (by norm_num)]
    linarith
  have hE : BookE.E r = arccos (1 / BookE.ups r) / 2 - (BookE.ups r - 1) / r := rfl
  have hw0 : (0 : ℝ) ≤ √(1 + r ^ 2) := sqrt_nonneg _
  have hw2 : √(1 + r ^ 2) ^ 2 = 1 + r ^ 2 := sq_sqrt (by positivity)
  have hu2 : BookE.ups r ^ 2 = (1 + √(1 + r ^ 2)) / 2 := by
    unfold BookE.ups
    exact sq_sqrt (by positivity)
  generalize BookE.ups r = u at *
  generalize √(1 + r ^ 2) = w at *
  have hu0 : 0 < u := by linarith
  have hinv1 : 1 / u ≤ 1 := by rw [div_le_one hu0]; exact hu.le
  have hinv0 : 0 < 1 / u := by positivity
  have hcos : cos (arccos (1 / u)) = 1 / u := Real.cos_arccos (by linarith) hinv1
  have hsin : sin (arccos (1 / u)) = √(1 - (1 / u) ^ 2) := Real.sin_arccos _
  have hpos : 0 ≤ 1 - (1 / u) ^ 2 := by
    have : (1 / u) ^ 2 ≤ 1 := by nlinarith
    linarith
  have hs2 : √(1 - (1 / u) ^ 2) ^ 2 = 1 - (1 / u) ^ 2 := sq_sqrt hpos
  have hs0 : 0 ≤ √(1 - (1 / u) ^ 2) := sqrt_nonneg _
  rw [hE, hcos, hsin]
  generalize arccos (1 / u) = θ at *
  generalize √(1 - (1 / u) ^ 2) = σ at *
  have hw : w = 2 * u ^ 2 - 1 := by linarith
  have hrus : r = 2 * σ * u ^ 2 := by
    have h1 : r ^ 2 = (2 * σ * u ^ 2) ^ 2 := by
      have h3 : r ^ 2 = w ^ 2 - 1 := by linarith
      rw [h3, hw]
      have h4 : (2 * σ * u ^ 2) ^ 2 = 4 * u ^ 4 * σ ^ 2 := by ring
      rw [h4, hs2]
      field_simp
      ring
    exact (sq_eq_sq₀ hr.le (by positivity)).mp h1
  refine ⟨hinv0, ?_, ?_⟩
  · rw [hrus]; field_simp
  · rw [hrus]
    have hσ : 0 < σ := by
      rcases hs0.lt_or_eq with h | h
      · exact h
      · rw [← h] at hrus; simp at hrus; linarith
    field_simp
    ring

/-- PROVED. Book Part IV, Lemma 16.14, proof, page 438: g(t) = E(r) t has
g'(t) = arccos(1/upsilon(r))/2, nondecreasing; in integrated form, r E(r) lies above its
tangent line at r1, for r1 <= r2. -/
private theorem rE_tangent_aux {r1 r2 : ℝ} (h1 : 0 < r1) (h : r1 ≤ r2) :
    arccos (1 / BookE.ups r1) / 2 * (r2 - r1) ≤ r2 * BookE.E r2 - r1 * BookE.E r1 := by
  have h2 : 0 < r2 := lt_of_lt_of_le h1 h
  obtain ⟨c1, e1, f1⟩ := ang_aux h1
  obtain ⟨c2, e2, f2⟩ := ang_aux h2
  have hups : BookE.ups r1 ≤ BookE.ups r2 := by
    unfold BookE.ups
    have h2 : r1 ^ 2 ≤ r2 ^ 2 := pow_le_pow_left₀ h1.le h 2
    apply sqrt_le_sqrt
    have h3 : √(1 + r1 ^ 2) ≤ √(1 + r2 ^ 2) := sqrt_le_sqrt (by linarith)
    linarith
  have hu1 : 0 < BookE.ups r1 := by
    unfold BookE.ups
    apply sqrt_pos.mpr
    have := sqrt_nonneg (1 + r1 ^ 2)
    linarith
  have hx : arccos (1 / BookE.ups r1) ≤ arccos (1 / BookE.ups r2) :=
    Real.arccos_le_arccos (one_div_le_one_div_of_le hu1 hups)
  have hx2 : arccos (1 / BookE.ups r2) < π / 2 := by
    by_contra hcon
    have hge : π / 2 ≤ arccos (1 / BookE.ups r2) := not_lt.mp hcon
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hge
      (by have := Real.arccos_le_pi (1 / BookE.ups r2); linarith [pi_pos])
    linarith
  have hx0 : 0 ≤ arccos (1 / BookE.ups r1) := arccos_nonneg _
  have hm := H_mono_aux (arccos (1 / BookE.ups r1)) hx0
    (⟨le_refl _, lt_of_le_of_lt hx hx2⟩) (⟨hx, hx2⟩) hx
  simp only at hm
  rw [f1, f2]
  generalize arccos (1 / BookE.ups r1) = x1 at *
  generalize arccos (1 / BookE.ups r2) = x2 at *
  rw [e1, e2]
  have k1 : ((x1 - x1) * sin x1 - cos x1) / cos x1 ^ 2 =
      (x1 * sin x1 - cos x1) / cos x1 ^ 2 - x1 / 2 * (2 * sin x1 / cos x1 ^ 2) := by
    field_simp; ring
  have k2 : ((x2 - x1) * sin x2 - cos x2) / cos x2 ^ 2 =
      (x2 * sin x2 - cos x2) / cos x2 ^ 2 - x1 / 2 * (2 * sin x2 / cos x2 ^ 2) := by
    field_simp; ring
  rw [k1, k2] at hm
  linarith

/-- PROVED. Book Part IV, Lemma 16.14, proof, page 438, the lower bound for g'(t) on r <= 4 in
the weaker form that suffices: arccos(1/upsilon(r)) >= r/16. -/
private theorem arccos_ups_lower_aux {r : ℝ} (h0 : 0 < r) (h4 : r ≤ 4) :
    r / 16 ≤ arccos (1 / BookE.ups r) := by
  have hw0 : (0 : ℝ) ≤ √(1 + r ^ 2) := sqrt_nonneg _
  have hw2 : √(1 + r ^ 2) ^ 2 = 1 + r ^ 2 := sq_sqrt (by positivity)
  have hu2 : BookE.ups r ^ 2 = (1 + √(1 + r ^ 2)) / 2 := by
    unfold BookE.ups
    exact sq_sqrt (by positivity)
  generalize BookE.ups r = u at *
  generalize √(1 + r ^ 2) = w at *
  have hw1 : 1 ≤ w := by nlinarith
  have hw5 : w ≤ 5 := by nlinarith
  have hU1 : 1 ≤ u ^ 2 := by linarith
  have hU3 : u ^ 2 ≤ 3 := by linarith
  have hr2 : r ^ 2 = 4 * u ^ 2 * (u ^ 2 - 1) := by
    have : w = 2 * u ^ 2 - 1 := by linarith
    rw [this] at hw2
    nlinarith
  refine le_trans ?_ (Real.sin_le (arccos_nonneg _))
  rw [Real.sin_arccos, Real.le_sqrt' (by positivity), div_pow, div_pow, one_pow, hr2]
  generalize u ^ 2 = U at *
  have hU0 : 0 < U := by linarith
  have h1 : 1 - 1 / U = (U - 1) / U := by field_simp
  rw [h1, div_le_div_iff₀ (by norm_num) hU0]
  nlinarith [mul_nonneg (sub_nonneg.mpr hU1) (by nlinarith : (0:ℝ) ≤ 256 - 4 * U ^ 2)]

/-- LEAF: book Part IV, Lemma 16.14, proof, page 438, "E is increasing", in the form used:
r E(r) is nondecreasing on r > 0, E of display 15.2. MEDIUM.
Route: r E(r) = r arccos(1/upsilon(r))/2 - (upsilon(r) - 1) has derivative
arccos(1/upsilon(r))/2 >= 0; checked with mpmath at r = 0.01, 0.5, 2, 4, 50 to 12 digits.
A monotone E that is nonnegative gives the same; this form needs only one derivative. -/
theorem rE_mono {r1 r2 : ℝ} (h1 : 0 < r1) (h : r1 ≤ r2) :
    r1 * BookE.E r1 ≤ r2 * BookE.E r2 := by
  have ht := rE_tangent_aux h1 h
  have ha : 0 ≤ arccos (1 / BookE.ups r1) / 2 :=
    div_nonneg (arccos_nonneg _) (by norm_num)
  have hm : 0 ≤ arccos (1 / BookE.ups r1) / 2 * (r2 - r1) := mul_nonneg ha (by linarith)
  linarith

/-- LEAF: book Part IV, Lemma 16.14, proof, pages 438 and 439: for
4 pi abs delta <= a <= b <= (2 pi delta)^2, sqrt t e^(- E(r) t) with r = t / (pi delta)^2 is
no larger at b than at a. MEDIUM.
Route in the book: (log(sqrt t e^(- E(r) t)))' = 1/(2t) - g'(t) with
g'(t) t >= 0.11198 t^2 / (pi delta)^2 > 1/2, `BookL1614.decreasing_step`, where
g(t) = E(r) t and g'(t) = arccos(1/upsilon(r))/2 by the derivative of `rE_mono`.
Numerics: no failure on 20000 random triples, delta from 0.3 to 10^6. -/
theorem sqrt_exp_antitone_low (δ : ℝ) (hδ : δ ≠ 0) {a b : ℝ} (ha : 4 * π * |δ| ≤ a)
    (hab : a ≤ b) (hb : b ≤ (2 * π * |δ|) ^ 2) :
    √b * exp (-BookE.E (b / (π * δ) ^ 2) * b) ≤ √a * exp (-BookE.E (a / (π * δ) ^ 2) * a) := by
  have hd0 : 0 < |δ| := abs_pos.mpr hδ
  have hpi := pi_pos
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hp : 0 < (π * δ) ^ 2 := by positivity
  have hb4 : b ≤ 4 * (π * δ) ^ 2 := by
    have : (2 * π * |δ|) ^ 2 = 4 * (π * δ) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
    linarith
  have ha16 : 16 * (π * δ) ^ 2 ≤ a ^ 2 := by
    have h1 : (4 * π * |δ|) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) ha 2
    have : (4 * π * |δ|) ^ 2 = 16 * (π * δ) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
    linarith
  set p : ℝ := (π * δ) ^ 2 with hp_def
  have hr1 : 0 < a / p := div_pos ha0 hp
  have hr4 : a / p ≤ 4 := by
    rw [div_le_iff₀ hp]; linarith
  have hA := rE_tangent_aux hr1 (div_le_div_of_nonneg_right hab hp.le)
  have hB := arccos_ups_lower_aux hr1 hr4
  set x : ℝ := arccos (1 / BookE.ups (a / p)) with hx_def
  have hx : 1 / a ≤ x := by
    refine le_trans ?_ hB
    rw [div_div, div_le_div_iff₀ ha0 (by positivity)]
    nlinarith
  have h1 : BookE.E (a / p) * a = (a / p * BookE.E (a / p)) * p := by field_simp
  have h2 : BookE.E (b / p) * b = (b / p * BookE.E (b / p)) * p := by field_simp
  have h3 : x / 2 * (b - a) ≤ BookE.E (b / p) * b - BookE.E (a / p) * a := by
    have := mul_le_mul_of_nonneg_right hA hp.le
    have h4 : x / 2 * (b / p - a / p) * p = x / 2 * (b - a) := by field_simp
    rw [h1, h2]
    linarith
  have h5 : (b / a - 1) / 2 ≤ x / 2 * (b - a) := by
    have h6 : (b / a - 1) / 2 = 1 / a / 2 * (b - a) := by field_simp
    rw [h6]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hsb : √b ≤ √a * exp ((b / a - 1) / 2) := by
    rw [Real.exp_half, ← Real.sqrt_mul ha0.le]
    apply Real.sqrt_le_sqrt
    have h7 := Real.add_one_le_exp (b / a - 1)
    have h8 : b = a * (b / a) := by field_simp
    calc b = a * (b / a) := h8
      _ ≤ a * exp (b / a - 1) := mul_le_mul_of_nonneg_left (by linarith) ha0.le
  calc √b * exp (-BookE.E (b / p) * b)
      ≤ √a * exp ((b / a - 1) / 2) * exp (-BookE.E (b / p) * b) :=
        mul_le_mul_of_nonneg_right hsb (exp_pos _).le
    _ = √a * exp ((b / a - 1) / 2 + -BookE.E (b / p) * b) := by rw [mul_assoc, ← exp_add]
    _ ≤ √a * exp (-BookE.E (a / p) * a) := by
        apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
        apply exp_le_exp.mpr
        linarith

/-- PROVED from the LEAF `rE_mono`. For p > 0 the factor e^(- E(t/p) t) decreases in t > 0. -/
theorem exp_E_antitone {p a b : ℝ} (hp : 0 < p) (ha : 0 < a) (hab : a ≤ b) :
    exp (-BookE.E (b / p) * b) ≤ exp (-BookE.E (a / p) * a) := by
  have h := rE_mono (div_pos ha hp) (div_le_div_of_nonneg_right hab hp.le)
  have h1 : BookE.E (a / p) * a = (a / p * BookE.E (a / p)) * p := by field_simp
  have h2 : BookE.E (b / p) * b = (b / p * BookE.E (b / p)) * p := by field_simp
  have h3 := mul_le_mul_of_nonneg_right h hp.le
  apply exp_le_exp.mpr
  linarith

/-- PROVED from the LEAFs `rE_mono` and `sqrt_exp_antitone_low`. The exact statement of the
MEDIUM LEAF `S16LargeCount.bookEnv_antitone`: book Part IV, Lemma 16.14, page 437, last claim. -/
theorem bookEnv_antitone_S16 (δ T : ℝ) (hδ : δ ≠ 0) (hT : max (4 * π * |δ|) 40 ≤ T) :
    AntitoneOn (bookEnv δ) (Set.Ici T) := by
  intro a ha b hb hab
  have haT : T ≤ a := ha
  have hT40 : (40 : ℝ) ≤ T := (le_max_right _ _).trans hT
  have hTδ : 4 * π * |δ| ≤ T := (le_max_left _ _).trans hT
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hd0 : 0 < |δ| := abs_pos.mpr hδ
  have hd : 0 < 2 * π * |δ| := by have := pi_pos; positivity
  have hp : 0 < (π * δ) ^ 2 := by have := pi_pos; positivity
  set d : ℝ := 2 * π * |δ| with hd_def
  have hk := exp_E_antitone hp ha0 hab
  have hka : 0 < exp (-BookE.E (a / (π * δ) ^ 2) * a) := exp_pos _
  have hkb : 0 < exp (-BookE.E (b / (π * δ) ^ 2) * b) := exp_pos _
  have hmb1 : min 1 (√b / d) ≤ 1 := min_le_left _ _
  have hmb0 : 0 ≤ min 1 (√b / d) := le_min zero_le_one (by positivity)
  have hcore : min 1 (√b / d) * exp (-BookE.E (b / (π * δ) ^ 2) * b) ≤
      min 1 (√a / d) * exp (-BookE.E (a / (π * δ) ^ 2) * a) := by
    rcases le_or_gt (d ^ 2) a with hcase | hcase
    · have hma : min 1 (√a / d) = 1 := by
        apply min_eq_left
        rw [le_div_iff₀ hd, one_mul]
        exact Real.le_sqrt_of_sq_le hcase
      rw [hma, one_mul]
      calc min 1 (√b / d) * exp (-BookE.E (b / (π * δ) ^ 2) * b)
          ≤ 1 * exp (-BookE.E (b / (π * δ) ^ 2) * b) :=
            mul_le_mul_of_nonneg_right hmb1 hkb.le
        _ ≤ exp (-BookE.E (a / (π * δ) ^ 2) * a) := by rw [one_mul]; exact hk
    · have hma : min 1 (√a / d) = √a / d := by
        apply min_eq_right
        rw [div_le_one hd]
        exact Real.sqrt_le_iff.mpr ⟨hd.le, hcase.le⟩
      rw [hma]
      rcases le_or_gt b (d ^ 2) with hcb | hcb
      · have hB := sqrt_exp_antitone_low δ hδ (hTδ.trans haT) hab hcb
        calc min 1 (√b / d) * exp (-BookE.E (b / (π * δ) ^ 2) * b)
            ≤ √b / d * exp (-BookE.E (b / (π * δ) ^ 2) * b) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hkb.le
          _ = (√b * exp (-BookE.E (b / (π * δ) ^ 2) * b)) / d := by ring
          _ ≤ (√a * exp (-BookE.E (a / (π * δ) ^ 2) * a)) / d :=
              div_le_div_of_nonneg_right hB hd.le
          _ = √a / d * exp (-BookE.E (a / (π * δ) ^ 2) * a) := by ring
      · have hB := sqrt_exp_antitone_low δ hδ (hTδ.trans haT) hcase.le (le_refl (d ^ 2))
        have hk2 := exp_E_antitone hp (by positivity : 0 < d ^ 2) hcb.le
        have hsq : √(d ^ 2) = d := Real.sqrt_sq hd.le
        rw [hsq] at hB
        calc min 1 (√b / d) * exp (-BookE.E (b / (π * δ) ^ 2) * b)
            ≤ 1 * exp (-BookE.E (b / (π * δ) ^ 2) * b) :=
              mul_le_mul_of_nonneg_right hmb1 hkb.le
          _ ≤ exp (-BookE.E (d ^ 2 / (π * δ) ^ 2) * d ^ 2) := by rw [one_mul]; exact hk2
          _ = (d * exp (-BookE.E (d ^ 2 / (π * δ) ^ 2) * d ^ 2)) / d := by field_simp
          _ ≤ (√a * exp (-BookE.E (a / (π * δ) ^ 2) * a)) / d :=
              div_le_div_of_nonneg_right hB hd.le
          _ = √a / d * exp (-BookE.E (a / (π * δ) ^ 2) * a) := by ring
  have h56 : 1 + 5.6 / b ≤ 1 + 5.6 / a := by
    have : (5.6 : ℝ) / b ≤ 5.6 / a := div_le_div_of_nonneg_left (by norm_num) ha0 hab
    linarith
  have h56b : 0 ≤ 1 + 5.6 / b := by positivity
  have hs0 : 0 ≤ √(2 * π) := sqrt_nonneg _
  have hma0 : 0 ≤ min 1 (√a / d) := le_min zero_le_one (by positivity)
  show bookEnv δ b ≤ bookEnv δ a
  unfold bookEnv
  calc (1 + 5.6 / b) * (√(2 * π) * min 1 (√b / d)) * exp (-BookE.E (b / (π * δ) ^ 2) * b)
      = (1 + 5.6 / b) * (√(2 * π) * (min 1 (√b / d) * exp (-BookE.E (b / (π * δ) ^ 2) * b))) := by
        ring
    _ ≤ (1 + 5.6 / a) * (√(2 * π) * (min 1 (√a / d) * exp (-BookE.E (a / (π * δ) ^ 2) * a))) :=
        mul_le_mul h56 (mul_le_mul_of_nonneg_left hcore hs0)
          (mul_nonneg hs0 (mul_nonneg hmb0 hkb.le)) (by positivity)
    _ = (1 + 5.6 / a) * (√(2 * π) * min 1 (√a / d)) * exp (-BookE.E (a / (π * δ) ^ 2) * a) := by
        ring

/-- Match check: the assembly has exactly the type of the MEDIUM LEAF it splits. -/
example : type_of% @S16LargeCount.bookEnv_antitone =
    type_of% @bookEnv_antitone_S16 := rfl

end LeanLab.HelfgottMajor.S16EnvMono

