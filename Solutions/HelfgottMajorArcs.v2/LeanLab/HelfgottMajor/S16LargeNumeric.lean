module

public import LeanLab.HelfgottMajor.S16SmallBound

/-!
S16 large side unit, fourth pass, built on S16SmallBound, branch large-small-p6. Closed form
bounds for the numeric step of P0014 Lemma 4.5, page 41, after display 4.35, with the function
phi = `S16LargeSide.bookEnv` of the book, display 16.34. The integrals are replaced by closed
forms in q, delta and T:

* LEAF `bookEnv_integral_le`, HARD: the integral of phi against the zero density is at most
  phi(T) (L / (2 pi R) + 1 / (4 T R1)), L = log(q T / 2 pi), by book Lemma 16.12, page 436,
  as applied on pages 437 to 439, with R = `rateMain` and R1 = `rateInv`.
* PROVED `expTail_lower`: the exponential tail integral is at least
  e^(-0.1598 T) L / (2 pi 0.1598).
* LEAF `gaussTail_lower`, MEDIUM: the Gaussian tail integral is at least
  e^(-a T^2) L / (2 pi) times (1 - 1/(2 a T^2)) / (2 a T), a = 0.1065 / (pi delta)^2.
* the small side allowance is at most 10^(-6) expTail, the PROVED
  `S16SmallBound.smallBound_le_expTail`.

QUESTION on the book, page 438: the display for R = g'(T) - f2'(T)/f2(T) subtracts 1/(2T) when
T is above (2 pi delta)^2 and nothing below it. The factor min(1, sqrt t / (2 pi abs delta)) of
f2 has logarithmic derivative 1/(2t) BELOW (2 pi delta)^2 and 0 above, so the two cases are
swapped. `rateMain` and `rateInv` use the corrected cases. The printed constants of displays
16.35 and 16.36 are not used here.

AI wrote this Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor.S16LargeNumeric
open Real MeasureTheory LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.S11TailSplit LeanLab.HelfgottMajor.S16LargeSide

/-- The rate R1 = g'(T) - f2'(T)/f2(T) of book Lemma 16.12, page 436, for the second integral
of Lemma 16.14, page 439, f2 = min(1, sqrt t / (2 pi abs delta)), g = E(r) t:
g'(T) = (1/2) arccos(1 / upsilon(r)), r = T / (pi delta)^2, by book Lemma 15.21, and
f2'/f2 = 1/(2T) for T below (2 pi delta)^2, 0 above. Cases as corrected in the header. -/
noncomputable def rateInv (δ T : ℝ) : ℝ :=
  arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2 - if T < (2 * π * δ) ^ 2 then 1 / (2 * T) else 0

/-- The rate R = g'(T) - f2'(T)/f2(T) of book Lemma 16.12 for the first integral of Lemma 16.14,
page 438, at c = 0, f2 = min(1, sqrt t / (2 pi abs delta)) log(q t / 2 pi): `rateInv` minus
1 / (T log(q T / 2 pi)). -/
noncomputable def rateMain (q δ T : ℝ) : ℝ :=
  rateInv δ T - 1 / (T * log (q * T / (2 * π)))

-- BEGIN TRANSPLANTED HELPERS (from LeanLab/HelfgottMajor/S16LargeSide.lean on branch
-- omos/HelfgottMajor-S16LargeSide-b, commit 6965895e26, where they are private and hence cannot be
-- imported; copied verbatim here. They are the analytic core of book Lemmas 16.12 and 16.14:
-- the tangent line of r E(r), the monotonicity of phi of display 16.34, and the integrability of
-- phi times the zero density. Credited to that chat's pass; nothing in their statements changed.)

private theorem H_hasDeriv_hc (c : ℝ) {x : ℝ} (hc : 0 < cos x) :
    HasDerivAt (fun y : ℝ => ((y - c) * sin y - cos y) / cos y ^ 2)
      (((1 * sin x + (x - c) * cos x - -sin x) * cos x ^ 2 -
      ((x - c) * sin x - cos x) * (2 * cos x ^ (2 - 1) * -sin x)) / (cos x ^ 2) ^ 2) x :=
  (((((hasDerivAt_id x).sub_const c).mul (hasDerivAt_sin x)).sub (hasDerivAt_cos x)).div
    ((hasDerivAt_cos x).pow 2) (by positivity))

/-- PROVED. H_c is nondecreasing on [c, pi/2): its derivative is
(x - c) cos x (cos^2 x + 2 sin^2 x) / cos^4 x. -/
private theorem H_mono_hc (c : ℝ) (hc0 : 0 ≤ c) :
    MonotoneOn (fun y : ℝ => ((y - c) * sin y - cos y) / cos y ^ 2) (Set.Ico c (π / 2)) := by
  have hcos : ∀ x ∈ Set.Ico c (π / 2), 0 < cos x := fun x hx =>
    cos_pos_of_mem_Ioo ⟨by have := pi_pos; linarith [hx.1], hx.2⟩
  apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
  · intro x hx
    exact (H_hasDeriv_hc c (hcos x hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    exact (H_hasDeriv_hc c (hcos x ⟨hx.1.le, hx.2⟩)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    have hc := hcos x ⟨hx.1.le, hx.2⟩
    rw [(H_hasDeriv_hc c hc).deriv]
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
private theorem ang_hc {r : ℝ} (hr : 0 < r) :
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
private theorem rE_tangent_hc {r1 r2 : ℝ} (h1 : 0 < r1) (h : r1 ≤ r2) :
    arccos (1 / BookE.ups r1) / 2 * (r2 - r1) ≤ r2 * BookE.E r2 - r1 * BookE.E r1 := by
  have h2 : 0 < r2 := lt_of_lt_of_le h1 h
  obtain ⟨c1, e1, f1⟩ := ang_hc h1
  obtain ⟨c2, e2, f2⟩ := ang_hc h2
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
  have hm := H_mono_hc (arccos (1 / BookE.ups r1)) hx0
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
private theorem arccos_ups_lower_hc {r : ℝ} (h0 : 0 < r) (h4 : r ≤ 4) :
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

/-- PROVED from the tangent line and the lower bound for g'. Book Part IV, Lemma 16.14,
pages 438, 439: sqrt t e^(- E(r) t) decreases on 4 pi abs delta <= t <= (2 pi delta)^2. -/
private theorem sqrt_exp_antitone_low_hc (δ : ℝ) (hδ : δ ≠ 0) {a b : ℝ}
    (ha : 4 * π * |δ| ≤ a) (hab : a ≤ b) (hb : b ≤ (2 * π * |δ|) ^ 2) :
    √b * exp (-BookE.E (b / (π * δ) ^ 2) * b) ≤
      √a * exp (-BookE.E (a / (π * δ) ^ 2) * a) := by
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
  have hA := rE_tangent_hc hr1 (div_le_div_of_nonneg_right hab hp.le)
  have hB := arccos_ups_lower_hc hr1 hr4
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

/-- PROVED from the tangent line: r E(r) is nondecreasing on r > 0, book Part IV,
display 15.2, the content of "E is increasing" used on page 438. -/
private theorem rE_mono_hc {r1 r2 : ℝ} (h1 : 0 < r1) (h : r1 ≤ r2) :
    r1 * BookE.E r1 ≤ r2 * BookE.E r2 := by
  have ht := rE_tangent_hc h1 h
  have ha : 0 ≤ arccos (1 / BookE.ups r1) / 2 :=
    div_nonneg (arccos_nonneg _) (by norm_num)
  have hm : 0 ≤ arccos (1 / BookE.ups r1) / 2 * (r2 - r1) := mul_nonneg ha (by linarith)
  linarith

/-- PROVED from `rE_mono_hc`. For p > 0 the factor e^(- E(t/p) t) decreases in t > 0. -/
private theorem exp_E_antitone_hc {p a b : ℝ} (hp : 0 < p) (ha : 0 < a) (hab : a ≤ b) :
    exp (-BookE.E (b / p) * b) ≤ exp (-BookE.E (a / p) * a) := by
  have h := rE_mono_hc (div_pos ha hp) (div_le_div_of_nonneg_right hab hp.le)
  have h1 : BookE.E (a / p) * a = (a / p * BookE.E (a / p)) * p := by field_simp
  have h2 : BookE.E (b / p) * b = (b / p * BookE.E (b / p)) * p := by field_simp
  have h3 := mul_le_mul_of_nonneg_right h hp.le
  apply exp_le_exp.mpr
  linarith

/-- PROVED from `rE_mono_hc` and `sqrt_exp_antitone_low_hc`. Book Part IV, Lemma 16.14,
page 437, last claim: phi of display 16.34 decreases for t >= T. -/
private theorem bookEnv_antitone_hc (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π * |δ|) 40 ≤ T) :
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
  have hk := exp_E_antitone_hc hp ha0 hab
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
      · have hB := sqrt_exp_antitone_low_hc δ hδ (hTδ.trans haT) hab hcb
        calc min 1 (√b / d) * exp (-BookE.E (b / (π * δ) ^ 2) * b)
            ≤ √b / d * exp (-BookE.E (b / (π * δ) ^ 2) * b) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hkb.le
          _ = (√b * exp (-BookE.E (b / (π * δ) ^ 2) * b)) / d := by ring
          _ ≤ (√a * exp (-BookE.E (a / (π * δ) ^ 2) * a)) / d :=
              div_le_div_of_nonneg_right hB hd.le
          _ = √a / d * exp (-BookE.E (a / (π * δ) ^ 2) * a) := by ring
      · have hB := sqrt_exp_antitone_low_hc δ hδ (hTδ.trans haT) hcase.le (le_refl (d ^ 2))
        have hk2 := exp_E_antitone_hc hp (by positivity : 0 < d ^ 2) hcb.le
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

/-- PROVED. The function upsilon of book display 15.3 exceeds 1 at r above 0. -/
private theorem ups_gt_one_hc {r : ℝ} (hr : 0 < r) : 1 < BookE.ups r := by
  unfold BookE.ups
  have hw : 1 < √(1 + r ^ 2) := by
    rw [lt_sqrt (by norm_num)]
    nlinarith
  rw [lt_sqrt (by norm_num)]
  linarith

/-- PROVED. The function upsilon of book display 15.3 is monotone on r >= 0. -/
private theorem ups_mono_hc {r0 r : ℝ} (h0 : 0 ≤ r0) (h : r0 ≤ r) :
    BookE.ups r0 ≤ BookE.ups r := by
  unfold BookE.ups
  have h2 : r0 ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ h0 h 2
  apply sqrt_le_sqrt
  have h3 : √(1 + r0 ^ 2) ≤ √(1 + r ^ 2) := sqrt_le_sqrt (by linarith)
  linarith

/-- PROVED. A positive floor for E of book display 15.2: for r >= r0 > 0,
E(r) >= (1 - 1/upsilon(r0))/2. From arctan s >= sin(arctan s) = s / sqrt(1 + s^2). -/
private theorem E_ge_hc {r0 r : ℝ} (h0 : 0 < r0) (h : r0 ≤ r) :
    (1 - 1 / BookE.ups r0) / 2 ≤ BookE.E r := by
  have hr : 0 < r := lt_of_lt_of_le h0 h
  have hu0 : 1 < BookE.ups r0 := ups_gt_one_hc h0
  have hu : 1 < BookE.ups r := ups_gt_one_hc hr
  have hmono : BookE.ups r0 ≤ BookE.ups r := ups_mono_hc h0.le h
  have hE : BookE.E r = arccos (1 / BookE.ups r) / 2 - (BookE.ups r - 1) / r := rfl
  have hw0 : (0 : ℝ) ≤ √(1 + r ^ 2) := sqrt_nonneg _
  have hw2 : √(1 + r ^ 2) ^ 2 = 1 + r ^ 2 := sq_sqrt (by positivity)
  have hu2 : BookE.ups r ^ 2 = (1 + √(1 + r ^ 2)) / 2 := by
    unfold BookE.ups
    exact sq_sqrt (by positivity)
  generalize BookE.ups r = u at *
  generalize √(1 + r ^ 2) = w at *
  have hs2 : √(u ^ 2 - 1) ^ 2 = u ^ 2 - 1 := sq_sqrt (by nlinarith)
  have hs0 : 0 < √(u ^ 2 - 1) := sqrt_pos.mpr (by nlinarith)
  have hacos : arccos (1 / u) = arctan √(u ^ 2 - 1) := BookE.arccos_inv hu.le
  have hsqu : √(1 + √(u ^ 2 - 1) ^ 2) = u := by
    rw [hs2]
    have : 1 + (u ^ 2 - 1) = u ^ 2 := by ring
    rw [this]
    exact sqrt_sq (by linarith)
  have hsin : √(u ^ 2 - 1) / u ≤ arctan √(u ^ 2 - 1) := by
    have h1 := Real.sin_arctan √(u ^ 2 - 1)
    rw [hsqu] at h1
    rw [← h1]
    exact Real.sin_le (Real.arctan_nonneg.mpr hs0.le)
  generalize √(u ^ 2 - 1) = s at *
  have hw : w = 2 * u ^ 2 - 1 := by linarith
  have hrus : r = 2 * u * s := by
    have h1 : r ^ 2 = (2 * u * s) ^ 2 := by
      have : r ^ 2 = w ^ 2 - 1 := by linarith
      rw [this, hw]
      have : (2 * u * s) ^ 2 = 4 * u ^ 2 * s ^ 2 := by ring
      rw [this, hs2]
      ring
    exact (sq_eq_sq₀ hr.le (by positivity)).mp h1
  have hu_pos : 0 < u := by linarith
  have hsu : s ≤ u := by nlinarith
  rw [hE, hacos, hrus]
  have hkey : s / u / 2 - (u - 1) / (2 * u * s) = (u - 1) / (2 * s) := by
    field_simp
    nlinarith
  have h3 : (u - 1) / (2 * u) ≤ (u - 1) / (2 * s) :=
    div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
  have h4 : (u - 1) / (2 * u) = (1 - 1 / u) / 2 := by
    field_simp
  have h5 : 1 / u ≤ 1 / BookE.ups r0 := one_div_le_one_div_of_le (by linarith) hmono
  linarith

/-- PROVED from `E_ge_hc`: phi of display 16.34 times the zero density is integrable on
(T, oo) for T >= max(4 pi abs delta, 40). Domination by a multiple of e^(-(c/2) t). -/
private theorem bookEnv_integrable_hc (q : ℕ) [NeZero q] (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π * |δ|) 40 ≤ T) :
    IntegrableOn (fun t => bookEnv δ t * TailIntegral123.countDensity q t) (Set.Ioi T) := by
  have hT40 : (40 : ℝ) ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hpd : 0 < (π * δ) ^ 2 := by have := pi_pos; positivity
  have hr0 : 0 < T / (π * δ) ^ 2 := div_pos hT0 hpd
  have hu0 : 1 < BookE.ups (T / (π * δ) ^ 2) := ups_gt_one_hc hr0
  set c : ℝ := (1 - 1 / BookE.ups (T / (π * δ) ^ 2)) / 2 with hc
  have hc0 : 0 < c := by
    have : 1 / BookE.ups (T / (π * δ) ^ 2) < 1 := by
      rw [div_lt_one (by linarith)]
      exact hu0
    rw [hc]
    linarith
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hpi3 : 3 < π := pi_gt_three
  have hpi4 : π < 4 := pi_lt_four
  have hs0 : 0 ≤ √(2 * π) := sqrt_nonneg _
  have hmeas : Measurable (fun t => bookEnv δ t * TailIntegral123.countDensity q t) := by
    unfold bookEnv TailIntegral123.countDensity BookE.E BookE.ups
    have hcos : Measurable arccos := Real.continuous_arccos.measurable
    have hsq : Measurable Real.sqrt := Real.continuous_sqrt.measurable
    apply Measurable.mul
    · apply Measurable.mul
      · apply Measurable.mul
        · exact measurable_const.add (measurable_const.div measurable_id)
        · exact measurable_const.mul
            (measurable_const.min ((hsq.comp measurable_id).div measurable_const))
      · apply Real.measurable_exp.comp
        apply Measurable.mul _ measurable_id
        apply Measurable.neg
        have hr : Measurable (fun t : ℝ => t / (π * δ) ^ 2) := measurable_id.div measurable_const
        have hups : Measurable (fun t : ℝ => √((1 + √(1 + (t / (π * δ) ^ 2) ^ 2)) / 2)) :=
          hsq.comp ((measurable_const.add
            (hsq.comp (measurable_const.add (hr.pow_const 2)))).div_const 2)
        exact ((hcos.comp (measurable_const.div hups)).div_const 2).sub
          ((hups.sub measurable_const).div hr)
    · exact (measurable_const.mul (Real.measurable_log.comp
        ((measurable_const.mul measurable_id).div_const _))).add
        (measurable_const.div (measurable_const.mul measurable_id))
  have hg : IntegrableOn (fun t : ℝ => 2 * √(2 * π) * (2 * q / c + 1) * exp (-(c / 2) * t))
      (Set.Ioi T) :=
    (exp_neg_integrableOn_Ioi T (by positivity : 0 < c / 2)).const_mul _
  refine Integrable.mono' hg hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall ?_)
  intro t ht
  have htT : T < t := ht
  have ht0 : 0 < t := by linarith
  have hnn : 0 ≤ bookEnv δ t := by
    unfold bookEnv
    have h1 : 0 ≤ 1 + 5.6 / t := by positivity
    have h2 : 0 ≤ min 1 (sqrt t / (2 * π * |δ|)) := le_min zero_le_one (by positivity)
    have h3 : 0 ≤ sqrt (2 * π) := sqrt_nonneg _
    exact mul_nonneg (mul_nonneg h1 (mul_nonneg h3 h2)) (exp_pos _).le
  have hE : c ≤ BookE.E (t / (π * δ) ^ 2) :=
    E_ge_hc hr0 (div_le_div_of_nonneg_right htT.le hpd.le)
  have hexp : exp (-BookE.E (t / (π * δ) ^ 2) * t) ≤ exp (-c * t) := by
    apply exp_le_exp.mpr
    nlinarith
  have hmin0 : 0 ≤ min 1 (√t / (2 * π * |δ|)) := le_min zero_le_one (by positivity)
  have hmin1 : min 1 (√t / (2 * π * |δ|)) ≤ 1 := min_le_left _ _
  have h56 : 1 + 5.6 / t ≤ 2 := by
    have : 5.6 / t ≤ 1 := by
      rw [div_le_one ht0]
      linarith
    linarith
  have h56' : 0 ≤ 1 + 5.6 / t := by positivity
  have henv : bookEnv δ t ≤ 2 * √(2 * π) * exp (-c * t) := by
    unfold bookEnv
    have h1 : (1 + 5.6 / t) * (√(2 * π) * min 1 (√t / (2 * π * |δ|))) ≤ 2 * √(2 * π) := by
      have : √(2 * π) * min 1 (√t / (2 * π * |δ|)) ≤ √(2 * π) := by nlinarith
      have h0 : 0 ≤ √(2 * π) * min 1 (√t / (2 * π * |δ|)) := mul_nonneg hs0 hmin0
      nlinarith
    exact mul_le_mul h1 hexp (exp_pos _).le (by positivity)
  have hx1 : 1 ≤ (q : ℝ) * t / (2 * π) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hlog0 : 0 ≤ log ((q : ℝ) * t / (2 * π)) := log_nonneg hx1
  have hlog1 : log ((q : ℝ) * t / (2 * π)) ≤ (q : ℝ) * t := by
    have h1 := log_le_sub_one_of_pos (by positivity : 0 < (q : ℝ) * t / (2 * π))
    have h2 : (q : ℝ) * t / (2 * π) ≤ (q : ℝ) * t := by
      apply div_le_self (by positivity)
      linarith
    linarith
  have hdnn : 0 ≤ TailIntegral123.countDensity q t := by
    unfold TailIntegral123.countDensity
    positivity
  have hdle : TailIntegral123.countDensity q t ≤ (q : ℝ) * t + 1 := by
    unfold TailIntegral123.countDensity
    have h1 : 1 / (2 * π) * log ((q : ℝ) * t / (2 * π)) ≤ log ((q : ℝ) * t / (2 * π)) := by
      have : 1 / (2 * π) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      nlinarith
    have h2 : 1 / (4 * t) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have hexp2 : (q : ℝ) * t + 1 ≤ (2 * q / c + 1) * exp (c / 2 * t) := by
    have h1 : c / 2 * t + 1 ≤ exp (c / 2 * t) := add_one_le_exp _
    have h2 : (1 : ℝ) ≤ exp (c / 2 * t) := by
      have : 0 ≤ c / 2 * t := by positivity
      linarith
    have h3 : t ≤ 2 / c * exp (c / 2 * t) := by
      have : t = 2 / c * (c / 2 * t) := by field_simp
      have h4 : 2 / c * (c / 2 * t) ≤ 2 / c * exp (c / 2 * t) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have h5 : (q : ℝ) * t ≤ q * (2 / c * exp (c / 2 * t)) :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    have h6 : (2 * (q : ℝ) / c + 1) * exp (c / 2 * t) =
        q * (2 / c * exp (c / 2 * t)) + exp (c / 2 * t) := by ring
    linarith
  have hcomb : exp (-c * t) * exp (c / 2 * t) = exp (-(c / 2) * t) := by
    rw [← exp_add]
    congr 1
    ring
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn hdnn)]
  calc bookEnv δ t * TailIntegral123.countDensity q t
      ≤ (2 * √(2 * π) * exp (-c * t)) * ((2 * q / c + 1) * exp (c / 2 * t)) :=
        mul_le_mul henv (hdle.trans hexp2) hdnn (by positivity)
    _ = 2 * √(2 * π) * (2 * q / c + 1) * exp (-(c / 2) * t) := by
        rw [← hcomb]
        ring

private theorem sqrt_ratio_le_exp {T t : ℝ} (hT : 0 < T) (ht : T ≤ t) :
    √t / √T ≤ exp ((t - T) / (2 * T)) := by
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le hT ht
  have hq : (0 : ℝ) < t / T := div_pos ht0 hT
  have h1 : log (t / T) ≤ (t - T) / T := by
    have h := log_le_sub_one_of_pos hq
    have e : t / T - 1 = (t - T) / T := by field_simp
    linarith
  have hs : √(t / T) = exp (log (t / T) / 2) := by
    calc √(t / T) = exp (log (√(t / T))) := (Real.exp_log (Real.sqrt_pos.mpr hq)).symm
      _ = exp (log (t / T) / 2) := by rw [Real.log_sqrt hq.le]
  rw [← Real.sqrt_div ht0.le, hs]
  apply exp_le_exp.mpr
  have e2 : (t - T) / T / 2 = (t - T) / (2 * T) := by field_simp
  linarith

/-- PROVED. The `min 1 (√t / (2 π abs delta))` of the book's display 16.34 grows at most like
`e^((t-T)/(2T))`, for `0 < T ≤ t` and `d > 0`. -/
private theorem f2_ratio_le (d : ℝ) (hd : 0 < d) {T t : ℝ} (hT : 0 < T) (ht : T ≤ t) :
    min 1 (√t / (2 * π * d)) ≤ min 1 (√T / (2 * π * d)) * exp ((t - T) / (2 * T)) := by
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le hT ht
  have hkey : √t / √T ≤ exp ((t - T) / (2 * T)) := sqrt_ratio_le_exp hT ht
  have hexp : (1 : ℝ) ≤ exp ((t - T) / (2 * T)) := one_le_exp (by positivity)
  by_cases hb : √t / (2 * π * d) ≤ 1
  · rw [min_eq_right hb]
    by_cases hc : √T / (2 * π * d) ≤ 1
    · rw [min_eq_right hc]
      have e : √t / (2 * π * d) = (√T / (2 * π * d)) * (√t / √T) := by field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left hkey (by positivity)
    · rw [min_eq_left (le_of_lt (not_le.mp hc))]
      calc √t / (2 * π * d) ≤ 1 := hb
        _ ≤ 1 * exp ((t - T) / (2 * T)) := by rw [one_mul]; exact hexp
  · rw [min_eq_left (le_of_lt (not_le.mp hb))]
    by_cases hc : √T / (2 * π * d) ≤ 1
    · rw [min_eq_right hc]
      have hge : √t / (2 * π * d) ≤ (√T / (2 * π * d)) * exp ((t - T) / (2 * T)) := by
        have e : (√T / (2 * π * d)) * (√t / √T) = √t / (2 * π * d) := by field_simp
        calc √t / (2 * π * d) = (√T / (2 * π * d)) * (√t / √T) := e.symm
          _ ≤ (√T / (2 * π * d)) * exp ((t - T) / (2 * T)) :=
              mul_le_mul_of_nonneg_left hkey (by positivity)
      linarith [not_le.mp hb]
    · rw [min_eq_left (le_of_lt (not_le.mp hc))]
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ 1 * exp ((t - T) / (2 * T)) := by
            exact mul_le_mul_of_nonneg_left hexp zero_le_one

/-- PROVED. `min 1 (√u / (2 π abs delta)) = 1` for `u ≥ (2 π abs delta)²`: the decreasing clause
of Lemma 16.14 has no effect above `(2 π abs delta)²`. -/
private theorem min_eq_one_of_ge {δ u : ℝ} (hδ : δ ≠ 0) (hu : (2 * π * |δ|) ^ 2 ≤ u) :
    min 1 (√u / (2 * π * |δ|)) = 1 := by
  have hd : (0 : ℝ) < 2 * π * |δ| := by positivity
  have h1 : 2 * π * |δ| ≤ √u := by
    have h2 : (2 * π * |δ|) = √((2 * π * |δ|) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    rw [h2]
    exact Real.sqrt_le_sqrt hu
  exact min_eq_left ((one_le_div hd).mpr h1)

/-- PROVED. Book Part IV, Lemma 16.14, pages 438 and 439, in the integrated form used there:
`g(t) = E(t/(πδ)²) t` lies above its tangent line at `T`,
`arccos(1/υ(T/(πδ)²))/2 (t - T) ≤ g(t) - g(T)`, from `rE_tangent_hc`. -/
private theorem E_mul_tangent (δ T t : ℝ) (hδ : δ ≠ 0) (hT : 0 < T) (ht : T ≤ t) :
    arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2 * (t - T) ≤
      BookE.E (t / (π * δ) ^ 2) * t - BookE.E (T / (π * δ) ^ 2) * T := by
  have hp : (0 : ℝ) < (π * δ) ^ 2 := by positivity
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le hT ht
  have hr1 : 0 < T / (π * δ) ^ 2 := by positivity
  have hr2 : T / (π * δ) ^ 2 ≤ t / (π * δ) ^ 2 :=
    div_le_div_of_nonneg_right ht hp.le
  have h := rE_tangent_hc (r1 := T / (π * δ) ^ 2) (r2 := t / (π * δ) ^ 2) hr1 hr2
  have hm := mul_le_mul_of_nonneg_left h hp.le
  have e1 : (π * δ) ^ 2 * (t / (π * δ) ^ 2 - T / (π * δ) ^ 2) = t - T := by field_simp
  have e2 : (π * δ) ^ 2 * (t / (π * δ) ^ 2 * BookE.E (t / (π * δ) ^ 2) -
      T / (π * δ) ^ 2 * BookE.E (T / (π * δ) ^ 2)) =
      BookE.E (t / (π * δ) ^ 2) * t - BookE.E (T / (π * δ) ^ 2) * T := by
    field_simp
  have hm1 : (π * δ) ^ 2 * (arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2 *
      (t / (π * δ) ^ 2 - T / (π * δ) ^ 2)) =
      arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2 * (t - T) := by
    rw [← mul_assoc, mul_comm ((π * δ) ^ 2) (arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2), mul_assoc, e1]
  rw [hm1, e2] at hm
  exact hm

/-- PROVED. Book Part IV, Lemma 16.14, display 16.34: the majorant `phi = bookEnv δ` obeys
`phi t ≤ phi T e^(-R (t - T))` for `t ≥ T`, with the rate `R` of Lemma 16.12,
`R = arccos(1/υ(T/(πδ)²))/2` above `(2πδ)²` and minus `1/(2T)` below it. Above `(2πδ)²` the
`min` is `1` on all of `[T, oo)` and the rate is the tangent line `E_mul_tangent`; below it the
extra `√t` of the `min` is absorbed by `f2_ratio_le`, which leaves exactly `1/(2T)`. -/
private theorem bookEnv_le_majorant (δ T R : ℝ) (hδ : δ ≠ 0) (hT : 0 < T)
    (hR : R = arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2 -
      (if T < (2 * π * δ) ^ 2 then 1 / (2 * T) else 0))
    {t : ℝ} (ht : T ≤ t) :
    bookEnv δ t ≤ bookEnv δ T * exp (-R * (t - T)) := by
  have ht0 : 0 < t := lt_of_lt_of_le hT ht
  have hd0 : 0 < |δ| := abs_pos.mpr hδ
  have hsq : (2 * π * δ) ^ 2 = (2 * π * |δ|) ^ 2 := by
    have h : δ ^ 2 = |δ| ^ 2 := (sq_abs δ).symm
    calc (2 * π * δ) ^ 2 = (2 * π) ^ 2 * δ ^ 2 := by ring
      _ = (2 * π) ^ 2 * |δ| ^ 2 := by rw [h]
      _ = (2 * π * |δ|) ^ 2 := by ring
  have htan := E_mul_tangent δ T t hδ hT ht
  have hf1 : 1 + 5.6 / t ≤ 1 + 5.6 / T := by
    have h : 5.6 / t ≤ 5.6 / T := div_le_div_of_nonneg_left (by norm_num) hT ht
    linarith
  have hC : exp (-BookE.E (t / (π * δ) ^ 2) * t) ≤
      exp (-BookE.E (T / (π * δ) ^ 2) * T) *
        exp (-(arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2) * (t - T)) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    nlinarith [htan]
  have hA1 : (0 : ℝ) ≤ 1 + 5.6 / T := by positivity
  have hB0 : (0 : ℝ) ≤ √(2 * π) := by positivity
  have hC0 : (0 : ℝ) ≤ exp (-BookE.E (t / (π * δ) ^ 2) * t) := (exp_pos _).le
  by_cases hcase : T < (2 * π * δ) ^ 2
  · have hRT : R = arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2 - 1 / (2 * T) := by
      rw [hR, if_pos hcase]
    have hf2 : min 1 (√t / (2 * π * |δ|)) ≤
        min 1 (√T / (2 * π * |δ|)) * exp ((t - T) / (2 * T)) := f2_ratio_le |δ| hd0 hT ht
    have hB : √(2 * π) * min 1 (√t / (2 * π * |δ|)) ≤
        √(2 * π) * (min 1 (√T / (2 * π * |δ|)) * exp ((t - T) / (2 * T))) :=
      mul_le_mul_of_nonneg_left hf2 hB0
    have hB1 : (0 : ℝ) ≤ √(2 * π) * min 1 (√t / (2 * π * |δ|)) := by positivity
    have hR1 : (0 : ℝ) ≤ (1 + 5.6 / T) * (√(2 * π) *
        (min 1 (√T / (2 * π * |δ|)) * exp ((t - T) / (2 * T)))) := by positivity
    calc bookEnv δ t
        = (1 + 5.6 / t) * (√(2 * π) * min 1 (√t / (2 * π * |δ|))) *
            exp (-BookE.E (t / (π * δ) ^ 2) * t) := rfl
      _ ≤ (1 + 5.6 / T) * (√(2 * π) *
              (min 1 (√T / (2 * π * |δ|)) * exp ((t - T) / (2 * T)))) *
            (exp (-BookE.E (T / (π * δ) ^ 2) * T) *
              exp (-(arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2) * (t - T))) :=
          mul_le_mul (mul_le_mul hf1 hB hB1 hA1) hC hC0 hR1
      _ = bookEnv δ T * exp ((t - T) / (2 * T)) *
            exp (-(arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2) * (t - T)) := by
          unfold bookEnv
          ring
      _ = bookEnv δ T * exp (-R * (t - T)) := by
          rw [hRT, mul_assoc (bookEnv δ T), ← exp_add]
          rw [show (t - T) / (2 * T) +
                -(arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2) * (t - T) =
              -(arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2 - 1 / (2 * T)) * (t - T) by ring]
  · have hRT : R = arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2 := by
      rw [hR, if_neg hcase]
      simp
    have hτT : (2 * π * |δ|) ^ 2 ≤ T := by rw [← hsq]; exact not_lt.mp hcase
    have hminT : min 1 (√T / (2 * π * |δ|)) = 1 := min_eq_one_of_ge hδ hτT
    have hmint : min 1 (√t / (2 * π * |δ|)) = 1 := min_eq_one_of_ge hδ (le_trans hτT ht)
    have hB : √(2 * π) * min 1 (√t / (2 * π * |δ|)) ≤ √(2 * π) * min 1 (√T / (2 * π * |δ|)) := by
      rw [hmint, hminT]
    have hB1 : (0 : ℝ) ≤ √(2 * π) * min 1 (√t / (2 * π * |δ|)) := by positivity
    have hR1 : (0 : ℝ) ≤ (1 + 5.6 / T) * (√(2 * π) * min 1 (√T / (2 * π * |δ|))) := by positivity
    calc bookEnv δ t
        = (1 + 5.6 / t) * (√(2 * π) * min 1 (√t / (2 * π * |δ|))) *
            exp (-BookE.E (t / (π * δ) ^ 2) * t) := rfl
      _ ≤ (1 + 5.6 / T) * (√(2 * π) * min 1 (√T / (2 * π * |δ|))) *
            (exp (-BookE.E (T / (π * δ) ^ 2) * T) *
              exp (-(arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2) * (t - T))) :=
          mul_le_mul (mul_le_mul hf1 hB hB1 hA1) hC hC0 hR1
      _ = bookEnv δ T * exp (-(arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2) * (t - T)) := by
          unfold bookEnv
          ring
      _ = bookEnv δ T * exp (-R * (t - T)) := by
          rw [hRT]

/-- PROVED. Book Part IV, page 438: the density `log(qt/2π)/2π + 1/(4t)` of display 4.35 is at
most its value at `T` plus the linear growth of the logarithm, for `t ≥ T > 0`. -/
private theorem countDensity_le_majorant (q : ℕ) [NeZero q] {T t : ℝ} (hT : 0 < T) (ht : T ≤ t) :
    TailIntegral123.countDensity q t ≤
      (1 / (2 * π)) * (log (q * T / (2 * π)) + (t - T) / T) + 1 / (4 * T) := by
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le hT ht
  have hq : (0 : ℝ) < (q : ℝ) := by
    have h := NeZero.pos q
    exact_mod_cast h
  have h1 : log (q * t / (2 * π)) ≤ log (q * T / (2 * π)) + (t - T) / T := by
    have hsplit : log (q * t / (2 * π)) = log (q * T / (2 * π)) + log (t / T) := by
      rw [← log_mul (ne_of_gt (by positivity : (0 : ℝ) < q * T / (2 * π)))
        (ne_of_gt (by positivity : (0 : ℝ) < t / T))]
      congr 1
      field_simp [ne_of_gt hT]
    rw [hsplit]
    have h2 : log (t / T) ≤ (t - T) / T := by
      have h3 := log_le_sub_one_of_pos (show (0 : ℝ) < t / T by positivity)
      have e : t / T - 1 = (t - T) / T := by field_simp [ne_of_gt hT]
      linarith
    linarith
  have h4 : 1 / (4 * t) ≤ 1 / (4 * T) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    linarith
  have h5 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / (2 * π) by positivity)
  unfold TailIntegral123.countDensity
  linarith

/-- PROVED. The majorant `phi = bookEnv δ` is positive above `0`. -/
private theorem bookEnv_pos_s16 (δ : ℝ) (hδ : δ ≠ 0) {t : ℝ} (ht : 0 < t) :
    0 < bookEnv δ t := by
  unfold bookEnv
  have h1 : (0 : ℝ) < 1 + 5.6 / t := by positivity
  have hmin : (0 : ℝ) < min 1 (√t / (2 * π * |δ|)) :=
    lt_min zero_lt_one
      (div_pos (Real.sqrt_pos.mpr ht) (mul_pos (by positivity) (abs_pos.mpr hδ)))
  have h2 : (0 : ℝ) < √(2 * π) * min 1 (√t / (2 * π * |δ|)) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) hmin
  exact mul_pos (mul_pos h1 h2) (exp_pos _)

/-- PROVED. The rate `R` of book Lemma 16.12 is positive under the hypotheses of Lemma 4.5:
above `(2πδ)²` it is `arccos(1/υ)/2`, and below it the `1/(2T)` of the growing `sqrt` of the
`min` is beaten by `arccos(1/υ)/2 ≥ r/32`, from `r T > 16 π²`. -/
private theorem rate_pos (δ T : ℝ) (hδ : δ ≠ 0) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    0 < arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2 -
      (if T < (2 * π * δ) ^ 2 then 1 / (2 * T) else 0) := by
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hT4 : 4 * π ^ 2 * |δ| ≤ T := (le_max_left _ _).trans hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hd0 : (0 : ℝ) < |δ| := abs_pos.mpr hδ
  have hp : (0 : ℝ) < (π * δ) ^ 2 := by positivity
  have hr : (0 : ℝ) < T / (π * δ) ^ 2 := div_pos hT0 hp
  have hrge : 4 / |δ| ≤ T / (π * δ) ^ 2 := by
    rw [div_le_div_iff₀ hd0 hp]
    have h : |δ| ^ 2 = δ ^ 2 := sq_abs δ
    nlinarith [hT4, hd0, h, pi_pos, mul_pos pi_pos hd0]
  have hrT : (16 : ℝ) < T / (π * δ) ^ 2 * T := by
    have h1 : 4 / |δ| * (4 * π ^ 2 * |δ|) ≤ T / (π * δ) ^ 2 * T :=
      mul_le_mul hrge hT4 (by positivity) (by positivity)
    have h2 : 4 / |δ| * (4 * π ^ 2 * |δ|) = 16 * π ^ 2 := by
      rw [div_mul_eq_mul_div, div_eq_iff (ne_of_gt hd0)]
      ring
    have h3 : (16 : ℝ) < 16 * π ^ 2 := by nlinarith [pi_gt_three]
    linarith
  by_cases hcase : T < (2 * π * δ) ^ 2
  · rw [if_pos hcase]
    have hr4 : T / (π * δ) ^ 2 ≤ 4 := by
      rw [div_le_iff₀ hp]
      have h : (2 * π * δ) ^ 2 = 4 * (π * δ) ^ 2 := by ring
      rw [h] at hcase
      linarith
    have hlow := arccos_ups_lower_hc hr hr4
    have hkey : 1 / (2 * T) < T / (π * δ) ^ 2 / 32 := by
      rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * T) (by norm_num : (0 : ℝ) < 32)]
      nlinarith [hrT]
    linarith
  · rw [if_neg hcase]
    have hu : 1 < BookE.ups (T / (π * δ) ^ 2) := ups_gt_one_hc hr
    have h1 : 1 / BookE.ups (T / (π * δ) ^ 2) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    have h2 : 0 < arccos (1 / BookE.ups (T / (π * δ) ^ 2)) := by
      rw [Real.arccos_pos]
      linarith
    linarith

-- END TRANSPLANTED HELPERS

-- BEGIN THIS CHAT'S LEMMAS (private helpers for `bookEnv_integral_le`)

/-- PROVED. `1 + x ≤ 1/(1 - x)` for `0 ≤ x < 1`. -/
private theorem one_add_le_one_div_one_sub {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    1 + x ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- PROVED. The comparison of the rates of book Lemma 16.12 that the sharp form of display 4.35
needs: for `R1, L, T > 0` and `R = R1 - 1/(T L)` positive, `L/R1 + 1/(T R1²) ≤ L/R`. This is
`1/(1 - x) ≥ 1 + x` at `x = 1/(T L R1)`, and it is exactly what turns the exact integrals
`∫ e^(-R1 s) = 1/R1` and `∫ s e^(-R1 s) = 1/R1²` over `(T, oo)` into the book's single `L/R`. -/
private theorem rate_recip_le {R1 R L T : ℝ} (hR1 : 0 < R1) (hL : 0 < L) (hT : 0 < T)
    (hR : R = R1 - 1 / (T * L)) (hx : 0 < R) :
    L / R1 + 1 / (T * R1 ^ 2) ≤ L / R := by
  have hTL : 0 < T * L := mul_pos hT hL
  have hTLR : 0 < T * L * R1 := by positivity
  set x : ℝ := 1 / (T * L * R1) with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hxform : R = R1 * (1 - x) := by
    rw [hR, hxdef]
    field_simp
  have hxlt : x < 1 := by
    rw [hxform] at hx
    nlinarith
  have hkey : 1 + x ≤ 1 / (1 - x) := one_add_le_one_div_one_sub hx0 hxlt
  have hpos : 0 ≤ L / R1 := le_of_lt (div_pos hL hR1)
  have h1 : L / R1 + 1 / (T * R1 ^ 2) = (L / R1) * (1 + x) := by
    rw [hxdef]
    field_simp
  have h2 : L / R = (L / R1) * (1 / (1 - x)) := by
    rw [hxform]
    field_simp
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left hkey hpos

/-- PROVED. `exp (-R (t - T))` tends to `0` at `+∞` for `R > 0`. -/
private theorem tendsto_exp_shift {R T : ℝ} (hR : 0 < R) :
    Filter.Tendsto (fun t : ℝ => exp (-R * (t - T))) Filter.atTop (nhds 0) := by
  have hb : Filter.Tendsto (fun t : ℝ => exp (-R * t)) Filter.atTop (nhds 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 R hR
    simpa using h
  have h2 : Filter.Tendsto (fun t : ℝ => exp (R * T) * exp (-R * t)) Filter.atTop (nhds 0) := by
    have h := hb.const_mul (exp (R * T))
    simpa using h
  refine h2.congr' ?_
  filter_upwards with t
  rw [← exp_add]
  congr 1
  ring

/-- PROVED. `(t - T) exp (-R (t - T))` tends to `0` at `+∞` for `R > 0`. -/
private theorem tendsto_mul_exp_shift {R T : ℝ} (hR : 0 < R) :
    Filter.Tendsto (fun t : ℝ => (t - T) * exp (-R * (t - T))) Filter.atTop (nhds 0) := by
  have hexp : Filter.Tendsto (fun t : ℝ => exp (-R * t)) Filter.atTop (nhds 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 R hR
    simpa using h
  have hlin : Filter.Tendsto (fun t : ℝ => t * exp (-R * t)) Filter.atTop (nhds 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 R hR
    simpa using h
  have h2 : Filter.Tendsto (fun t : ℝ => (t - T) * exp (-R * t)) Filter.atTop (nhds 0) := by
    have h := hlin.sub (hexp.const_mul T)
    have h0 : (0 : ℝ) - T * 0 = 0 := by ring
    rw [h0] at h
    refine h.congr' ?_
    filter_upwards with t
    ring
  have h3 : Filter.Tendsto (fun t : ℝ => exp (R * T) * ((t - T) * exp (-R * t)))
      Filter.atTop (nhds 0) := by
    have h := h2.const_mul (exp (R * T))
    simpa using h
  refine h3.congr' ?_
  filter_upwards with t
  have e : exp (R * T) * exp (-R * t) = exp (-R * (t - T)) := by
    rw [← exp_add]
    congr 1
    ring
  calc exp (R * T) * ((t - T) * exp (-R * t)) = (t - T) * (exp (R * T) * exp (-R * t)) := by
        ring
    _ = (t - T) * exp (-R * (t - T)) := by rw [e]

/-- PROVED. `∫_{(T, oo)} e^{-R (t - T)} = 1/R` and the integrand is integrable, for `R > 0`. -/
private theorem exp_shift_Ioi {R T : ℝ} (hR : 0 < R) :
    IntegrableOn (fun t : ℝ => exp (-R * (t - T))) (Set.Ioi T) ∧
      (∫ t in Set.Ioi T, exp (-R * (t - T))) = 1 / R := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -(exp (-R * (t - T)) / R))
      (exp (-R * (x - T))) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -R * (t - T)) (-R) x := by
      have h := ((hasDerivAt_id x).sub_const T).const_mul (-R)
      simpa using h
    have h2 : HasDerivAt (fun t : ℝ => exp (-R * (t - T))) (exp (-R * (x - T)) * (-R)) x :=
      h1.exp
    have h3 : HasDerivAt (fun t : ℝ => exp (-R * (t - T)) / R)
        (exp (-R * (x - T)) * (-R) / R) x := h2.div_const R
    have h4 : HasDerivAt (fun t : ℝ => -(exp (-R * (t - T)) / R))
        (-(exp (-R * (x - T)) * (-R) / R)) x := h3.neg
    refine HasDerivAt.congr_deriv h4 ?_
    field_simp
  have hcont : ContinuousWithinAt (fun t : ℝ => -(exp (-R * (t - T)) / R)) (Set.Ici T) T :=
    (hderiv T).continuousAt.continuousWithinAt
  have hderivI : ∀ x ∈ Set.Ioi T, HasDerivAt (fun t : ℝ => -(exp (-R * (t - T)) / R))
      (exp (-R * (x - T))) x := fun x _ => hderiv x
  have hpos : ∀ x ∈ Set.Ioi T, 0 ≤ exp (-R * (x - T)) := fun x _ => (exp_pos _).le
  have htend : Filter.Tendsto (fun t : ℝ => -(exp (-R * (t - T)) / R)) Filter.atTop (nhds 0) := by
    have h := (tendsto_exp_shift (T := T) hR).div_const R
    have h0 : (0 : ℝ) / R = 0 := by ring
    rw [h0] at h
    have h' := h.neg
    have h1 : (-0 : ℝ) = 0 := by ring
    rw [h1] at h'
    refine h'.congr' ?_
    filter_upwards with t
    ring
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hderivI hpos htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderivI hpos htend]
  have key : (0 : ℝ) - -(exp (-R * (T - T)) / R) = 1 / R := by
    rw [show -R * (T - T) = 0 by ring, exp_zero]
    ring
  rw [key]

/-- PROVED. `∫_{(T, oo)} (t - T) e^{-R (t - T)} = 1/R²` and the integrand is integrable, for
`R > 0`; one integration by parts, as in book Lemma 16.12. -/
private theorem mul_exp_shift_Ioi {R T : ℝ} (hR : 0 < R) :
    IntegrableOn (fun t : ℝ => (t - T) * exp (-R * (t - T))) (Set.Ioi T) ∧
      (∫ t in Set.Ioi T, (t - T) * exp (-R * (t - T))) = 1 / R ^ 2 := by
  have hR0 : R ≠ 0 := hR.ne'
  have hE : ∀ x : ℝ, HasDerivAt (fun t : ℝ => exp (-R * (t - T))) (exp (-R * (x - T)) * (-R)) x := by
    intro x
    have h := (((hasDerivAt_id x).sub_const T).const_mul (-R)).exp
    simpa using h
  have hderiv : ∀ x : ℝ, HasDerivAt
      (fun t : ℝ => -((t - T) / R * exp (-R * (t - T))) - exp (-R * (t - T)) / R ^ 2)
      ((x - T) * exp (-R * (x - T))) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => (t - T) / R) (1 / R) x := by
      have h := ((hasDerivAt_id x).sub_const T).div_const R
      simpa using h
    have h2 := h1.mul (hE x)
    have h3 := (hE x).div_const (R ^ 2)
    have h4 := h2.neg.sub h3
    refine HasDerivAt.congr_deriv h4 ?_
    field_simp
    ring
  have hcont : ContinuousWithinAt
      (fun t : ℝ => -((t - T) / R * exp (-R * (t - T))) - exp (-R * (t - T)) / R ^ 2)
      (Set.Ici T) T := (hderiv T).continuousAt.continuousWithinAt
  have hderivI : ∀ x ∈ Set.Ioi T, HasDerivAt
      (fun t : ℝ => -((t - T) / R * exp (-R * (t - T))) - exp (-R * (t - T)) / R ^ 2)
      ((x - T) * exp (-R * (x - T))) x := fun x _ => hderiv x
  have hpos : ∀ x ∈ Set.Ioi T, 0 ≤ (x - T) * exp (-R * (x - T)) := by
    intro x hx
    have hxT : T < x := hx
    have h0 : 0 ≤ x - T := by linarith
    exact mul_nonneg h0 (exp_pos _).le
  have htend : Filter.Tendsto
      (fun t : ℝ => -((t - T) / R * exp (-R * (t - T))) - exp (-R * (t - T)) / R ^ 2)
      Filter.atTop (nhds 0) := by
    have h1 := (tendsto_mul_exp_shift (T := T) hR).div_const R
    have h2 := (tendsto_exp_shift (T := T) hR).div_const (R ^ 2)
    have h := h1.neg.sub h2
    have h0 : (-(0 / R)) - 0 / R ^ 2 = 0 := by ring
    rw [h0] at h
    refine h.congr' ?_
    filter_upwards with t
    ring
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hderivI hpos htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderivI hpos htend]
  have e2 : exp (-R * (T - T)) = 1 := by
    rw [show -R * (T - T) = 0 by ring, exp_zero]
  rw [e2, show T - T = 0 by ring]
  ring

/-- LEAF: book Part IV, Lemma 16.14, pages 437 to 439, at c = 0 and c0 = 5.6, in the sharp form
that Lemma 16.12 gives before the rates are rounded: the integral of phi against the density
log(q t / 2 pi) / 2 pi + 1/(4t) over (T, oo) is at most
phi(T) (log(q T / 2 pi) / (2 pi R) + 1 / (4 T R1)). HARD.
Route: Lemma 16.12 with f1 = sqrt(2 pi)(1 + c0/t), then with f1 divided by t; log f2 concave;
g convex by book Lemma 15.23. Numerics: left over right between 0.975 and 1 on 7245 points,
the bound is sharp as T grows; six points rechecked with 40 digits, largest 0.99999992. -/
theorem bookEnv_integral_le (q : ℕ) [NeZero q] (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∫ t in Set.Ioi T, bookEnv δ t * TailIntegral123.countDensity q t) ≤
      bookEnv δ T * (log (q * T / (2 * π)) / (2 * π * rateMain q δ T) +
        1 / (4 * T * rateInv δ T)) := by
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hT4 : 4 * π ^ 2 * |δ| ≤ T := (le_max_left _ _).trans hT
  have hT40 : 40 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hpi0 : 0 < π := pi_pos
  have hpi3 : 3 < π := pi_gt_three
  have hpi4 : π < 4 := pi_lt_four
  -- the logarithm is at least 2
  have hL2 : 2 ≤ log (q * T / (2 * π)) := by
    have harg : (25 / 2 : ℝ) ≤ q * T / (2 * π) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hexp2 : Real.exp 2 ≤ 25 / 2 := by
      have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have h2 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have h3 := Real.exp_pos 1
      rw [h1]
      nlinarith
    calc (2 : ℝ) = Real.log (Real.exp 2) := by rw [Real.log_exp]
      _ ≤ Real.log (q * T / (2 * π)) := Real.log_le_log (Real.exp_pos 2) (hexp2.trans harg)
  have hL0 : 0 < log (q * T / (2 * π)) := by linarith
  -- the rate R1 = rateInv is positive (transplanted `rate_pos`)
  have hR1pos : 0 < rateInv δ T := rate_pos δ T hδ hT
  have hR1eq : rateInv δ T = arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2 -
      (if T < (2 * π * δ) ^ 2 then 1 / (2 * T) else 0) := rfl
  -- the numeric estimate T log(qT/2pi) R1 > 1
  have hTLR1 : 1 < T * log (q * T / (2 * π)) * rateInv δ T := by
    have hp : 0 < (π * δ) ^ 2 := by positivity
    set r : ℝ := T / (π * δ) ^ 2 with hr
    have hr0 : 0 < r := div_pos hT0 hp
    have hTr : T * r = T ^ 2 / (π * δ) ^ 2 := by
      rw [hr]
      field_simp
    have hT2 : 16 * π ^ 2 * (π * δ) ^ 2 ≤ T ^ 2 := by
      have h1 : (4 * π ^ 2 * |δ|) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hT4 2
      have e : (4 * π ^ 2 * |δ|) ^ 2 = 16 * π ^ 2 * (π * δ) ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs]
        ring
      linarith
    by_cases hcase : T < (2 * π * δ) ^ 2
    · rw [hR1eq, if_pos hcase]
      have hr4 : r ≤ 4 := by
        have h : (2 * π * δ) ^ 2 = 4 * (π * δ) ^ 2 := by ring
        rw [hr, div_le_iff₀ hp]
        linarith
      have hlow := arccos_ups_lower_hc hr0 hr4
      have hTr16 : 16 * π ^ 2 ≤ T * r := by
        rw [hTr, le_div_iff₀ hp]
        linarith
      have hstep : 4 ≤ T * r / 32 - 1 / 2 := by
        have h : (16 * π ^ 2) / 32 - 1 / 2 = π ^ 2 / 2 - 1 / 2 := by ring
        nlinarith
      have hmain : T * (arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2 - 1 / (2 * T)) ≥ 4 := by
        have h1 : T * (r / 32 - 1 / (2 * T)) ≤
            T * (arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2 - 1 / (2 * T)) := by
          refine mul_le_mul_of_nonneg_left ?_ hT0.le
          nlinarith
        have e : T * (r / 32 - 1 / (2 * T)) = T * r / 32 - 1 / 2 := by
          field_simp
        rw [e] at h1
        linarith
      have hLge2 : 2 ≤ log (q * T / (2 * π)) := hL2
      nlinarith
    · rw [hR1eq, if_neg hcase]
      have hge : (2 * π * δ) ^ 2 ≤ T := not_lt.mp hcase
      have hr4 : 4 ≤ r := by
        have h : (2 * π * δ) ^ 2 = 4 * (π * δ) ^ 2 := by ring
        rw [hr, le_div_iff₀ hp]
        linarith
      have hup2 : Real.sqrt 2 ≤ BookE.ups r := by
        have h16 : (16 : ℝ) ≤ 1 + r ^ 2 := by nlinarith
        have hs : 4 ≤ Real.sqrt (1 + r ^ 2) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
          exact Real.sqrt_le_sqrt (by linarith)
        unfold BookE.ups
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.sqrt 2)]
        apply Real.sqrt_le_sqrt
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
      have hu0 : 0 < BookE.ups r := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hup2
      have hinv : 1 / BookE.ups r ≤ Real.sqrt 2 / 2 := by
        have h1 : 1 / BookE.ups r ≤ 1 / Real.sqrt 2 :=
          one_div_le_one_div_of_le (by positivity) hup2
        have h2 : (1 : ℝ) / Real.sqrt 2 = Real.sqrt 2 / 2 := by
          rw [div_eq_div_iff (by positivity) (by norm_num), one_mul,
            Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
      have hcos : Real.arccos (Real.sqrt 2 / 2) = π / 4 := by
        rw [← Real.cos_pi_div_four, Real.arccos_cos (by positivity) (by linarith)]
      have hlow : π / 4 ≤ Real.arccos (1 / BookE.ups r) := by
        calc π / 4 = Real.arccos (Real.sqrt 2 / 2) := hcos.symm
          _ ≤ Real.arccos (1 / BookE.ups r) := Real.arccos_le_arccos hinv
      have hR1ge : π / 8 ≤ arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2 := by
        rw [hr] at hlow
        linarith
      have hTL : 200 ≤ T * log (q * T / (2 * π)) := by nlinarith
      nlinarith
  -- the main rate R = rateMain is positive
  have hRmain : rateMain q δ T =
      rateInv δ T - 1 / (T * log (q * T / (2 * π))) := rfl
  have hRpos : 0 < rateMain q δ T := by
    rw [hRmain]
    have h1 : 1 / (T * log (q * T / (2 * π))) < rateInv δ T := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    linarith
  -- the elementary integrals over (T, oo)
  obtain ⟨hI1int, hI1val⟩ := exp_shift_Ioi (T := T) hR1pos
  obtain ⟨hI2int, hI2val⟩ := mul_exp_shift_Ioi (T := T) hR1pos
  -- the three pieces of the majorant
  set FA : ℝ → ℝ := fun t => (bookEnv δ T * (log (q * T / (2 * π)) / (2 * π))) *
    exp (-rateInv δ T * (t - T)) with hFA
  set FB : ℝ → ℝ := fun t => (bookEnv δ T * (1 / (2 * π * T))) *
    ((t - T) * exp (-rateInv δ T * (t - T))) with hFB
  set FC : ℝ → ℝ := fun t => (bookEnv δ T * (1 / (4 * T))) *
    exp (-rateInv δ T * (t - T)) with hFC
  have hFAint : IntegrableOn FA (Set.Ioi T) := by
    have h := hI1int.const_mul (bookEnv δ T * (log (q * T / (2 * π)) / (2 * π)))
    simpa only [hFA, IntegrableOn] using h
  have hFBint : IntegrableOn FB (Set.Ioi T) := by
    have h := hI2int.const_mul (bookEnv δ T * (1 / (2 * π * T)))
    simpa only [hFB, IntegrableOn] using h
  have hFCint : IntegrableOn FC (Set.Ioi T) := by
    have h := hI1int.const_mul (bookEnv δ T * (1 / (4 * T)))
    simpa only [hFC, IntegrableOn] using h
  have hAval : (∫ t in Set.Ioi T, FA t) =
      bookEnv δ T * (log (q * T / (2 * π)) / (2 * π)) * (1 / rateInv δ T) := by
    simp only [hFA]
    rw [integral_const_mul, hI1val]
  have hBval : (∫ t in Set.Ioi T, FB t) =
      bookEnv δ T * (1 / (2 * π * T)) * (1 / rateInv δ T ^ 2) := by
    simp only [hFB]
    rw [integral_const_mul, hI2val]
  have hCval : (∫ t in Set.Ioi T, FC t) =
      bookEnv δ T * (1 / (4 * T)) * (1 / rateInv δ T) := by
    simp only [hFC]
    rw [integral_const_mul, hI1val]
  have hsplit : (fun t : ℝ => bookEnv δ T * exp (-rateInv δ T * (t - T)) *
        (log (q * T / (2 * π)) / (2 * π) + (t - T) / (2 * π * T) + 1 / (4 * T))) =
      fun t => FA t + FB t + FC t := by
    funext t
    simp only [hFA, hFB, hFC]
    ring
  have hsplit2 : (fun t : ℝ => FA t + FB t + FC t) = fun t => (FA + FB) t + FC t := rfl
  have hstep1 : (∫ t in Set.Ioi T, ((FA + FB) t + FC t)) =
      (∫ t in Set.Ioi T, (FA + FB) t) + (∫ t in Set.Ioi T, FC t) :=
    integral_add (hFAint.add hFBint) hFCint
  have hstep2 : (∫ t in Set.Ioi T, (FA + FB) t) =
      (∫ t in Set.Ioi T, FA t) + (∫ t in Set.Ioi T, FB t) :=
    integral_add hFAint hFBint
  have hCint : IntegrableOn (fun t : ℝ => bookEnv δ T * exp (-rateInv δ T * (t - T)) *
        (log (q * T / (2 * π)) / (2 * π) + (t - T) / (2 * π * T) + 1 / (4 * T)))
      (Set.Ioi T) := by
    rw [hsplit]
    exact (hFAint.add hFBint).add hFCint
  -- the pointwise bound
  have hpt : ∀ t ∈ Set.Ioi T, bookEnv δ t * TailIntegral123.countDensity q t ≤
      bookEnv δ T * exp (-rateInv δ T * (t - T)) *
        (log (q * T / (2 * π)) / (2 * π) + (t - T) / (2 * π * T) + 1 / (4 * T)) := by
    intro t ht
    have hle : T ≤ t := ht.le
    have hmaj : bookEnv δ t ≤ bookEnv δ T * exp (-rateInv δ T * (t - T)) :=
      bookEnv_le_majorant δ T (rateInv δ T) hδ hT0 hR1eq hle
    have hden := countDensity_le_majorant q hT0 hle
    have hden' : TailIntegral123.countDensity q t ≤
        log (q * T / (2 * π)) / (2 * π) + (t - T) / (2 * π * T) + 1 / (4 * T) := by
      have e : (1 / (2 * π)) * (log (q * T / (2 * π)) + (t - T) / T) + 1 / (4 * T) =
          log (q * T / (2 * π)) / (2 * π) + (t - T) / (2 * π * T) + 1 / (4 * T) := by
        field_simp
      linarith
    have hC0 : 0 ≤ log (q * T / (2 * π)) / (2 * π) + (t - T) / (2 * π * T) + 1 / (4 * T) := by
      have h1 : 0 ≤ log (q * T / (2 * π)) / (2 * π) := by positivity
      have h2 : 0 ≤ (t - T) / (2 * π * T) := by
        apply div_nonneg _ (by positivity)
        linarith
      have h3 : 0 ≤ 1 / (4 * T) := by positivity
      linarith
    have hphi0 : 0 ≤ bookEnv δ t := (bookEnv_pos_s16 δ hδ (hT0.trans ht)).le
    calc bookEnv δ t * TailIntegral123.countDensity q t
        ≤ bookEnv δ t * (log (q * T / (2 * π)) / (2 * π) + (t - T) / (2 * π * T) + 1 / (4 * T)) :=
          mul_le_mul_of_nonneg_left hden' hphi0
      _ ≤ (bookEnv δ T * exp (-rateInv δ T * (t - T))) *
            (log (q * T / (2 * π)) / (2 * π) + (t - T) / (2 * π * T) + 1 / (4 * T)) :=
          mul_le_mul_of_nonneg_right hmaj hC0
      _ = bookEnv δ T * exp (-rateInv δ T * (t - T)) *
            (log (q * T / (2 * π)) / (2 * π) + (t - T) / (2 * π * T) + 1 / (4 * T)) := rfl
  -- integrability of the left side
  have hLint : IntegrableOn (fun t : ℝ => bookEnv δ t * TailIntegral123.countDensity q t)
      (Set.Ioi T) := by
    refine bookEnv_integrable_hc q δ T hδ (max_le ?_ hT40)
    have hpi1 : (1 : ℝ) ≤ π := by linarith
    nlinarith
  have hmono := setIntegral_mono_on hLint hCint measurableSet_Ioi hpt
  -- the value of the integral of the majorant
  have hval : (∫ t in Set.Ioi T, bookEnv δ T * exp (-rateInv δ T * (t - T)) *
        (log (q * T / (2 * π)) / (2 * π) + (t - T) / (2 * π * T) + 1 / (4 * T))) =
      bookEnv δ T * (log (q * T / (2 * π)) / (2 * π)) * (1 / rateInv δ T) +
        bookEnv δ T * (1 / (2 * π * T)) * (1 / rateInv δ T ^ 2) +
        bookEnv δ T * (1 / (4 * T)) * (1 / rateInv δ T) := by
    rw [hsplit, hsplit2, hstep1, hstep2, hAval, hBval, hCval]
  -- the sharp rate comparison
  have hcmp : bookEnv δ T * (log (q * T / (2 * π)) / (2 * π)) * (1 / rateInv δ T) +
      bookEnv δ T * (1 / (2 * π * T)) * (1 / rateInv δ T ^ 2) ≤
      bookEnv δ T * (log (q * T / (2 * π)) / (2 * π * rateMain q δ T)) := by
    have hrec := rate_recip_le hR1pos hL0 hT0 hRmain hRpos
    have hphi0 : 0 ≤ bookEnv δ T := (bookEnv_pos_s16 δ hδ hT0).le
    have hm := mul_le_mul_of_nonneg_left hrec
      (div_nonneg hphi0 (by positivity : (0 : ℝ) ≤ 2 * π))
    have e1 : (bookEnv δ T / (2 * π)) *
        (log (q * T / (2 * π)) / rateInv δ T + 1 / (T * rateInv δ T ^ 2)) =
        bookEnv δ T * (log (q * T / (2 * π)) / (2 * π)) * (1 / rateInv δ T) +
          bookEnv δ T * (1 / (2 * π * T)) * (1 / rateInv δ T ^ 2) := by
      field_simp
    have e2 : (bookEnv δ T / (2 * π)) *
        (log (q * T / (2 * π)) / rateMain q δ T) =
        bookEnv δ T * (log (q * T / (2 * π)) / (2 * π * rateMain q δ T)) := by
      field_simp
    rw [e1, e2] at hm
    exact hm
  have hfold : bookEnv δ T * (log (q * T / (2 * π)) / (2 * π * rateMain q δ T)) +
      bookEnv δ T * (1 / (4 * T)) * (1 / rateInv δ T) =
      bookEnv δ T * (log (q * T / (2 * π)) / (2 * π * rateMain q δ T) +
        1 / (4 * T * rateInv δ T)) := by
    field_simp
  calc (∫ t in Set.Ioi T, bookEnv δ t * TailIntegral123.countDensity q t)
      ≤ ∫ t in Set.Ioi T, bookEnv δ T * exp (-rateInv δ T * (t - T)) *
          (log (q * T / (2 * π)) / (2 * π) + (t - T) / (2 * π * T) + 1 / (4 * T)) := hmono
    _ = bookEnv δ T * (log (q * T / (2 * π)) / (2 * π)) * (1 / rateInv δ T) +
          bookEnv δ T * (1 / (2 * π * T)) * (1 / rateInv δ T ^ 2) +
          bookEnv δ T * (1 / (4 * T)) * (1 / rateInv δ T) := hval
    _ ≤ bookEnv δ T * (log (q * T / (2 * π)) / (2 * π * rateMain q δ T)) +
          bookEnv δ T * (1 / (4 * T)) * (1 / rateInv δ T) := by linarith
    _ = bookEnv δ T * (log (q * T / (2 * π)) / (2 * π * rateMain q δ T) +
        1 / (4 * T * rateInv δ T)) := hfold


/-- PROVED. P0014 page 41, display 4.36, from below: the exponential tail integral of display
4.35 is at least e^(-0.1598 T) log(q T / 2 pi) / (2 pi 0.1598), for T >= 100. The density is at
least log(q T / 2 pi) / 2 pi on (T, oo), and the integral of e^(-0.1598 t) over (T, oo) is
e^(-0.1598 T) / 0.1598, Mathlib `integral_exp_mul_Ioi`. -/
theorem expTail_lower (q : ℕ) [NeZero q] (T : ℝ) (hT : 100 ≤ T) :
    exp (-0.1598 * T) * log (q * T / (2 * π)) / (2 * π * 0.1598) ≤
      TailIntegral123.expTailIntegral q T := by
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hb : ∀ t, T ≤ t → |TailIntegral123.countDensity q t| ≤ ((q : ℝ) + 8) * t ^ 2 :=
    fun t ht => Prep1121TailRepair.countDensity_bound q (hT1.trans ht)
  have h0 := (Prep1121TailRepair.integrable_env_mul 0 hT1 _
    (Prep1121TailRepair.continuousOn_countDensity q hT1) hb).1
  have e0 : (fun t => Prep1121TailRepair.tailEnv 0 t * TailIntegral123.countDensity q t) =
      fun t => exp (-0.1598 * t) * TailIntegral123.countDensity q t := by
    funext t
    simp [Prep1121TailRepair.tailEnv]
  rw [e0] at h0
  have hD : ∀ t, T ≤ t →
      1 / (2 * π) * log (q * T / (2 * π)) ≤ TailIntegral123.countDensity q t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hmono : 1 / (2 * π) * log (q * T / (2 * π)) ≤ 1 / (2 * π) * log (q * t / (2 * π)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply log_le_log (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h4 : 0 ≤ 1 / (4 * t) := by positivity
    unfold TailIntegral123.countDensity
    linarith
  have hi := integrableOn_exp_mul_Ioi (a := -0.1598) (by norm_num) T
  have hm := setIntegral_mono_on (hi.mul_const (1 / (2 * π) * log (q * T / (2 * π)))) h0
    measurableSet_Ioi (fun t ht => mul_le_mul_of_nonneg_left (hD t ht.le) (exp_pos _).le)
  rw [integral_mul_const, integral_exp_mul_Ioi (by norm_num) T] at hm
  unfold TailIntegral123.expTailIntegral
  refine le_trans (le_of_eq ?_) hm
  ring

/-- PROVED. Transplanted from `S16GaussTail.hasDerivAt_K` (a later pass in the same folder, which
imports this file, so it cannot be imported here): the antiderivative of the Gaussian integrand,
-K(t) with K(t) = - e^(-a t^2) (1/(2 a t) - 1/(4 a^2 t^3)), has derivative
e^(-a x^2) (1 - 3/(4 a^2 x^4)) at x above 0. The function is written out as a lambda, since a new
`def` is not allowed here. -/
private theorem hasDerivAt_gaussTail {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => -(exp (-a * t ^ 2) * ((2 * a * t)⁻¹ - (4 * a ^ 2 * t ^ 3)⁻¹)))
      (exp (-a * x ^ 2) * (1 - 3 / (4 * a ^ 2 * x ^ 4))) x := by
  have h1 := ((hasDerivAt_pow 2 x).const_mul (-a)).exp
  have h2 := ((hasDerivAt_id' x).const_mul (2 * a)).inv (by positivity)
  have h3 := ((hasDerivAt_pow 3 x).const_mul (4 * a ^ 2)).inv (by positivity)
  have h := (h1.mul (h2.sub h3)).neg
  show HasDerivAt (fun t => -(exp (-a * t ^ 2) * ((2 * a * t)⁻¹ - (4 * a ^ 2 * t ^ 3)⁻¹))) _ x
  refine HasDerivAt.congr_deriv h ?_
  have hx' := hx.ne'
  have ha' := ha.ne'
  simp only [Pi.sub_apply, Pi.inv_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
  field_simp
  ring

/-- PROVED. Transplanted from `S16GaussTail.K_tendsto`: the antiderivative above tends to 0. -/
private theorem tendsto_gaussTail {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto
      (fun t : ℝ => -(exp (-a * t ^ 2) * ((2 * a * t)⁻¹ - (4 * a ^ 2 * t ^ 3)⁻¹)))
      Filter.atTop (nhds 0) := by
  have hsq : Filter.Tendsto (fun t : ℝ => a * t ^ 2) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by norm_num)).const_mul_atTop ha
  have hneg : Filter.Tendsto (fun t : ℝ => -(a * t ^ 2)) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp hsq
  have h1 : Filter.Tendsto (fun t : ℝ => exp (-a * t ^ 2)) Filter.atTop (nhds 0) := by
    have e : (fun t : ℝ => exp (-a * t ^ 2)) = fun t => exp (-(a * t ^ 2)) := by
      funext t
      congr 1
      ring
    rw [e]
    exact tendsto_exp_atBot.comp hneg
  have h2a : Filter.Tendsto (fun t : ℝ => (2 * a * t)⁻¹) Filter.atTop (nhds 0) :=
    Filter.Tendsto.comp tendsto_inv_atTop_zero (Filter.Tendsto.const_mul_atTop (by positivity) Filter.tendsto_id)
  have h2b : Filter.Tendsto (fun t : ℝ => (4 * a ^ 2 * t ^ 3)⁻¹) Filter.atTop (nhds 0) :=
    Filter.Tendsto.comp tendsto_inv_atTop_zero
      ((Filter.tendsto_pow_atTop (by norm_num)).const_mul_atTop (by positivity))
  have h := (h1.mul (h2a.sub h2b)).neg
  have h0 : -((0 : ℝ) * (0 - 0)) = 0 := by norm_num
  rw [h0] at h
  exact h

/-- PROVED. Transplanted from `S16GaussTail.gauss_tail_lower`: for a above 0, T above 0 and a T^2
at least 1, the integral of e^(-a t^2) over (T, oo) is at least
e^(-a T^2) (1 - 1/(2 a T^2)) / (2 a T), by one integration by parts. -/
private theorem gauss_tail_lower {a T : ℝ} (ha : 0 < a) (hT : 0 < T) (haT : 1 ≤ a * T ^ 2) :
    exp (-a * T ^ 2) * ((1 - 1 / (2 * a * T ^ 2)) / (2 * a * T)) ≤
      ∫ t in Set.Ioi T, exp (-a * t ^ 2) := by
  have hpos : ∀ x ∈ Set.Ioi T,
      0 ≤ exp (-a * x ^ 2) * (1 - 3 / (4 * a ^ 2 * x ^ 4)) := by
    intro x hx
    have hx0 : 0 < x := hT.trans hx
    have hTx : T ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hT.le (le_of_lt hx) 2
    have hax : 1 ≤ a * x ^ 2 := haT.trans (mul_le_mul_of_nonneg_left hTx ha.le)
    have hsq : 1 ≤ (a * x ^ 2) ^ 2 := one_le_pow₀ hax
    have h4 : 3 / (4 * a ^ 2 * x ^ 4) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    exact mul_nonneg (exp_pos _).le (by linarith)
  have hcont : ContinuousWithinAt
      (fun t : ℝ => -(exp (-a * t ^ 2) * ((2 * a * t)⁻¹ - (4 * a ^ 2 * t ^ 3)⁻¹)))
      (Set.Ici T) T :=
    (hasDerivAt_gaussTail ha hT).continuousAt.continuousWithinAt
  have hd : ∀ x ∈ Set.Ioi T, HasDerivAt
      (fun t : ℝ => -(exp (-a * t ^ 2) * ((2 * a * t)⁻¹ - (4 * a ^ 2 * t ^ 3)⁻¹)))
      (exp (-a * x ^ 2) * (1 - 3 / (4 * a ^ 2 * x ^ 4))) x :=
    fun x hx => hasDerivAt_gaussTail ha (hT.trans hx)
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg hcont hd hpos (tendsto_gaussTail ha)
  have hi := integrableOn_Ioi_deriv_of_nonneg hcont hd hpos (tendsto_gaussTail ha)
  have hg : IntegrableOn (fun t : ℝ => exp (-a * t ^ 2)) (Set.Ioi T) :=
    (integrable_exp_neg_mul_sq ha).integrableOn
  have hle : (∫ x in Set.Ioi T, exp (-a * x ^ 2) * (1 - 3 / (4 * a ^ 2 * x ^ 4))) ≤
      ∫ t in Set.Ioi T, exp (-a * t ^ 2) := by
    apply setIntegral_mono_on hi hg measurableSet_Ioi
    intro x hx
    have hx0 : 0 < x := hT.trans hx
    have h3 : 0 ≤ 3 / (4 * a ^ 2 * x ^ 4) := by positivity
    have he := exp_pos (-a * x ^ 2)
    nlinarith
  rw [hint] at hle
  refine le_trans (le_of_eq ?_) hle
  have hT' := hT.ne'
  have ha' := ha.ne'
  field_simp
  ring

/-- LEAF: P0014 page 42, display 4.40, from below: with a = 0.1065 / (pi delta)^2, the Gaussian
tail integral is at least e^(-a T^2) log(q T / 2 pi) / (2 pi) times (1 - 1/(2 a T^2)) / (2 a T).
MEDIUM. Route: the density is at least log(q T / 2 pi) / 2 pi, and the integral of e^(-a t^2)
over (T, oo) is at least e^(-a T^2) (1 - 1/(2 a T^2)) / (2 a T) by one integration by parts.
Numerics: left over right at most 0.99993. -/
theorem gaussTail_lower (q : ℕ) [NeZero q] (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    exp (-(0.1065 / (π * δ) ^ 2) * T ^ 2) * (log (q * T / (2 * π)) / (2 * π)) *
        ((1 - 1 / (2 * (0.1065 / (π * δ) ^ 2) * T ^ 2)) / (2 * (0.1065 / (π * δ) ^ 2) * T)) ≤
      TailIntegral123.gaussianTailIntegral q δ T := by
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hTδ : 4 * π ^ 2 * |δ| ≤ T := (le_max_left _ _).trans hT
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hpd : 0 < (π * δ) ^ 2 := by positivity
  set a : ℝ := 0.1065 / (π * δ) ^ 2 with ha_def
  have ha : 0 < a := by positivity
  have haT : 1 ≤ a * T ^ 2 := by
    have h16 : (4 * π ^ 2 * |δ|) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hTδ 2
    have e16 : (4 * π ^ 2 * |δ|) ^ 2 = 16 * π ^ 2 * (π * δ) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
      ring
    have hpi : (9 : ℝ) ≤ π ^ 2 := by
      have := pi_gt_three
      nlinarith
    have h1 : (π * δ) ^ 2 ≤ 0.1065 * T ^ 2 := by nlinarith
    rw [ha_def, div_mul_eq_mul_div, le_div_iff₀ hpd]
    linarith
  have hm0 : 0 ≤ log (q * T / (2 * π)) / (2 * π) := by
    have h1 : (1 : ℝ) ≤ q * T / (2 * π) := by
      rw [le_div_iff₀ (by positivity)]
      have := pi_le_four
      nlinarith
    exact div_nonneg (log_nonneg h1) (by positivity)
  have hD : ∀ t, T ≤ t →
      log (q * T / (2 * π)) / (2 * π) ≤ TailIntegral123.countDensity q t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hmono : log (q * T / (2 * π)) ≤ log (q * t / (2 * π)) := by
      apply log_le_log (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left ht (by linarith)
    have h4 : 0 ≤ 1 / (4 * t) := by positivity
    have e : log (q * t / (2 * π)) / (2 * π) = 1 / (2 * π) * log (q * t / (2 * π)) := by ring
    have hdiv : log (q * T / (2 * π)) / (2 * π) ≤ log (q * t / (2 * π)) / (2 * π) :=
      div_le_div_of_nonneg_right hmono (by positivity)
    unfold TailIntegral123.countDensity
    linarith
  have hb : ∀ t, T ≤ t → |TailIntegral123.countDensity q t| ≤ ((q : ℝ) + 8) * t ^ 2 :=
    fun t ht => Prep1121TailRepair.countDensity_bound q (hT1.trans ht)
  have h0 := (Prep1121TailRepair.integrable_env_mul 0 hT1 _ 
    (Prep1121TailRepair.continuousOn_countDensity q hT1) hb).1
  have hδI := (Prep1121TailRepair.integrable_env_mul δ hT1 _ 
    (Prep1121TailRepair.continuousOn_countDensity q hT1) hb).1
  have hgD : IntegrableOn (fun t => exp (-0.1065 * (t / (π * |δ|)) ^ 2) *
      TailIntegral123.countDensity q t) (Set.Ioi T) := by
    have := hδI.sub h0
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply, Prep1121TailRepair.tailEnv, hδ, ite_false, ite_true]
    ring
  have hexp : ∀ t : ℝ, exp (-0.1065 * (t / (π * |δ|)) ^ 2) = exp (-a * t ^ 2) := by
    intro t
    congr 1
    rw [ha_def, div_pow, mul_pow, sq_abs, mul_pow]
    ring
  have hg : IntegrableOn (fun t : ℝ => exp (-a * t ^ 2)) (Set.Ioi T) :=
    (integrable_exp_neg_mul_sq ha).integrableOn
  have hmono : (∫ t in Set.Ioi T, exp (-a * t ^ 2) * (log (q * T / (2 * π)) / (2 * π))) ≤
      ∫ t in Set.Ioi T, exp (-0.1065 * (t / (π * |δ|)) ^ 2) *
        TailIntegral123.countDensity q t := by
    apply setIntegral_mono_on (hg.mul_const _) hgD measurableSet_Ioi
    intro t ht
    rw [hexp t]
    exact mul_le_mul_of_nonneg_left (hD t ht.le) (exp_pos _).le
  rw [integral_mul_const] at hmono
  have hG := gauss_tail_lower ha hT0 haT
  unfold TailIntegral123.gaussianTailIntegral
  rw [if_neg hδ]
  refine le_trans ?_ hmono
  have hstep := mul_le_mul_of_nonneg_right hG hm0
  refine le_trans (le_of_eq ?_) hstep
  ring

-- BEGIN THIS CHAT'S LEMMAS for the numeric step of P0014 Lemma 4.5: the region `r >= 3/2` of the comparison
-- `E(r) >= 0.1598` of the exponential tail, and the numeric value `E(3/2) >= 0.15981`.

/-- PROVED. The alternating Taylor polynomial of `arctan` of degree 15, whose last term is
subtracted, is a lower bound for `arctan` on `w ≥ 0`. `BookE.P17` is the matching upper bound
(its last term is added); the derivative here is `x^16/(1 + x^2) ≥ 0` of `arctan - P15`. -/
private theorem arctan_ge_poly15 {w : ℝ} (hw : 0 ≤ w) :
    w - w ^ 3 / 3 + w ^ 5 / 5 - w ^ 7 / 7 + w ^ 9 / 9 - w ^ 11 / 11 + w ^ 13 / 13 - w ^ 15 / 15 ≤
      Real.arctan w := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Real.arctan x - (x - x ^ 3 / 3 + x ^ 5 / 5 -
      x ^ 7 / 7 + x ^ 9 / 9 - x ^ 11 / 11 + x ^ 13 / 13 - x ^ 15 / 15))
      (x ^ 16 / (1 + x ^ 2)) x := by
    intro x
    have h1 := hasDerivAt_arctan x
    have h2 : HasDerivAt (fun x : ℝ => x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 -
        x ^ 11 / 11 + x ^ 13 / 13 - x ^ 15 / 15)
        (1 - x ^ 2 + x ^ 4 - x ^ 6 + x ^ 8 - x ^ 10 + x ^ 12 - x ^ 14) x := by
      have h := (((((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 3)).add
        ((hasDerivAt_pow 5 x).div_const 5)).sub ((hasDerivAt_pow 7 x).div_const 7)).add
        ((hasDerivAt_pow 9 x).div_const 9)).sub ((hasDerivAt_pow 11 x).div_const 11)).add
        ((hasDerivAt_pow 13 x).div_const 13)).sub ((hasDerivAt_pow 15 x).div_const 15)
      convert h using 1 <;> try with_reducible_and_instances rfl
      · funext y
        simp
      · push_cast
        ring
    refine HasDerivAt.congr_deriv (h1.sub h2) ?_
    have hx : (0 : ℝ) < 1 + x ^ 2 := by positivity
    field_simp
    ring
  have hdiff : Differentiable ℝ (fun x : ℝ => Real.arctan x - (x - x ^ 3 / 3 + x ^ 5 / 5 -
      x ^ 7 / 7 + x ^ 9 / 9 - x ^ 11 / 11 + x ^ 13 / 13 - x ^ 15 / 15)) :=
    fun x => (hd x).differentiableAt
  have hmono := monotone_of_deriv_nonneg hdiff (fun x => by rw [(hd x).deriv]; positivity)
  have h0 : Real.arctan 0 - (0 - 0 ^ 3 / 3 + 0 ^ 5 / 5 - 0 ^ 7 / 7 + 0 ^ 9 / 9 - 0 ^ 11 / 11 +
      0 ^ 13 / 13 - 0 ^ 15 / 15) = 0 := by norm_num
  have h := hmono hw
  simp only [h0] at h
  linarith

/-- PROVED. `arctan 0.63355174 ≥ 0.5647067`, from the degree 15 lower polynomial; value
0.56470677, and `0.63355174` is a lower bound for `√(υ(3/2)² - 1)`. -/
private theorem arctan_63355174_ge : (0.5647067 : ℝ) ≤ Real.arctan 0.63355174 := by
  have ha := arctan_ge_poly15 (w := 0.63355174) (by norm_num)
  have hp : (0.5647067 : ℝ) ≤ 0.63355174 - 0.63355174 ^ 3 / 3 + 0.63355174 ^ 5 / 5 -
      0.63355174 ^ 7 / 7 + 0.63355174 ^ 9 / 9 - 0.63355174 ^ 11 / 11 + 0.63355174 ^ 13 / 13 -
      0.63355174 ^ 15 / 15 := by norm_num
  linarith

/-- PROVED. `E(3/2) ≥ 0.15981`, value 0.15982779: `BookE.E_lower` with the witnesses
`sL = 1.80277563`, `sU = 1.80277564`, `XL = 0.63355174`, `uU = 1.18380228` for
`r = 3/2`, the arctan through `arctan_63355174_ge`. -/
private theorem three_halves_E_ge : 0.15981 ≤ BookE.E (3 / 2) := by
  have hE := BookE.E_lower (r := 3 / 2) (rL := 3 / 2) (rU := 3 / 2) (sL := 1.80277563)
    (sU := 1.80277564) (XL := 0.63355174) (uU := 1.18380228)
    (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have ha := arctan_63355174_ge
  linarith

/-- PROVED from `three_halves_E_ge` and the tangent line `rE_tangent_hc` at `r1 = 3/2`:
`E(r) ≥ 0.1598` for every `r ≥ 3/2`. The tangent gives
`r E(r) ≥ (3/2) E(3/2) + c (r - 3/2)` with `c = arccos(1/υ(3/2))/2`, so
`E(r) ≥ c + ((3/2)E(3/2) - (3/2)c)/r`, which is increasing in `r` while
`c > E(3/2)`; its infimum on `r ≥ 3/2` is `E(3/2)`. `c` is bounded below through
`BookE.arccos_inv` and `arctan_63355174_ge`. -/
private theorem E_ge_of_three_halves {r : ℝ} (hr : 3 / 2 ≤ r) : 0.1598 ≤ BookE.E r := by
  have hE15 : 0.15981 ≤ BookE.E (3 / 2) := three_halves_E_ge
  have hr0 : (0 : ℝ) < r := by linarith
  have htan := rE_tangent_hc (r1 := 3 / 2) (r2 := r) (by norm_num) hr
  -- the lower bound for c = arccos(1/υ(3/2))/2
  have hc : (0.2823533 : ℝ) ≤ arccos (1 / BookE.ups (3 / 2)) / 2 := by
    have hups : (1 : ℝ) ≤ BookE.ups (3 / 2) := by
      have h := ups_mono_hc (r0 := 0) (r := 3 / 2) (le_refl (0 : ℝ)) (by norm_num)
      have h0 : BookE.ups 0 = 1 := by
        unfold BookE.ups
        norm_num
      rwa [h0] at h
    have hups2 : BookE.ups (3 / 2) ^ 2 = (1 + Real.sqrt (1 + (3 / 2 : ℝ) ^ 2)) / 2 := by
      unfold BookE.ups
      exact Real.sq_sqrt (by positivity)
    have hs : (1.80277563 : ℝ) ≤ Real.sqrt (1 + (3 / 2 : ℝ) ^ 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.80277563)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hx2 : (0.63355174 : ℝ) ^ 2 ≤ BookE.ups (3 / 2) ^ 2 - 1 := by
      rw [hups2]
      nlinarith
    have hxle : (0.63355174 : ℝ) ≤ Real.sqrt (BookE.ups (3 / 2) ^ 2 - 1) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.63355174)]
      exact Real.sqrt_le_sqrt hx2
    have hacos := BookE.arccos_inv hups
    rw [hacos]
    have hmono := Real.arctan_le_arctan_iff.mpr hxle
    have ha := arctan_63355174_ge
    linarith
  have h1 : (3 / 2 : ℝ) * BookE.E (3 / 2) ≥ 0.239715 := by linarith
  have h2 : arccos (1 / BookE.ups (3 / 2)) / 2 * (r - 3 / 2) ≥ 0.2823533 * (r - 3 / 2) :=
    mul_le_mul_of_nonneg_right hc (by linarith)
  have h4 : r * BookE.E r ≥ 0.239715 + 0.2823533 * (r - 3 / 2) := by linarith
  have h5 : (0.239715 + 0.2823533 * (r - 3 / 2)) / r ≥ 0.1598 := by
    rw [ge_iff_le, le_div_iff₀ hr0]
    nlinarith [hr]
  have h6 : BookE.E r = r * BookE.E r / r := by
    field_simp
  rw [h6]
  exact le_trans h5 (by rw [div_le_div_iff_of_pos_right hr0]; linarith)

end LeanLab.HelfgottMajor.S16LargeNumeric

