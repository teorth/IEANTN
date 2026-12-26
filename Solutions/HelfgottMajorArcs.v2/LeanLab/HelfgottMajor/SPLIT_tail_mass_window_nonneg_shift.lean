module

public import LeanLab.HardyLittlewood1923.U1482ZeroCount
public import LeanLab.HelfgottMajor.SPLIT_tail_mass_conj_shift
public import LeanLab.HelfgottMajor.Decomp503a
public import LeanLab.HelfgottMajor.TailIntegral123
public import LeanLab.HelfgottMajor.SPLIT_tail_window_book_mellin_neg

/-!
Split of `SplitGaussian123.tail_mass_window_nonneg_shift` for positive shift.
P0014 Lemma 4.5, page 41, displays 4.33 to 4.35, via Helfgott Part IV,
Theorem 15.1 page 380, Lemma 16.9 page 431, and Lemma 16.14 pages 437 to 439.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor.SplitGaussian123
open Real MeasureTheory LeanLab.HelfgottArcs
open scoped ComplexConjugate

/-- The decreasing majorant of Helfgott Part IV, Lemma 16.14, display 16.34, page 437,
at constant 5.6. Identical to `S16LargeSide.bookEnv`, defined here to avoid an import cycle
through `Gaussian123Base`. -/
noncomputable def windowBookEnv (δ t : ℝ) : ℝ :=
  (1 + 5.6 / t) * (√(2 * π) * min 1 (√t / (2 * π * |δ|))) *
    exp (-BookE.E (t / (π * δ) ^ 2) * t)


/-! ## Helpers for this file, added in the 2026-12-04 pass

The envelope `windowBookEnv` is the book's `phi` of Part IV display 16.34. Two facts about it
are needed by the one sided partial summation `tail_window_lower_bookEnv_sum_le`: it is
nonnegative; it is antitone on `[T, oo)` for `T >= max (4 pi |delta|) 40`; and the product
`windowBookEnv delta t * countDensity q t` is integrable on `(T, oo)`.

Both are proved elsewhere in the lab but not importable here: `S16EnvMono` and `S16EnvProof`
both import `S16LargeCount`, whose closure already reaches this file through
`Gaussian123Base -> SPLIT_Gaussian123Base_tail_mass_of_corollary`, so importing either would be
a cycle. The proofs below are those two files' proofs, transplanted verbatim with `bookEnv`
renamed to `windowBookEnv`, every declaration prefixed `wtw_`, and `private` dropped so that
`#print axioms` can name them. `S16LargeCount.bookEnv_nonneg` is replaced by
`wtw_windowBookEnv_nonneg`, proved here. -/

/-- The envelope is nonnegative at positive heights. -/
theorem wtw_windowBookEnv_nonneg (δ t : ℝ) (ht : 0 < t) : 0 ≤ windowBookEnv δ t := by
  unfold windowBookEnv
  have h1 : 0 ≤ 1 + 5.6 / t := by positivity
  have h2 : 0 ≤ min 1 (√t / (2 * π * |δ|)) := le_min zero_le_one (by positivity)
  have h3 : 0 ≤ √(2 * π) := sqrt_nonneg _
  have h4 : 0 ≤ exp (-BookE.E (t / (π * δ) ^ 2) * t) := (exp_pos _).le
  exact mul_nonneg (mul_nonneg h1 (mul_nonneg h3 h2)) h4


/-! ### Transplanted antitone proof (from `S16EnvMono`) -/
/-- PROVED. Derivative of H_c(x) = ((x - c) sin x - cos x) / cos^2 x. -/
theorem wtw_H_hasDeriv_aux (c : ℝ) {x : ℝ} (hc : 0 < cos x) :
    HasDerivAt (fun y : ℝ => ((y - c) * sin y - cos y) / cos y ^ 2)
      (((1 * sin x + (x - c) * cos x - -sin x) * cos x ^ 2 -
      ((x - c) * sin x - cos x) * (2 * cos x ^ (2 - 1) * -sin x)) / (cos x ^ 2) ^ 2) x :=
  (((((hasDerivAt_id x).sub_const c).mul (hasDerivAt_sin x)).sub (hasDerivAt_cos x)).div
    ((hasDerivAt_cos x).pow 2) (by positivity))

/-- PROVED. H_c is nondecreasing on [c, pi/2): its derivative is
(x - c) cos x (cos^2 x + 2 sin^2 x) / cos^4 x. -/
theorem wtw_H_mono_aux (c : ℝ) (hc0 : 0 ≤ c) :
    MonotoneOn (fun y : ℝ => ((y - c) * sin y - cos y) / cos y ^ 2) (Set.Ico c (π / 2)) := by
  have hcos : ∀ x ∈ Set.Ico c (π / 2), 0 < cos x := fun x hx =>
    cos_pos_of_mem_Ioo ⟨by have := pi_pos; linarith [hx.1], hx.2⟩
  apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
  · intro x hx
    exact (wtw_H_hasDeriv_aux c (hcos x hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    exact (wtw_H_hasDeriv_aux c (hcos x ⟨hx.1.le, hx.2⟩)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    have hc := hcos x ⟨hx.1.le, hx.2⟩
    rw [(wtw_H_hasDeriv_aux c hc).deriv]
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
theorem wtw_ang_aux {r : ℝ} (hr : 0 < r) :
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
theorem wtw_rE_tangent_aux {r1 r2 : ℝ} (h1 : 0 < r1) (h : r1 ≤ r2) :
    arccos (1 / BookE.ups r1) / 2 * (r2 - r1) ≤ r2 * BookE.E r2 - r1 * BookE.E r1 := by
  have h2 : 0 < r2 := lt_of_lt_of_le h1 h
  obtain ⟨c1, e1, f1⟩ := wtw_ang_aux h1
  obtain ⟨c2, e2, f2⟩ := wtw_ang_aux h2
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
  have hm := wtw_H_mono_aux (arccos (1 / BookE.ups r1)) hx0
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
theorem wtw_arccos_ups_lower_aux {r : ℝ} (h0 : 0 < r) (h4 : r ≤ 4) :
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
theorem wtw_rE_mono {r1 r2 : ℝ} (h1 : 0 < r1) (h : r1 ≤ r2) :
    r1 * BookE.E r1 ≤ r2 * BookE.E r2 := by
  have ht := wtw_rE_tangent_aux h1 h
  have ha : 0 ≤ arccos (1 / BookE.ups r1) / 2 :=
    div_nonneg (arccos_nonneg _) (by norm_num)
  have hm : 0 ≤ arccos (1 / BookE.ups r1) / 2 * (r2 - r1) := mul_nonneg ha (by linarith)
  linarith

/-- LEAF: book Part IV, Lemma 16.14, proof, pages 438 and 439: for
4 pi abs delta <= a <= b <= (2 pi delta)^2, sqrt t e^(- E(r) t) with r = t / (pi delta)^2 is
no larger at b than at a. MEDIUM.
Route in the book: (log(sqrt t e^(- E(r) t)))' = 1/(2t) - g'(t) with
g'(t) t >= 0.11198 t^2 / (pi delta)^2 > 1/2, `BookL1614.decreasing_step`, where
g(t) = E(r) t and g'(t) = arccos(1/upsilon(r))/2 by the derivative of `wtw_rE_mono`.
Numerics: no failure on 20000 random triples, delta from 0.3 to 10^6. -/
theorem wtw_sqrt_exp_antitone_low (δ : ℝ) (hδ : δ ≠ 0) {a b : ℝ} (ha : 4 * π * |δ| ≤ a)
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
  have hA := wtw_rE_tangent_aux hr1 (div_le_div_of_nonneg_right hab hp.le)
  have hB := wtw_arccos_ups_lower_aux hr1 hr4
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

/-- PROVED from the LEAF `wtw_rE_mono`. For p > 0 the factor e^(- E(t/p) t) decreases in t > 0. -/
theorem wtw_exp_E_antitone {p a b : ℝ} (hp : 0 < p) (ha : 0 < a) (hab : a ≤ b) :
    exp (-BookE.E (b / p) * b) ≤ exp (-BookE.E (a / p) * a) := by
  have h := wtw_rE_mono (div_pos ha hp) (div_le_div_of_nonneg_right hab hp.le)
  have h1 : BookE.E (a / p) * a = (a / p * BookE.E (a / p)) * p := by field_simp
  have h2 : BookE.E (b / p) * b = (b / p * BookE.E (b / p)) * p := by field_simp
  have h3 := mul_le_mul_of_nonneg_right h hp.le
  apply exp_le_exp.mpr
  linarith

/-- PROVED from the LEAFs `wtw_rE_mono` and `wtw_sqrt_exp_antitone_low`. The exact statement of the
MEDIUM LEAF `S16LargeCount.windowBookEnv_antitone`: book Part IV, Lemma 16.14, page 437, last claim. -/
theorem windowBookEnv_antitone_S16 (δ T : ℝ) (hδ : δ ≠ 0) (hT : max (4 * π * |δ|) 40 ≤ T) :
    AntitoneOn (windowBookEnv δ) (Set.Ici T) := by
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
  have hk := wtw_exp_E_antitone hp ha0 hab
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
      · have hB := wtw_sqrt_exp_antitone_low δ hδ (hTδ.trans haT) hab hcb
        calc min 1 (√b / d) * exp (-BookE.E (b / (π * δ) ^ 2) * b)
            ≤ √b / d * exp (-BookE.E (b / (π * δ) ^ 2) * b) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hkb.le
          _ = (√b * exp (-BookE.E (b / (π * δ) ^ 2) * b)) / d := by ring
          _ ≤ (√a * exp (-BookE.E (a / (π * δ) ^ 2) * a)) / d :=
              div_le_div_of_nonneg_right hB hd.le
          _ = √a / d * exp (-BookE.E (a / (π * δ) ^ 2) * a) := by ring
      · have hB := wtw_sqrt_exp_antitone_low δ hδ (hTδ.trans haT) hcase.le (le_refl (d ^ 2))
        have hk2 := wtw_exp_E_antitone hp (by positivity : 0 < d ^ 2) hcb.le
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
  show windowBookEnv δ b ≤ windowBookEnv δ a
  unfold windowBookEnv
  calc (1 + 5.6 / b) * (√(2 * π) * min 1 (√b / d)) * exp (-BookE.E (b / (π * δ) ^ 2) * b)
      = (1 + 5.6 / b) * (√(2 * π) * (min 1 (√b / d) * exp (-BookE.E (b / (π * δ) ^ 2) * b))) := by
        ring
    _ ≤ (1 + 5.6 / a) * (√(2 * π) * (min 1 (√a / d) * exp (-BookE.E (a / (π * δ) ^ 2) * a))) :=
        mul_le_mul h56 (mul_le_mul_of_nonneg_left hcore hs0)
          (mul_nonneg hs0 (mul_nonneg hmb0 hkb.le)) (by positivity)
    _ = (1 + 5.6 / a) * (√(2 * π) * min 1 (√a / d)) * exp (-BookE.E (a / (π * δ) ^ 2) * a) := by
        ring


/-! ### Transplanted integrability proof (from `S16EnvProof`) -/
/-- PROVED. The function upsilon of book display 15.3 exceeds 1 at r above 0. -/
theorem wtw_ups_gt_one {r : ℝ} (hr : 0 < r) : 1 < BookE.ups r := by
  unfold BookE.ups
  have hw : 1 < √(1 + r ^ 2) := by
    rw [lt_sqrt (by norm_num)]
    nlinarith
  rw [lt_sqrt (by norm_num)]
  linarith

/-- PROVED. The function upsilon of book display 15.3 is monotone on r >= 0. -/
theorem wtw_ups_mono {r0 r : ℝ} (h0 : 0 ≤ r0) (h : r0 ≤ r) : BookE.ups r0 ≤ BookE.ups r := by
  unfold BookE.ups
  have h2 : r0 ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ h0 h 2
  apply sqrt_le_sqrt
  have h3 : √(1 + r0 ^ 2) ≤ √(1 + r ^ 2) := sqrt_le_sqrt (by linarith)
  linarith

/-- PROVED. A positive floor for E of book display 15.2: for r >= r0 > 0,
E(r) >= (1 - 1/upsilon(r0))/2. From arctan s >= sin(arctan s) = s / sqrt(1 + s^2). -/
theorem wtw_E_ge {r0 r : ℝ} (h0 : 0 < r0) (h : r0 ≤ r) :
    (1 - 1 / BookE.ups r0) / 2 ≤ BookE.E r := by
  have hr : 0 < r := lt_of_lt_of_le h0 h
  have hu0 : 1 < BookE.ups r0 := wtw_ups_gt_one h0
  have hu : 1 < BookE.ups r := wtw_ups_gt_one hr
  have hmono : BookE.ups r0 ≤ BookE.ups r := wtw_ups_mono h0.le h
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

/-- PROVED. The exact statement of the MEDIUM LEAF `S16LargeCount.windowBookEnv_integrable`: book
Part IV, Lemma 16.14, page 437, displays 16.35 and 16.36 at c = 0, finiteness only. -/
theorem windowBookEnv_integrable_S16 (q : ℕ) [NeZero q] (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π * |δ|) 40 ≤ T) :
    IntegrableOn (fun t => windowBookEnv δ t * TailIntegral123.countDensity q t) (Set.Ioi T) := by
  have hT40 : (40 : ℝ) ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hpd : 0 < (π * δ) ^ 2 := by have := pi_pos; positivity
  have hr0 : 0 < T / (π * δ) ^ 2 := div_pos hT0 hpd
  have hu0 : 1 < BookE.ups (T / (π * δ) ^ 2) := wtw_ups_gt_one hr0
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
  have hmeas : Measurable (fun t => windowBookEnv δ t * TailIntegral123.countDensity q t) := by
    unfold windowBookEnv TailIntegral123.countDensity BookE.E BookE.ups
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
  have hE : c ≤ BookE.E (t / (π * δ) ^ 2) :=
    wtw_E_ge hr0 (div_le_div_of_nonneg_right htT.le hpd.le)
  have hnn : 0 ≤ windowBookEnv δ t := wtw_windowBookEnv_nonneg δ t ht0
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
  have henv : windowBookEnv δ t ≤ 2 * √(2 * π) * exp (-c * t) := by
    unfold windowBookEnv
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
  calc windowBookEnv δ t * TailIntegral123.countDensity q t
      ≤ (2 * √(2 * π) * exp (-c * t)) * ((2 * q / c + 1) * exp (c / 2 * t)) :=
        mul_le_mul henv (hdle.trans hexp2) hdnn (by positivity)
    _ = 2 * √(2 * π) * (2 * q / c + 1) * exp (-(c / 2) * t) := by
        rw [← hcomb]
        ring


/-- LEAF. Class HARD. Helfgott Part IV, Theorem 15.1, display 15.1, page 380,
for positive shift and negative imaginary part in the closed strip. -/
theorem tail_window_book_mellin_neg (δ : ℝ) (s : ℂ) (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1)
    (hδ : 0 < δ) (him : s.im < 0) (ht : max (4 * π * δ) 40 ≤ |s.im|) :
    ‖gaussianMellin δ s‖ ≤
      (1 + 5.6 / |s.im|) *
        (√(2 * π) * |s.im| ^ (s.re - 1 / 2) / (max (√|s.im|) (2 * π * δ)) ^ s.re) *
        exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) := by
  exact book_mellin_negative_ordinate δ s hσ0 hσ1 hδ him ht

/-- PROVED. P0014 page 41, display 4.33, with conjugate reflection across the critical line.
Convexity in the real part turns the sharp opposite-sign Mellin estimate into seven sixths
of `windowBookEnv`. -/
theorem tail_window_pair_of_mellin
    (hM : ∀ (δ : ℝ) (s : ℂ), 0 ≤ s.re → s.re ≤ 1 → 0 < δ → s.im < 0 →
      max (4 * π * δ) 40 ≤ |s.im| →
      ‖gaussianMellin δ s‖ ≤
        (1 + 5.6 / |s.im|) *
          (√(2 * π) * |s.im| ^ (s.re - 1 / 2) / (max (√|s.im|) (2 * π * δ)) ^ s.re) *
          exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|))
    (δ : ℝ) (s : ℂ) (hs0 : 0 ≤ s.re) (hs1 : s.re ≤ 1)
    (hδ : 0 < δ) (him : s.im < 0) (ht : max (4 * π ^ 2 * δ) 100 ≤ |s.im|) :
    ‖gaussianMellin δ s‖ + ‖gaussianMellin δ (1 - conj s)‖ ≤
      (7 / 6) * windowBookEnv δ |s.im| := by
  let t := |s.im|
  let v := 2 * π * δ
  let m := max (√t) v
  have ht100 : 100 ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 < t := by linarith
  have htδ : 4 * π ^ 2 * δ ≤ t := (le_max_left _ _).trans ht
  have hv : 0 < v := by dsimp [v]; positivity
  have hsqrt : 0 < √t := sqrt_pos.mpr ht0
  have hmp : 0 < m := lt_max_of_lt_left hsqrt
  have hst : √t ≤ t / 6 := by
    have h10 : (10 : ℝ) ≤ √t := le_sqrt_of_sq_le (by linarith)
    have hsq : (√t) ^ 2 = t := sq_sqrt ht0.le
    nlinarith only [h10, hsq, mul_nonneg (show 0 ≤ √t - 10 by linarith) hsqrt.le]
  have hvt : v ≤ t / 6 := by
    have hp : 0 ≤ π * δ := by positivity
    dsimp [v]
    nlinarith only [htδ, mul_nonneg (show 0 ≤ π - 3 by linarith [pi_gt_three]) hp]
  have hm : m ≤ t / 6 := max_le hst hvt
  let x := t / m
  have hx : 6 ≤ x := by
    change _ ≤ t / m
    rw [le_div_iff₀ hmp]
    linarith
  have hcase : max (4 * π * δ) 40 ≤ t := by
    have hp : 0 ≤ π * δ := by positivity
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
  have h1 := hM δ s hs0 hs1 hδ him hcase
  change ‖gaussianMellin δ s‖ ≤
    (1 + 5.6 / t) * (√(2 * π) * t ^ (s.re - 1 / 2) / m ^ s.re) * Z at h1
  rw [hform] at h1
  have hre : (1 - conj s).re = 1 - s.re := by simp
  have him' : (1 - conj s).im = s.im := by simp
  have h2 := hM δ (1 - conj s) (by rw [hre]; linarith) (by rw [hre]; linarith) hδ
    (by rwa [him']) (by rwa [him'])
  rw [hre, him'] at h2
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
  have henv : windowBookEnv δ t = C * x := by
    unfold windowBookEnv
    rw [abs_of_pos hδ]
    change (1 + 5.6 / t) * (√(2 * π) * min 1 (√t / v)) * Z = C * x
    rw [hmin]
    dsimp only [C, x]
    have htm : √t / m = (t / m) / √t := by
      field_simp
      exact sq_sqrt ht0.le
    rw [htm]
    ring
  change _ ≤ (7 / 6) * windowBookEnv δ t
  rw [henv]
  calc
    _ ≤ C * (x ^ s.re + x ^ (1 - s.re)) := by linarith only [h1, h2]
    _ ≤ C * (1 + x) := mul_le_mul_of_nonneg_left hsum hC
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (show 1 + x ≤ (7 / 6 : ℝ) * x by linarith) hC
      linarith only [h]

open LeanLab.HardyLittlewood1923 in
/-- PROVED. P0014 page 41, display 4.33. Conjugate reflection across the critical line
is a multiplicity-preserving involution on the lower half-plane zero window. -/
theorem tail_window_neg_conj_pair {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ) (n : ℕ) :
    2 * (∑ ρ ∈ ((ZeroCount1623.stripZeros_finite χ n).toFinset.filter
        (fun ρ => T < |ρ.im|)).filter (fun ρ => ¬ 0 ≤ ρ.im), mellinMassTerm χ δ ρ) =
      ∑ ρ ∈ ((ZeroCount1623.stripZeros_finite χ n).toFinset.filter
        (fun ρ => T < |ρ.im|)).filter (fun ρ => ¬ 0 ≤ ρ.im),
        (ZeroCount1623.mult χ ρ : ℝ) *
          (‖gaussianMellin δ ρ‖ + ‖gaussianMellin δ (1 - conj ρ)‖) := by
  classical
  let W := ((ZeroCount1623.stripZeros_finite χ n).toFinset.filter
    (fun ρ => T < |ρ.im|)).filter (fun ρ => ¬ 0 ≤ ρ.im)
  have hχi : χ⁻¹.IsPrimitive := by
    simpa only [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv] using hχ
  have hq : q = 1 ∨ χ ≠ 1 := by
    by_cases h : q = 1
    · exact Or.inl h
    · exact Or.inr (fun hc => h (by
        simpa [DirichletCharacter.isPrimitive_def, hc, DirichletCharacter.conductor_one] using
          (show χ.conductor = q from hχ).symm))
  have hi : q = 1 ∨ χ⁻¹ ≠ 1 := hq.imp_right (fun h => inv_ne_one.mpr h)
  let σ : ℂ → ℂ := fun z => 1 - conj z
  have hinv (z : ℂ) : σ (σ z) = z := by
    dsimp [σ]; simp
  have hmem (ρ : ℂ) (hρ : ρ ∈ W) : σ ρ ∈ W := by
    obtain ⟨h1, hneg⟩ := Finset.mem_filter.mp hρ
    obtain ⟨h2, hT⟩ := Finset.mem_filter.mp h1
    have hs := (ZeroCount1623.stripZeros_finite χ n).mem_toFinset.mp h2
    have href := U1479.reflect_zero hχ ⟨hs.1, hs.2.1, hs.2.2.1⟩
    have hne : 1 - ρ ≠ 1 := by
      intro he
      have hre := congrArg Complex.re he
      simp at hre
      linarith [hs.2.1]
    have hL : DirichletCharacter.LFunction χ (σ ρ) = 0 := by
      have hc := ZeroCount1623.LFunction_inv_conj χ⁻¹ hne
      rw [inv_inv, href.1, map_zero] at hc
      have hconj : conj (1 - ρ) = σ ρ := by simp [σ]
      rwa [hconj] at hc
    have hre : (σ ρ).re = 1 - ρ.re := by simp [σ]
    have him : (σ ρ).im = ρ.im := by simp [σ]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · exact (ZeroCount1623.stripZeros_finite χ n).mem_toFinset.mpr
        ⟨hL, by rw [hre]; linarith [hs.2.2.1], by rw [hre]; linarith [hs.2.1],
          by rw [him]; exact hs.2.2.2⟩
    · rwa [him]
    · rwa [him]
  have hmult (ρ : ℂ) (hρ : ρ ∈ W) :
      ZeroCount1623.mult χ (σ ρ) = ZeroCount1623.mult χ ρ := by
    obtain ⟨h1, _⟩ := Finset.mem_filter.mp hρ
    obtain ⟨h2, _⟩ := Finset.mem_filter.mp h1
    have hs := (ZeroCount1623.stripZeros_finite χ n).mem_toFinset.mp h2
    have hne : ρ ≠ 1 := by rintro rfl; exact lt_irrefl _ hs.2.2.1
    have hne' : 1 - ρ ≠ 1 := by
      intro he
      have hre := congrArg Complex.re he
      simp at hre
      linarith [hs.2.1]
    have hconj : ZeroCount1623.mult χ (σ ρ) = ZeroCount1623.mult χ⁻¹ (1 - ρ) := by
      have hm := ZeroCount1623.mult_inv_conj χ⁻¹ hne'
      rw [inv_inv] at hm
      have heq : conj (1 - ρ) = σ ρ := by simp [σ]
      rwa [heq] at hm
    have hle1 : (ZeroCount1623.mult χ ρ : ℝ) ≤ (ZeroCount1623.mult χ⁻¹ (1 - ρ) : ℝ) :=
      U1482.mult_le_reflect hχ hs.2.1 hs.2.2.1 (U1482.L_analyticAt χ hne)
        (U1482.L_ord_ne_top χ⁻¹ hi hne')
    have hle2 : (ZeroCount1623.mult χ⁻¹ (1 - ρ) : ℝ) ≤ (ZeroCount1623.mult χ ρ : ℝ) := by
      have h := U1482.mult_le_reflect hχi
        (by simp; linarith [hs.2.2.1]) (by simp; linarith [hs.2.1])
        (U1482.L_analyticAt χ⁻¹ hne')
        (by simpa only [inv_inv, sub_sub_cancel] using U1482.L_ord_ne_top χ hq hne)
      simpa only [inv_inv, sub_sub_cancel, U1479.mult, ZeroCount1623.mult] using h
    have heqR : (ZeroCount1623.mult χ (σ ρ) : ℝ) = (ZeroCount1623.mult χ ρ : ℝ) := by
      rw [hconj]
      linarith
    exact_mod_cast heqR
  have hsum : (∑ ρ ∈ W, mellinMassTerm χ δ ρ) = ∑ ρ ∈ W, mellinMassTerm χ δ (σ ρ) := by
    refine Finset.sum_nbij' σ σ (fun ρ hρ => hmem ρ hρ) (fun ρ hρ => hmem ρ hρ)
      (fun ρ _ => hinv ρ) (fun ρ _ => hinv ρ) (fun ρ _ => by rw [hinv ρ])
  calc
    2 * (∑ ρ ∈ W, mellinMassTerm χ δ ρ)
        = (∑ ρ ∈ W, mellinMassTerm χ δ ρ) + (∑ ρ ∈ W, mellinMassTerm χ δ (σ ρ)) := by
          rw [two_mul, ← hsum]
    _ = ∑ ρ ∈ W, (mellinMassTerm χ δ ρ + mellinMassTerm χ δ (σ ρ)) :=
          (Finset.sum_add_distrib).symm
    _ = ∑ ρ ∈ W, (ZeroCount1623.mult χ ρ : ℝ) *
          (‖gaussianMellin δ ρ‖ + ‖gaussianMellin δ (1 - conj ρ)‖) := by
          apply Finset.sum_congr rfl
          intro ρ hρ
          change (ZeroCount1623.mult χ ρ : ℝ) * ‖gaussianMellin δ ρ‖ +
            (ZeroCount1623.mult χ (σ ρ) : ℝ) * ‖gaussianMellin δ (σ ρ)‖ = _
          rw [hmult ρ hρ]
          ring

/-- PROVED. P0014 page 10, display 3.3. For positive shift and positive height at least
max of 100 and 4 pi squared times delta, the same-sign Mellin transform is at most
10 to the minus 7 times exp of minus 3 tenths of the height. -/
theorem tail_window_same_sign_pointwise (δ : ℝ) (s : ℂ)
    (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1) (hδ : 0 < δ) (him : 0 < s.im)
    (ht : 100 ≤ |s.im|) (htd : 4 * π ^ 2 * δ ≤ |s.im|) :
    ‖gaussianMellin δ s‖ ≤ (1 / 10 ^ 7 : ℝ) * exp (-3 * |s.im| / 10) := by
  let t := |s.im|
  have ht100 : 100 ≤ t := ht
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hsign : 0 < δ * s.im := mul_pos hδ him
  have hbase := Decomp511a.same_sign_contour δ s hσ0 hσ1 ht hsign
  have hexp_half : exp (π / 2) / 2 ≤ 4 := by
    have h1 : exp (π / 2) ≤ exp 2 := exp_le_exp.mpr (by linarith [pi_lt_four])
    have h2 : exp 2 ≤ 8 := by
      have he := pow_le_pow_left₀ (exp_pos 1).le (by linarith [exp_one_lt_d9] : exp 1 ≤ 2.72) 2
      rw [exp_one_pow] at he
      norm_num at he
      linarith
    linarith
  have hpow : t ^ (s.re / 2) ≤ √t := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have hsqrt_ge : (10 : ℝ) ≤ √t := le_sqrt_of_sq_le (by linarith)
  have hsqrt_pos : 0 < √t := by linarith
  have hpi_sqrt : √π ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_lt_four]⟩
  have h2pi_d : 2 * π * |δ| ≤ t / 6 := by
    rw [abs_of_pos hδ]
    have hp : 0 ≤ π * δ := by positivity
    nlinarith only [htd, mul_nonneg (show 0 ≤ π - 3 by linarith [pi_gt_three]) hp]
  have hfrac : √π * (2 * π * |δ|) / √t ≤ √t / 3 := by
    rw [div_le_iff₀ hsqrt_pos]
    have hsq : √t / 3 * √t = t / 3 := by
      rw [div_mul_eq_mul_div, mul_self_sqrt ht0.le]
    rw [hsq]
    have h1 := mul_le_mul hpi_sqrt h2pi_d (by positivity) (by norm_num)
    linarith only [h1]
  have hcoeff : Decomp511a.sameCoefficient s.re t δ ≤ 4 * t := by
    unfold Decomp511a.sameCoefficient
    have h1 : 1 + √π * (2 * π * |δ|) / √t ≤ √t := by linarith
    have h2 : exp (π / 2) / 2 * t ^ (s.re / 2) ≤ 4 * √t :=
      mul_le_mul hexp_half hpow (rpow_nonneg ht0.le _) (by norm_num)
    have h3 : (exp (π / 2) / 2 * t ^ (s.re / 2)) * (1 + √π * (2 * π * |δ|) / √t) ≤
        (4 * √t) * √t :=
      mul_le_mul h2 h1 (by positivity) (by positivity)
    have hsq : 4 * √t * √t = 4 * t := by
      rw [mul_assoc, mul_self_sqrt ht0.le]
    linarith only [h3, hsq]
  have hpow25 : (5.2 * 10 ^ 8 : ℝ) ≤ exp (0.4 * t) := by
    have h25 : (25 : ℝ) ≤ 0.4 * t := by linarith
    have he := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 2)
      (by linarith [exp_one_gt_d9] : (5 / 2 : ℝ) ≤ exp 1) 25
    rw [exp_one_pow] at he
    norm_num at he
    exact (by linarith : (5.2 * 10 ^ 8 : ℝ) ≤ exp 25).trans (exp_le_exp.mpr h25)
  have hlin : t ≤ 13 * exp (0.08 * t) := by
    linarith [add_one_le_exp (0.08 * t)]
  have hexp_dom : 4 * 10 ^ 7 * t ≤ exp ((π / 4 - 3 / 10) * t) := by
    have hrate : 0.48 * t ≤ (π / 4 - 3 / 10) * t := by
      have hp : (0.48 : ℝ) ≤ π / 4 - 3 / 10 := by linarith [pi_gt_d2]
      exact mul_le_mul_of_nonneg_right hp ht0.le
    calc
      (4 * 10 ^ 7 : ℝ) * t ≤ (4 * 10 ^ 7) * (13 * exp (0.08 * t)) :=
        mul_le_mul_of_nonneg_left hlin (by norm_num)
      _ = (5.2 * 10 ^ 8) * exp (0.08 * t) := by ring
      _ ≤ exp (0.4 * t) * exp (0.08 * t) :=
        mul_le_mul_of_nonneg_right hpow25 (exp_nonneg _)
      _ = exp (0.48 * t) := by rw [← exp_add]; congr 1; ring
      _ ≤ exp ((π / 4 - 3 / 10) * t) := exp_le_exp.mpr hrate
  have hfinal : 4 * t * exp (-(π / 4) * t) ≤ (1 / 10 ^ 7 : ℝ) * exp (-3 * t / 10) := by
    have hmul := mul_le_mul_of_nonneg_right hexp_dom (exp_nonneg (-(π / 4) * t))
    have hprod : exp ((π / 4 - 3 / 10) * t) * exp (-(π / 4) * t) = exp (-3 * t / 10) := by
      rw [← exp_add]; congr 1; ring
    rw [hprod] at hmul
    linarith only [hmul]
  exact hbase.trans ((mul_le_mul_of_nonneg_right hcoeff (exp_nonneg _)).trans hfinal)

/-! ### The Abel/Stieltjes comparison, transplanted from `StieltjesCount748`

`StieltjesCount748` imports only Mathlib and is not reached by this file, so it is copied here
rather than imported, leaving the import list of this file unchanged. The two proofs are that
file's, verbatim, with the names prefixed `wtw_` and a `private` marker dropped so that
`#print axioms` can name them. -/

/-- A cumulative count bound transfers to any nonnegative decreasing weight.
The functions K and V are the primitives of the density and its weighted density. -/
theorem wtw_decreasing_weight_of_prefix_counts {ι : Type*} (h m : ι → ℝ) (f K V : ℝ → ℝ)
    (T B W : ℝ) (hm : ∀ i, 0 ≤ m i) (hh : ∀ i, T ≤ h i) (hB : 0 ≤ B)
    (hf : AntitoneOn f (Set.Ici T)) (hn : ∀ t, T ≤ t → 0 ≤ f t)
    (hK : K T = 0) (hV : V T = 0) (hW : ∀ t, T ≤ t → V t ≤ W)
    (hstep : ∀ a b, T ≤ a → a ≤ b → f b * (K b-K a) ≤ V b-V a)
    (hc : ∀ (s : Finset ι) b, T ≤ b → (∀ i ∈ s, h i ≤ b) →
      ∑ i ∈ s, m i ≤ K b+B) :
    Summable (fun i => m i*f (h i)) ∧ ∑' i, m i*f (h i) ≤ W+B*f T := by
  classical
  have centered (s : Finset ι) : ∀ b, T ≤ b → (∀ i ∈ s, h i ≤ b) →
      ∑ i ∈ s, m i*(f (h i)-f b) ≤ V b-f b*K b+B*(f T-f b) := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro b hb hs
      by_cases he : s.Nonempty
      · obtain ⟨j,hj,hmax⟩ := s.exists_max_image h he
        let a := h j
        have ha : T ≤ a := hh j
        have hab : a ≤ b := hs j hj
        have hfa := hf ha hb hab
        have old := ih (s.erase j) (Finset.erase_ssubset hj) a ha
          (fun i hi => hmax i (Finset.mem_of_mem_erase hi))
        have eqA : ∑ i ∈ s.erase j, m i*(f (h i)-f a) = ∑ i ∈ s, m i*(f (h i)-f a) := by
          rw [← Finset.sum_erase_add _ _ hj]
          simp [a]
        rw [eqA] at old
        have mass := mul_le_mul_of_nonneg_right (hc s a ha hmax) (sub_nonneg.mpr hfa)
        have split : ∑ i ∈ s, m i*(f (h i)-f b) =
            (∑ i ∈ s, m i*(f (h i)-f a))+(∑ i ∈ s,m i)*(f a-f b) := by
          rw [Finset.sum_mul,← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun i _ => by ring)
        rw [split]
        linarith only [old,mass,hstep a b ha hab]
      · rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty]
        have e := hstep T b le_rfl hb
        rw [hK,hV,sub_zero,sub_zero] at e
        linarith only [e,mul_nonneg hB (sub_nonneg.mpr (hf (by simp) hb hb))]
  have finite (s : Finset ι) : ∑ i ∈ s, m i*f (h i) ≤ W+B*f T := by
    by_cases ne : s.Nonempty
    · obtain ⟨j,hj,hmax⟩ := s.exists_max_image h ne
      have top := hh j
      have a := centered s (h j) top hmax
      have c := mul_le_mul_of_nonneg_right (hc s (h j) top hmax) (hn _ top)
      have e : ∑ i ∈ s, m i*(f (h i)-f (h j)) =
          (∑ i ∈ s, m i*f (h i))-(∑ i ∈ s,m i)*f (h j) := by
        simp only [mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]
      rw [e] at a
      linarith only [a,c,hW _ top]
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.sum_empty]
      linarith only [hV,hW T le_rfl,mul_nonneg hB (hn T le_rfl)]
  have hs := summable_of_sum_le (fun i => mul_nonneg (hm i) (hn _ (hh i))) finite
  exact ⟨hs,hs.tsum_le_of_sum_le finite⟩

/-- Transfer a finite cumulative count bound to the full weighted tail integral. -/
theorem wtw_decreasing_weight_of_integral_counts {ι : Type*} (h m : ι → ℝ) (f D : ℝ → ℝ)
    (T B : ℝ) (hm : ∀ i, 0 ≤ m i) (hh : ∀ i, T ≤ h i) (hB : 0 ≤ B)
    (hf : AntitoneOn f (Set.Ici T)) (hn : ∀ t, T ≤ t → 0 ≤ f t) (hd : ∀ t, T ≤ t → 0 ≤ D t)
    (hi : ∀ a b, T ≤ a → a ≤ b → IntervalIntegrable D volume a b)
    (hw : IntegrableOn (fun t => f t*D t) (Set.Ioi T))
    (hc : ∀ (s : Finset ι) b, T ≤ b → (∀ i ∈ s, h i ≤ b) →
      ∑ i ∈ s,m i ≤ (∫ t in T..b,D t)+B) :
    Summable (fun i => m i*f (h i)) ∧
      ∑' i, m i*f (h i) ≤ (∫ t in Set.Ioi T,f t*D t)+B*f T := by
  let K := fun b => ∫ t in T..b,D t
  let V := fun b => ∫ t in T..b,f t*D t
  have wi (a b : ℝ) (ha : T ≤ a) (hab : a ≤ b) :
      IntervalIntegrable (fun t => f t*D t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (hw.mono_set (fun _ hx => lt_of_le_of_lt ha hx.1))
  apply wtw_decreasing_weight_of_prefix_counts h m f K V T B _ hm hh hB hf hn
    (by simp [K]) (by simp [V]) _ _ hc
  · intro b hb
    rw [show V b = ∫ t in Set.Ioc T b,f t*D t from intervalIntegral.integral_of_le hb]
    apply setIntegral_mono_set hw _ (Filter.Eventually.of_forall (fun _ hx => hx.1))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (hn t ht.le) (hd t ht.le)
  · intro a b ha hab
    have ke := intervalIntegral.integral_add_adjacent_intervals (hi T a le_rfl ha) (hi a b ha hab)
    have ve := intervalIntegral.integral_add_adjacent_intervals (wi T a le_rfl ha) (wi a b ha hab)
    change f b*((∫ t in T..b,D t)-(∫ t in T..a,D t)) ≤
      (∫ t in T..b,f t*D t)-(∫ t in T..a,f t*D t)
    rw [← ke, ← ve, add_sub_cancel_left,add_sub_cancel_left,← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab ((hi a b ha hab).const_mul _) (wi a b ha hab)
      (fun t ht => mul_le_mul_of_nonneg_right (hf (ha.trans ht.1) (ha.trans hab) ht.2) (hd t (ha.trans ht.1)))

/-! ### Analytic helpers for the one sided summation -/

/-- `bookMain` has the density of `countDensity` less `1/(4t)` as its derivative. -/
theorem wtw_hasDerivAt_bookMain (q : ℕ) [NeZero q] {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => ZeroCount1623.bookMain q t)
      (TailIntegral123.countDensity q x - 1 / (4 * x)) x := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hqx : (0 : ℝ) < (q : ℝ) * x / (2 * π * Real.exp 1) := by positivity
  have hlin : HasDerivAt (fun t : ℝ => (q : ℝ) * t / (2 * π * Real.exp 1))
      ((q : ℝ) / (2 * π * Real.exp 1)) x := by
    have h := ((hasDerivAt_id x).const_mul (q : ℝ)).div_const (2 * π * Real.exp 1)
    simpa only [id, mul_one] using h
  have hlog : HasDerivAt (fun t : ℝ => Real.log ((q : ℝ) * t / (2 * π * Real.exp 1)))
      (1 / x) x := by
    convert hlin.log hqx.ne' using 1 <;> try with_reducible_and_instances rfl
    field_simp
  have hid : HasDerivAt (fun t : ℝ => t / (2 * π)) (1 / (2 * π)) x :=
    (hasDerivAt_id x).div_const (2 * π)
  have hloge : Real.log ((q : ℝ) * x / (2 * π * Real.exp 1)) =
      Real.log ((q : ℝ) * x / (2 * π)) - 1 := by
    have h1 : (q : ℝ) * x / (2 * π * Real.exp 1) = ((q : ℝ) * x / (2 * π)) / Real.exp 1 := by
      field_simp
    rw [h1, Real.log_div (by positivity) he.ne', Real.log_exp]
  have hval : 1 / (2 * π) * Real.log ((q : ℝ) * x / (2 * π * Real.exp 1)) +
      x / (2 * π) * (1 / x) =
      TailIntegral123.countDensity q x - 1 / (4 * x) := by
    rw [hloge]
    unfold TailIntegral123.countDensity
    field_simp
    ring
  unfold ZeroCount1623.bookMain
  exact HasDerivAt.congr_deriv (hid.mul hlog) hval

/-- The density of display 4.35 is nonnegative from height `100` on. -/
theorem wtw_countDensity_nonneg (q : ℕ) [NeZero q] {t : ℝ} (ht : 100 ≤ t) :
    0 ≤ TailIntegral123.countDensity q t := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have ht0 : (0 : ℝ) < t := by linarith
  have h1 : (1 : ℝ) ≤ (q : ℝ) * t / (2 * π) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pi_lt_four]
  unfold TailIntegral123.countDensity
  have h2 : 0 ≤ Real.log ((q : ℝ) * t / (2 * π)) := Real.log_nonneg h1
  have h3 : 0 ≤ (1 : ℝ) / (2 * π) * Real.log ((q : ℝ) * t / (2 * π)) :=
    mul_nonneg (by positivity) h2
  have h4 : 0 ≤ (1 : ℝ) / (4 * t) := by positivity
  linarith

/-- The density is continuous on `[T, oo)` for positive `T`. -/
theorem wtw_countDensity_continuousOn (q : ℕ) [NeZero q] {T : ℝ} (hT : 0 < T) :
    ContinuousOn (fun t : ℝ => TailIntegral123.countDensity q t) (Set.Ici T) := by
  have h2 : ContinuousOn (fun t : ℝ => Real.log ((q : ℝ) * t / (2 * π))) (Set.Ici T) := by
    refine ContinuousOn.log (by fun_prop) ?_
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le hT ht
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    positivity
  have h3 : ContinuousOn (fun t : ℝ => (1 / (2 * π)) * Real.log ((q : ℝ) * t / (2 * π)))
      (Set.Ici T) := h2.const_mul _
  have h4 : ContinuousOn (fun t : ℝ => 1 / (4 * t)) (Set.Ici T) := by
    refine ContinuousOn.div continuousOn_const (by fun_prop) ?_
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le hT ht
    positivity
  refine (h3.add h4).congr (fun t _ => ?_)
  simp only [Pi.add_apply]
  unfold TailIntegral123.countDensity
  ring

/-- The primitive of the density used in the one sided summation. -/
theorem wtw_hasDerivAt_main_add_log (q : ℕ) [NeZero q] {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => ZeroCount1623.bookMain q t + 1 / 4 * Real.log t)
      (TailIntegral123.countDensity q x) x := by
  have h1 := wtw_hasDerivAt_bookMain q hx
  have h2 : HasDerivAt (fun t : ℝ => 1 / 4 * Real.log t) (1 / 4 * x⁻¹) x :=
    (Real.hasDerivAt_log hx.ne').const_mul (1 / 4)
  have h3 := h1.add h2
  convert h3 using 1 <;> try with_reducible_and_instances rfl
  rw [one_div]
  ring

/-- Right limit passage for a continuous bounding function. -/
theorem wtw_le_of_forall_gt {a t : ℝ} {g : ℝ → ℝ} (hg : ContinuousAt g t)
    (h : ∀ t', t < t' → a ≤ g t') : a ≤ g t := by
  have h1 : Filter.Tendsto g (nhdsWithin t (Set.Ioi t)) (nhds (g t)) :=
    hg.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto h1 (eventually_nhdsWithin_of_forall (fun x hx => h x hx))

/-- `bookMain` is continuous at every positive height. -/
theorem wtw_continuousAt_bookMain (q : ℕ) [NeZero q] {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun x => ZeroCount1623.bookMain q x) t :=
  (wtw_hasDerivAt_bookMain q ht).continuousAt

/-- The interval integral of the density is the increment of `bookMain + (log t)/4`. -/
theorem wtw_intervalIntegral_countDensity (q : ℕ) [NeZero q] {T b : ℝ} (hT : 0 < T) (hTb : T ≤ b) :
    (∫ t in T..b, TailIntegral123.countDensity q t) =
      (ZeroCount1623.bookMain q b + 1 / 4 * Real.log b) -
        (ZeroCount1623.bookMain q T + 1 / 4 * Real.log T) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => ZeroCount1623.bookMain q t + 1 / 4 * Real.log t) ?_ ?_
  · intro t ht
    rw [Set.uIcc_of_le hTb] at ht
    exact wtw_hasDerivAt_main_add_log q (lt_of_lt_of_le hT ht.1)
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hTb]
    exact (wtw_countDensity_continuousOn q hT).mono (fun t ht => ht.1)

/-- The logarithmic error grows no faster than a quarter of the logarithm. -/
theorem wtw_bookError_step (q : ℕ) [NeZero q] {T b : ℝ} (hT : 0 < T) (hTb : T ≤ b) :
    ZeroCount1623.bookError q b ≤
      ZeroCount1623.bookError q T + (1 / 4 * Real.log b - 1 / 4 * Real.log T) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hb : (0 : ℝ) < b := lt_of_lt_of_le hT hTb
  have hratio : (1 : ℝ) ≤ b / T := by
    rw [le_div_iff₀ hT]
    linarith
  have hlog : Real.log (b / T) = Real.log b - Real.log T := Real.log_div hb.ne' hT.ne'
  have h0 : 0 ≤ Real.log (b / T) := Real.log_nonneg hratio
  have hqr : Real.log ((q : ℝ) * b) = Real.log (q : ℝ) + Real.log b :=
    Real.log_mul hq.ne' hb.ne'
  have hqT : Real.log ((q : ℝ) * T) = Real.log (q : ℝ) + Real.log T :=
    Real.log_mul hq.ne' hT.ne'
  unfold ZeroCount1623.bookError
  rw [hqr, hqT]
  linarith

/-! ## Pointwise pair bound for the two tail profiles (added 2026-12-07 pass)

For `t ≥ max (4 π² δ) 100` with `δ > 0` the book envelope `windowBookEnv δ t` is at most
`exp (-0.1598 t) + exp (-0.1065 (t / (π δ))²)`, the two profiles of display 4.34.
Proved via the saddle rate floor `Decomp503a.saddle_rate_lower`, monotonicity of
`BookE.E`, and a finite cell decomposition of the ratio `r = t / (π δ)²` with rational
certificates for `E` at the cell endpoints. -/

/-- `BookE.E` is monotone on the positive reals. -/
theorem wtw_E_mono : MonotoneOn BookE.E (Set.Ioi (0 : ℝ)) := by
  have hf : Monotone BookL1523.Ft := by
    apply monotone_of_deriv_nonneg
      (fun t => (BookL1523.hasDerivAt_Ft t).differentiableAt)
    intro t
    rw [(BookL1523.hasDerivAt_Ft t).deriv]
    positivity
  intro a ha b hb hab
  obtain ⟨ta, hta, hRa⟩ := BookL1523.Rt_surj (r := a) ha
  obtain ⟨tb, htb, hRb⟩ := BookL1523.Rt_surj (r := b) hb
  have hle : ta ≤ tb := by
    by_contra h
    have hlt : tb < ta := lt_of_not_ge h
    have hh := BookL1523.Rt_strictMono ⟨htb.1.le, htb.2⟩ ⟨hta.1.le, hta.2⟩ hlt
    rw [hRa, hRb] at hh
    linarith
  rw [← hRa, ← hRb, BookL1523.E_Rt hta.1 hta.2, BookL1523.E_Rt htb.1 htb.2]
  exact hf hle

/-- `(1 + x/32)^32 ≤ exp x` when `1 + x/32 ≥ 0`. -/
theorem wtw_exp_ge_pow32 (x : ℝ) (hx : 0 ≤ 1 + x / 128) :
    (1 + x / 128) ^ 128 ≤ Real.exp x := by
  have h1 : 1 + x / 128 ≤ Real.exp (x / 128) := by
    simpa only [add_comm] using Real.add_one_le_exp (x / 128)
  refine (pow_le_pow_left₀ hx h1 128).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- `exp x ≤ ((1 - x/32)^32)⁻¹` for `x ≤ 0`. -/
theorem wtw_exp_le_inv_pow32 (x : ℝ) (hx : x ≤ 0) :
    Real.exp x ≤ ((1 - x / 128) ^ 128)⁻¹ := by
  have h0 : (0:ℝ) < (1 - x / 128) ^ 128 := pow_pos (by linarith) 128
  have h1 : (1 - x / 128) ^ 128 ≤ Real.exp (-x) := by
    have h := wtw_exp_ge_pow32 (-x) (by linarith)
    have heq : (1 - x / 128 : ℝ) = 1 + (-x) / 128 := by ring
    rw [heq]; exact h
  have h2 : Real.exp x = (Real.exp (-x))⁻¹ := by
    rw [Real.exp_neg]; exact (inv_inv _).symm
  rw [h2]
  exact (inv_le_inv₀ (Real.exp_pos _) h0).mpr h1

/-- Rational lower certificate for `BookE.E` at a point. -/
theorem wtw_E_ge_cert {r0 sL sU x uU A b : ℝ} (hr : 0 < r0)
    (hsL : sL ^ 2 ≤ 1 + r0 ^ 2) (hsU0 : 0 ≤ sU) (hsU : 1 + r0 ^ 2 ≤ sU ^ 2)
    (hx : x ^ 2 ≤ (sL - 1) / 2) (hx0 : 0 ≤ x)
    (hu0 : 0 ≤ uU) (hu : (1 + sU) / 2 ≤ uU ^ 2)
    (hat : A ≤ Real.arctan x)
    (hb : b ≤ A / 2 - (uU - 1) / r0) :
    b ≤ BookE.E r0 := by
  have h := BookE.E_lower (r := r0) (rL := r0) (rU := r0) (sL := sL) (sU := sU)
    (XL := x) (uU := uU) hr le_rfl le_rfl hsL hsU0 hsU hx hu0 hu
  linarith [h, hat, hb]

/-- Generic cell lemma: with tangents at `t0` and `t1` and split point `t2`,
the two-exponential sum dominates `1.3236 * s` for all `t ≥ t0`. -/
theorem wtw_pair_cell {r t y q t0 t1 t2 s : ℝ}
    (hr0 : 0 ≤ r)
    (hY : y * t ≤ (BookE.E r - 0.1598) * t)
    (hX : q * t ≤ (BookE.E r - 0.1065 * r) * t)
    (ht0 : t0 ≤ t) (ht2 : t0 ≤ t2) (ht21 : t2 ≤ t1)
    (hs0 : 0 ≤ s) (hsq : r ≤ s ^ 2)
    (hG0 : 1.3236 * s ≤ Real.exp (y * t0) + Real.exp (q * t0))
    (hGP1 : 0 ≤ y * Real.exp (y * t1) + q * Real.exp (q * t1))
    (htan0 : 1.3236 * s ≤ Real.exp (y * t0) * (1 + y * (t2 - t0)) + Real.exp (q * t0) * (1 + q * (t2 - t0)))
    (htan1 : 1.3236 * s ≤ Real.exp (y * t1) * (1 + y * (t2 - t1)) + Real.exp (q * t1) * (1 + q * (t2 - t1))) :
    1.3236 * √r ≤ Real.exp ((BookE.E r - 0.1598) * t) + Real.exp ((BookE.E r - 0.1065 * r) * t) := by
  have hs : √r ≤ s := Real.sqrt_le_iff.mpr ⟨hs0, hsq⟩
  have hexpY : Real.exp (y * t) ≤ Real.exp ((BookE.E r - 0.1598) * t) := Real.exp_le_exp.mpr hY
  have hexpX : Real.exp (q * t) ≤ Real.exp ((BookE.E r - 0.1065 * r) * t) := Real.exp_le_exp.mpr hX
  have htan (a b : ℝ) : Real.exp (a * b) * (1 + a * (t - b)) ≤ Real.exp (a * t) := by
    have h : Real.exp (a * t) = Real.exp (a * b) * Real.exp (a * (t - b)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h]
    have hle : 1 + a * (t - b) ≤ Real.exp (a * (t - b)) := by
      have h := Real.add_one_le_exp (a * (t - b)); linarith
    exact mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
  have hsum (b : ℝ) : Real.exp (y * b) * (1 + y * (t - b)) + Real.exp (q * b) * (1 + q * (t - b)) ≤
      Real.exp (y * t) + Real.exp (q * t) := by
    have h1 := htan y b
    have h2 := htan q b
    exact add_le_add h1 h2
  have hgoal : 1.3236 * s ≤ Real.exp (y * t) + Real.exp (q * t) := by
    by_cases h : t ≤ t2
    · have h5 := hsum t0
      rcases le_or_gt 0 (y * Real.exp (y * t0) + q * Real.exp (q * t0)) with hG | hG
      · have h7 : Real.exp (y * t0) * (1 + y * (t - t0)) + Real.exp (q * t0) * (1 + q * (t - t0))
            = (Real.exp (y * t0) + Real.exp (q * t0))
              + (y * Real.exp (y * t0) + q * Real.exp (q * t0)) * (t - t0) := by ring
        have h6 := mul_nonneg hG (sub_nonneg.mpr ht0)
        linarith [hG0, h7, h6, h5]
      · have h3 : 0 ≤ (y * Real.exp (y * t0) + q * Real.exp (q * t0)) * (t - t2) :=
          mul_nonneg_of_nonpos_of_nonpos (le_of_lt hG) (by linarith)
        have h4 : Real.exp (y * t0) * (1 + y * (t - t0)) + Real.exp (q * t0) * (1 + q * (t - t0))
            = (Real.exp (y * t0) * (1 + y * (t2 - t0)) + Real.exp (q * t0) * (1 + q * (t2 - t0)))
              + (y * Real.exp (y * t0) + q * Real.exp (q * t0)) * (t - t2) := by ring
        linarith [htan0, h4, h3, h5]
    · push_neg at h
      have h3 : 0 ≤ (y * Real.exp (y * t1) + q * Real.exp (q * t1)) * (t - t2) :=
        mul_nonneg hGP1 (by linarith)
      have h4 : Real.exp (y * t1) * (1 + y * (t - t1)) + Real.exp (q * t1) * (1 + q * (t - t1))
          = (Real.exp (y * t1) * (1 + y * (t2 - t1)) + Real.exp (q * t1) * (1 + q * (t2 - t1)))
            + (y * Real.exp (y * t1) + q * Real.exp (q * t1)) * (t - t2) := by ring
      have h5 := hsum t1
      linarith [htan1, h4, h3, h5]
  have hL : 1.3236 * √r ≤ 1.3236 * s := by
    apply mul_le_mul_of_nonneg_left hs
    norm_num
  linarith only [hL, hgoal, hexpY, hexpX]

/-- Cell `[0.5705, 1.1799]` of the pointwise pair bound. -/
theorem wtw_cell_0 {r t : ℝ} (hr : 0 < r) (hlo : (1141 / 2000 : ℝ) ≤ r) (hhi : r ≤ (531387000685131471 / 450359962737049600 : ℝ))
    (ht100 : 100 ≤ t) (hz157 : (157.9 : ℝ) ≤ r * t) :
    1.3236 * √r ≤ Real.exp ((BookE.E r - 0.1598) * t) + Real.exp ((BookE.E r - 0.1065 * r) * t) := by
  have hb : (691109 / 10000000 : ℝ) ≤ BookE.E (1141 / 2000 : ℝ) :=
    wtw_E_ge_cert (r0 := (1141 / 2000 : ℝ)) (sL := (17988917 / 15625000 : ℝ)) (sU := (1151290689 / 1000000000 : ℝ)) (x := (13751849 / 50000000 : ℝ)) (uU := (518566617 / 500000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (13751849 / 50000000 : ℝ)) / (1 + (13751849 / 50000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (13751849 / 50000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hc : (1118949 / 10000000 : ℝ) ≤ BookE.E (531387000685131471 / 450359962737049600 : ℝ) / (531387000685131471 / 450359962737049600 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < (531387000685131471 / 450359962737049600 : ℝ))]
    exact wtw_E_ge_cert (r0 := (531387000685131471 / 450359962737049600 : ℝ)) (sL := (386668637 / 250000000 : ℝ)) (sU := (1546674549 / 1000000000 : ℝ)) (x := (52281667 / 100000000 : ℝ)) (uU := (141052809 / 125000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (52281667 / 100000000 : ℝ)) / (1 + (52281667 / 100000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (52281667 / 100000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hEb : (691109 / 10000000 : ℝ) ≤ BookE.E r :=
    le_trans hb (wtw_E_mono (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (1141 / 2000 : ℝ))) (Set.mem_Ioi.mpr hr) hlo)
  have hEc : (1118949 / 10000000 : ℝ) ≤ BookE.E r / r :=
    le_trans hc (BookL1523.lemma_15_23 (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (531387000685131471 / 450359962737049600 : ℝ))) hhi)
  have hy : (-906891 / 10000000 : ℝ) = (691109 / 10000000 : ℝ) - 0.1598 := by norm_num
  have hY : (-906891 / 10000000 : ℝ) * t ≤ (BookE.E r - 0.1598) * t := by
    rw [hy]
    exact mul_le_mul_of_nonneg_right (by linarith [hEb]) (by linarith [ht100])
  have hq : (61555809 / 20000000000 : ℝ) = ((1118949 / 10000000 : ℝ) - 0.1065) * (1141 / 2000 : ℝ) := by norm_num
  have hX : (61555809 / 20000000000 : ℝ) * t ≤ (BookE.E r - 0.1065 * r) * t := by
    rw [hq]
    have hr0 := hr.ne'
    have hrt : (BookE.E r - 0.1065 * r) * t = (BookE.E r / r - 0.1065) * (r * t) := by field_simp
    rw [hrt]
    have h2 : ((1118949 / 10000000 : ℝ) - 0.1065) ≤ BookE.E r / r - 0.1065 := by linarith [hEc]
    have h3 : ((1141 / 2000 : ℝ) : ℝ) * t ≤ r * t := by nlinarith [hr, ht100, hlo]
    have h4 : (0:ℝ) ≤ ((1118949 / 10000000 : ℝ) - 0.1065) := by norm_num
    have h5 : (0:ℝ) ≤ r * t := by nlinarith [hr, ht100]
    calc (((1118949 / 10000000 : ℝ) - 0.1065) * (1141 / 2000 : ℝ)) * t = ((1118949 / 10000000 : ℝ) - 0.1065) * ((1141 / 2000 : ℝ) * t) := by ring
      _ ≤ ((1118949 / 10000000 : ℝ) - 0.1065) * (r * t) := mul_le_mul_of_nonneg_left h3 h4
      _ ≤ (BookE.E r / r - 0.1065) * (r * t) := mul_le_mul_of_nonneg_right h2 h5
  have ht0 : (66911533 / 500000 : ℝ) ≤ t := by
    have h1 : (157.9 : ℝ) / (531387000685131471 / 450359962737049600 : ℝ) ≤ t := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (531387000685131471 / 450359962737049600 : ℝ))]
      nlinarith [hz157, hhi, hr, ht100]
    have h2 : (66911533 / 500000 : ℝ) ≤ max 100 ((157.9 : ℝ) / (531387000685131471 / 450359962737049600 : ℝ)) := by norm_num
    exact le_trans h2 (max_le ht100 h1)
  have hsq : r ≤ (108623947 / 100000000 : ℝ) ^ 2 := by
    have h : (531387000685131471 / 450359962737049600 : ℝ) ≤ (108623947 / 100000000 : ℝ) ^ 2 := by norm_num
    linarith [hhi, h]
  have hs0 : (0:ℝ) ≤ (108623947 / 100000000 : ℝ) := by norm_num
  have ht2 : (66911533 / 500000 : ℝ) ≤ (66911533 / 500000 : ℝ) := by norm_num
  have ht21 : (66911533 / 500000 : ℝ) ≤ (66911533 / 500000 : ℝ) := by norm_num
  have hG0 : 1.3236 * (108623947 / 100000000 : ℝ) ≤ Real.exp ((-906891 / 10000000 : ℝ) * (66911533 / 500000 : ℝ)) + Real.exp ((61555809 / 20000000000 : ℝ) * (66911533 / 500000 : ℝ)) := by
    refine le_trans ?_ (add_le_add (wtw_exp_ge_pow32 _ (by norm_num)) (wtw_exp_ge_pow32 _ (by norm_num)))
    norm_num
  have hyb : ((-906891 / 10000000 : ℝ)) * (((1 - ((-906891 / 10000000 : ℝ)) * ((66911533 / 500000 : ℝ)) / 128) ^ 128)⁻¹) ≤ ((-906891 / 10000000 : ℝ)) * Real.exp (((-906891 / 10000000 : ℝ)) * ((66911533 / 500000 : ℝ))) := by
    exact mul_le_mul_of_nonpos_left (wtw_exp_le_inv_pow32 _ (by norm_num)) (by norm_num)
  have hqb : ((61555809 / 20000000000 : ℝ)) * ((1 + ((61555809 / 20000000000 : ℝ)) * ((66911533 / 500000 : ℝ)) / 128) ^ 128) ≤ ((61555809 / 20000000000 : ℝ)) * Real.exp (((61555809 / 20000000000 : ℝ)) * ((66911533 / 500000 : ℝ))) := by
    exact mul_le_mul_of_nonneg_left (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)
  have hGP1 : 0 ≤ (-906891 / 10000000 : ℝ) * Real.exp ((-906891 / 10000000 : ℝ) * (66911533 / 500000 : ℝ)) + (61555809 / 20000000000 : ℝ) * Real.exp ((61555809 / 20000000000 : ℝ) * (66911533 / 500000 : ℝ)) := by
    have hnum : (0:ℝ) ≤ ((-906891 / 10000000 : ℝ)) * (((1 - ((-906891 / 10000000 : ℝ)) * ((66911533 / 500000 : ℝ)) / 128) ^ 128)⁻¹) + ((61555809 / 20000000000 : ℝ)) * ((1 + ((61555809 / 20000000000 : ℝ)) * ((66911533 / 500000 : ℝ)) / 128) ^ 128) := by norm_num
    linarith [hyb, hqb, hnum]
  have htan0 : 1.3236 * (108623947 / 100000000 : ℝ) ≤ Real.exp ((-906891 / 10000000 : ℝ) * (66911533 / 500000 : ℝ)) * (1 + (-906891 / 10000000 : ℝ) * ((66911533 / 500000 : ℝ) - (66911533 / 500000 : ℝ))) + Real.exp ((61555809 / 20000000000 : ℝ) * (66911533 / 500000 : ℝ)) * (1 + (61555809 / 20000000000 : ℝ) * ((66911533 / 500000 : ℝ) - (66911533 / 500000 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  have htan1 : 1.3236 * (108623947 / 100000000 : ℝ) ≤ Real.exp ((-906891 / 10000000 : ℝ) * (66911533 / 500000 : ℝ)) * (1 + (-906891 / 10000000 : ℝ) * ((66911533 / 500000 : ℝ) - (66911533 / 500000 : ℝ))) + Real.exp ((61555809 / 20000000000 : ℝ) * (66911533 / 500000 : ℝ)) * (1 + (61555809 / 20000000000 : ℝ) * ((66911533 / 500000 : ℝ) - (66911533 / 500000 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  exact wtw_pair_cell (by linarith [hr]) hY hX ht0 ht2 ht21 hs0 hsq hG0 hGP1 htan0 htan1

/-- Cell `[1.1799, 1.3153]` of the pointwise pair bound. -/
theorem wtw_cell_1 {r t : ℝ} (hr : 0 < r) (hlo : (531387000685131471 / 450359962737049600 : ℝ) ≤ r) (hhi : r ≤ (131532939893856710689575041379846400854437047637833642136463 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))
    (ht100 : 100 ≤ t) (hz157 : (157.9 : ℝ) ≤ r * t) :
    1.3236 * √r ≤ Real.exp ((BookE.E r - 0.1598) * t) + Real.exp ((BookE.E r - 0.1065 * r) * t) := by
  have hb : (660133 / 5000000 : ℝ) ≤ BookE.E (531387000685131471 / 450359962737049600 : ℝ) :=
    wtw_E_ge_cert (r0 := (531387000685131471 / 450359962737049600 : ℝ)) (sL := (386668637 / 250000000 : ℝ)) (sU := (1546674549 / 1000000000 : ℝ)) (x := (52281667 / 100000000 : ℝ)) (uU := (141052809 / 125000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (52281667 / 100000000 : ℝ)) / (1 + (52281667 / 100000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (52281667 / 100000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hc : (1096317 / 10000000 : ℝ) ≤ BookE.E (131532939893856710689575041379846400854437047637833642136463 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) / (131532939893856710689575041379846400854437047637833642136463 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < (131532939893856710689575041379846400854437047637833642136463 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))]
    exact wtw_E_ge_cert (r0 := (131532939893856710689575041379846400854437047637833642136463 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (1652298831 / 1000000000 : ℝ)) (sU := (103268677 / 62500000 : ℝ)) (x := (14277373 / 25000000 : ℝ)) (uU := (115158561 / 100000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (14277373 / 25000000 : ℝ)) / (1 + (14277373 / 25000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (14277373 / 25000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hEb : (660133 / 5000000 : ℝ) ≤ BookE.E r :=
    le_trans hb (wtw_E_mono (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (531387000685131471 / 450359962737049600 : ℝ))) (Set.mem_Ioi.mpr hr) hlo)
  have hEc : (1096317 / 10000000 : ℝ) ≤ BookE.E r / r :=
    le_trans hc (BookL1523.lemma_15_23 (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (131532939893856710689575041379846400854437047637833642136463 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))) hhi)
  have hy : (-138867 / 5000000 : ℝ) = (660133 / 5000000 : ℝ) - 0.1598 := by norm_num
  have hY : (-138867 / 5000000 : ℝ) * t ≤ (BookE.E r - 0.1598) * t := by
    rw [hy]
    exact mul_le_mul_of_nonneg_right (by linarith [hEb]) (by linarith [ht100])
  have hq : (16641446700456262277307 / 4503599627370496000000000 : ℝ) = ((1096317 / 10000000 : ℝ) - 0.1065) * (531387000685131471 / 450359962737049600 : ℝ) := by norm_num
  have hX : (16641446700456262277307 / 4503599627370496000000000 : ℝ) * t ≤ (BookE.E r - 0.1065 * r) * t := by
    rw [hq]
    have hr0 := hr.ne'
    have hrt : (BookE.E r - 0.1065 * r) * t = (BookE.E r / r - 0.1065) * (r * t) := by field_simp
    rw [hrt]
    have h2 : ((1096317 / 10000000 : ℝ) - 0.1065) ≤ BookE.E r / r - 0.1065 := by linarith [hEc]
    have h3 : ((531387000685131471 / 450359962737049600 : ℝ) : ℝ) * t ≤ r * t := by nlinarith [hr, ht100, hlo]
    have h4 : (0:ℝ) ≤ ((1096317 / 10000000 : ℝ) - 0.1065) := by norm_num
    have h5 : (0:ℝ) ≤ r * t := by nlinarith [hr, ht100]
    calc (((1096317 / 10000000 : ℝ) - 0.1065) * (531387000685131471 / 450359962737049600 : ℝ)) * t = ((1096317 / 10000000 : ℝ) - 0.1065) * ((531387000685131471 / 450359962737049600 : ℝ) * t) := by ring
      _ ≤ ((1096317 / 10000000 : ℝ) - 0.1065) * (r * t) := mul_le_mul_of_nonneg_left h3 h4
      _ ≤ (BookE.E r / r - 0.1065) * (r * t) := mul_le_mul_of_nonneg_right h2 h5
  have ht0 : (60022987 / 500000 : ℝ) ≤ t := by
    have h1 : (157.9 : ℝ) / (131532939893856710689575041379846400854437047637833642136463 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ t := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (131532939893856710689575041379846400854437047637833642136463 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))]
      nlinarith [hz157, hhi, hr, ht100]
    have h2 : (60022987 / 500000 : ℝ) ≤ max 100 ((157.9 : ℝ) / (131532939893856710689575041379846400854437047637833642136463 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) := by norm_num
    exact le_trans h2 (max_le ht100 h1)
  have hsq : r ≤ (114687811 / 100000000 : ℝ) ^ 2 := by
    have h : (131532939893856710689575041379846400854437047637833642136463 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (114687811 / 100000000 : ℝ) ^ 2 := by norm_num
    linarith [hhi, h]
  have hs0 : (0:ℝ) ≤ (114687811 / 100000000 : ℝ) := by norm_num
  have ht2 : (60022987 / 500000 : ℝ) ≤ (60022987 / 500000 : ℝ) := by norm_num
  have ht21 : (60022987 / 500000 : ℝ) ≤ (60022987 / 500000 : ℝ) := by norm_num
  have hG0 : 1.3236 * (114687811 / 100000000 : ℝ) ≤ Real.exp ((-138867 / 5000000 : ℝ) * (60022987 / 500000 : ℝ)) + Real.exp ((16641446700456262277307 / 4503599627370496000000000 : ℝ) * (60022987 / 500000 : ℝ)) := by
    refine le_trans ?_ (add_le_add (wtw_exp_ge_pow32 _ (by norm_num)) (wtw_exp_ge_pow32 _ (by norm_num)))
    norm_num
  have hyb : ((-138867 / 5000000 : ℝ)) * (((1 - ((-138867 / 5000000 : ℝ)) * ((60022987 / 500000 : ℝ)) / 128) ^ 128)⁻¹) ≤ ((-138867 / 5000000 : ℝ)) * Real.exp (((-138867 / 5000000 : ℝ)) * ((60022987 / 500000 : ℝ))) := by
    exact mul_le_mul_of_nonpos_left (wtw_exp_le_inv_pow32 _ (by norm_num)) (by norm_num)
  have hqb : ((16641446700456262277307 / 4503599627370496000000000 : ℝ)) * ((1 + ((16641446700456262277307 / 4503599627370496000000000 : ℝ)) * ((60022987 / 500000 : ℝ)) / 128) ^ 128) ≤ ((16641446700456262277307 / 4503599627370496000000000 : ℝ)) * Real.exp (((16641446700456262277307 / 4503599627370496000000000 : ℝ)) * ((60022987 / 500000 : ℝ))) := by
    exact mul_le_mul_of_nonneg_left (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)
  have hGP1 : 0 ≤ (-138867 / 5000000 : ℝ) * Real.exp ((-138867 / 5000000 : ℝ) * (60022987 / 500000 : ℝ)) + (16641446700456262277307 / 4503599627370496000000000 : ℝ) * Real.exp ((16641446700456262277307 / 4503599627370496000000000 : ℝ) * (60022987 / 500000 : ℝ)) := by
    have hnum : (0:ℝ) ≤ ((-138867 / 5000000 : ℝ)) * (((1 - ((-138867 / 5000000 : ℝ)) * ((60022987 / 500000 : ℝ)) / 128) ^ 128)⁻¹) + ((16641446700456262277307 / 4503599627370496000000000 : ℝ)) * ((1 + ((16641446700456262277307 / 4503599627370496000000000 : ℝ)) * ((60022987 / 500000 : ℝ)) / 128) ^ 128) := by norm_num
    linarith [hyb, hqb, hnum]
  have htan0 : 1.3236 * (114687811 / 100000000 : ℝ) ≤ Real.exp ((-138867 / 5000000 : ℝ) * (60022987 / 500000 : ℝ)) * (1 + (-138867 / 5000000 : ℝ) * ((60022987 / 500000 : ℝ) - (60022987 / 500000 : ℝ))) + Real.exp ((16641446700456262277307 / 4503599627370496000000000 : ℝ) * (60022987 / 500000 : ℝ)) * (1 + (16641446700456262277307 / 4503599627370496000000000 : ℝ) * ((60022987 / 500000 : ℝ) - (60022987 / 500000 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  have htan1 : 1.3236 * (114687811 / 100000000 : ℝ) ≤ Real.exp ((-138867 / 5000000 : ℝ) * (60022987 / 500000 : ℝ)) * (1 + (-138867 / 5000000 : ℝ) * ((60022987 / 500000 : ℝ) - (60022987 / 500000 : ℝ))) + Real.exp ((16641446700456262277307 / 4503599627370496000000000 : ℝ) * (60022987 / 500000 : ℝ)) * (1 + (16641446700456262277307 / 4503599627370496000000000 : ℝ) * ((60022987 / 500000 : ℝ) - (60022987 / 500000 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  exact wtw_pair_cell (by linarith [hr]) hY hX ht0 ht2 ht21 hs0 hsq hG0 hGP1 htan0 htan1

/-- Cell `[1.3153, 1.3560]` of the pointwise pair bound. -/
theorem wtw_cell_2 {r t : ℝ} (hr : 0 < r) (hlo : (131532939893856710689575041379846400854437047637833642136463 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ r) (hhi : r ≤ (135596749644734467111362329277213820071726280278395134080181 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))
    (ht100 : 100 ≤ t) (hz157 : (157.9 : ℝ) ≤ r * t) :
    1.3236 * √r ≤ Real.exp ((BookE.E r - 0.1598) * t) + Real.exp ((BookE.E r - 0.1065 * r) * t) := by
  have hb : (1442019 / 10000000 : ℝ) ≤ BookE.E (131532939893856710689575041379846400854437047637833642136463 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) :=
    wtw_E_ge_cert (r0 := (131532939893856710689575041379846400854437047637833642136463 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (1652298831 / 1000000000 : ℝ)) (sU := (103268677 / 62500000 : ℝ)) (x := (14277373 / 25000000 : ℝ)) (uU := (115158561 / 100000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (14277373 / 25000000 : ℝ)) / (1 + (14277373 / 25000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (14277373 / 25000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hc : (544759 / 5000000 : ℝ) ≤ BookE.E (135596749644734467111362329277213820071726280278395134080181 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) / (135596749644734467111362329277213820071726280278395134080181 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < (135596749644734467111362329277213820071726280278395134080181 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))]
    exact wtw_E_ge_cert (r0 := (135596749644734467111362329277213820071726280278395134080181 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (168482873 / 100000000 : ℝ)) (sU := (1684828731 / 1000000000 : ℝ)) (x := (29258091 / 50000000 : ℝ)) (uU := (1158626069 / 1000000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (29258091 / 50000000 : ℝ)) / (1 + (29258091 / 50000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (29258091 / 50000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hEb : (1442019 / 10000000 : ℝ) ≤ BookE.E r :=
    le_trans hb (wtw_E_mono (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (131532939893856710689575041379846400854437047637833642136463 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))) (Set.mem_Ioi.mpr hr) hlo)
  have hEc : (544759 / 5000000 : ℝ) ≤ BookE.E r / r :=
    le_trans hc (BookL1523.lemma_15_23 (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (135596749644734467111362329277213820071726280278395134080181 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))) hhi)
  have hy : (-155981 / 10000000 : ℝ) = (1442019 / 10000000 : ℝ) - 0.1598 := by norm_num
  have hY : (-155981 / 10000000 : ℝ) * t ≤ (BookE.E r - 0.1598) * t := by
    rw [hy]
    exact mul_le_mul_of_nonneg_right (by linarith [hEb]) (by linarith [ht100])
  have hq : (1612462310158789416343500432275537028074543766992202618950899917 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) = ((544759 / 5000000 : ℝ) - 0.1065) * (131532939893856710689575041379846400854437047637833642136463 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hX : (1612462310158789416343500432275537028074543766992202618950899917 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * t ≤ (BookE.E r - 0.1065 * r) * t := by
    rw [hq]
    have hr0 := hr.ne'
    have hrt : (BookE.E r - 0.1065 * r) * t = (BookE.E r / r - 0.1065) * (r * t) := by field_simp
    rw [hrt]
    have h2 : ((544759 / 5000000 : ℝ) - 0.1065) ≤ BookE.E r / r - 0.1065 := by linarith [hEc]
    have h3 : ((131532939893856710689575041379846400854437047637833642136463 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) : ℝ) * t ≤ r * t := by nlinarith [hr, ht100, hlo]
    have h4 : (0:ℝ) ≤ ((544759 / 5000000 : ℝ) - 0.1065) := by norm_num
    have h5 : (0:ℝ) ≤ r * t := by nlinarith [hr, ht100]
    calc (((544759 / 5000000 : ℝ) - 0.1065) * (131532939893856710689575041379846400854437047637833642136463 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) * t = ((544759 / 5000000 : ℝ) - 0.1065) * ((131532939893856710689575041379846400854437047637833642136463 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) * t) := by ring
      _ ≤ ((544759 / 5000000 : ℝ) - 0.1065) * (r * t) := mul_le_mul_of_nonneg_left h3 h4
      _ ≤ (BookE.E r / r - 0.1065) * (r * t) := mul_le_mul_of_nonneg_right h2 h5
  have ht0 : (116448219 / 1000000 : ℝ) ≤ t := by
    have h1 : (157.9 : ℝ) / (135596749644734467111362329277213820071726280278395134080181 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ t := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (135596749644734467111362329277213820071726280278395134080181 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))]
      nlinarith [hz157, hhi, hr, ht100]
    have h2 : (116448219 / 1000000 : ℝ) ≤ max 100 ((157.9 : ℝ) / (135596749644734467111362329277213820071726280278395134080181 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) := by norm_num
    exact le_trans h2 (max_le ht100 h1)
  have hsq : r ≤ (58223009 / 50000000 : ℝ) ^ 2 := by
    have h : (135596749644734467111362329277213820071726280278395134080181 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (58223009 / 50000000 : ℝ) ^ 2 := by norm_num
    linarith [hhi, h]
  have hs0 : (0:ℝ) ≤ (58223009 / 50000000 : ℝ) := by norm_num
  have ht2 : (116448219 / 1000000 : ℝ) ≤ (116448219 / 1000000 : ℝ) := by norm_num
  have ht21 : (116448219 / 1000000 : ℝ) ≤ (116448219 / 1000000 : ℝ) := by norm_num
  have hG0 : 1.3236 * (58223009 / 50000000 : ℝ) ≤ Real.exp ((-155981 / 10000000 : ℝ) * (116448219 / 1000000 : ℝ)) + Real.exp ((1612462310158789416343500432275537028074543766992202618950899917 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (116448219 / 1000000 : ℝ)) := by
    refine le_trans ?_ (add_le_add (wtw_exp_ge_pow32 _ (by norm_num)) (wtw_exp_ge_pow32 _ (by norm_num)))
    norm_num
  have hyb : ((-155981 / 10000000 : ℝ)) * (((1 - ((-155981 / 10000000 : ℝ)) * ((116448219 / 1000000 : ℝ)) / 128) ^ 128)⁻¹) ≤ ((-155981 / 10000000 : ℝ)) * Real.exp (((-155981 / 10000000 : ℝ)) * ((116448219 / 1000000 : ℝ))) := by
    exact mul_le_mul_of_nonpos_left (wtw_exp_le_inv_pow32 _ (by norm_num)) (by norm_num)
  have hqb : ((1612462310158789416343500432275537028074543766992202618950899917 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((1612462310158789416343500432275537028074543766992202618950899917 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((116448219 / 1000000 : ℝ)) / 128) ^ 128) ≤ ((1612462310158789416343500432275537028074543766992202618950899917 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * Real.exp (((1612462310158789416343500432275537028074543766992202618950899917 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((116448219 / 1000000 : ℝ))) := by
    exact mul_le_mul_of_nonneg_left (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)
  have hGP1 : 0 ≤ (-155981 / 10000000 : ℝ) * Real.exp ((-155981 / 10000000 : ℝ) * (116448219 / 1000000 : ℝ)) + (1612462310158789416343500432275537028074543766992202618950899917 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * Real.exp ((1612462310158789416343500432275537028074543766992202618950899917 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (116448219 / 1000000 : ℝ)) := by
    have hnum : (0:ℝ) ≤ ((-155981 / 10000000 : ℝ)) * (((1 - ((-155981 / 10000000 : ℝ)) * ((116448219 / 1000000 : ℝ)) / 128) ^ 128)⁻¹) + ((1612462310158789416343500432275537028074543766992202618950899917 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((1612462310158789416343500432275537028074543766992202618950899917 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((116448219 / 1000000 : ℝ)) / 128) ^ 128) := by norm_num
    linarith [hyb, hqb, hnum]
  have htan0 : 1.3236 * (58223009 / 50000000 : ℝ) ≤ Real.exp ((-155981 / 10000000 : ℝ) * (116448219 / 1000000 : ℝ)) * (1 + (-155981 / 10000000 : ℝ) * ((116448219 / 1000000 : ℝ) - (116448219 / 1000000 : ℝ))) + Real.exp ((1612462310158789416343500432275537028074543766992202618950899917 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (116448219 / 1000000 : ℝ)) * (1 + (1612462310158789416343500432275537028074543766992202618950899917 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((116448219 / 1000000 : ℝ) - (116448219 / 1000000 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  have htan1 : 1.3236 * (58223009 / 50000000 : ℝ) ≤ Real.exp ((-155981 / 10000000 : ℝ) * (116448219 / 1000000 : ℝ)) * (1 + (-155981 / 10000000 : ℝ) * ((116448219 / 1000000 : ℝ) - (116448219 / 1000000 : ℝ))) + Real.exp ((1612462310158789416343500432275537028074543766992202618950899917 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (116448219 / 1000000 : ℝ)) * (1 + (1612462310158789416343500432275537028074543766992202618950899917 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((116448219 / 1000000 : ℝ) - (116448219 / 1000000 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  exact wtw_pair_cell (by linarith [hr]) hY hX ht0 ht2 ht21 hs0 hsq hG0 hGP1 htan0 htan1

/-- Cell `[1.3560, 1.3784]` of the pointwise pair bound. -/
theorem wtw_cell_3 {r t : ℝ} (hr : 0 < r) (hlo : (135596749644734467111362329277213820071726280278395134080181 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ r) (hhi : r ≤ (137840652719700915234162947441760617857771069124459825421351 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))
    (ht100 : 100 ≤ t) (hz157 : (157.9 : ℝ) ≤ r * t) :
    1.3236 * √r ≤ Real.exp ((BookE.E r - 0.1598) * t) + Real.exp ((BookE.E r - 0.1065 * r) * t) := by
  have hb : (1477351 / 10000000 : ℝ) ≤ BookE.E (135596749644734467111362329277213820071726280278395134080181 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) :=
    wtw_E_ge_cert (r0 := (135596749644734467111362329277213820071726280278395134080181 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (168482873 / 100000000 : ℝ)) (sU := (1684828731 / 1000000000 : ℝ)) (x := (29258091 / 50000000 : ℝ)) (uU := (1158626069 / 1000000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (29258091 / 50000000 : ℝ)) / (1 + (29258091 / 50000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (29258091 / 50000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hc : (542883 / 5000000 : ℝ) ≤ BookE.E (137840652719700915234162947441760617857771069124459825421351 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) / (137840652719700915234162947441760617857771069124459825421351 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < (137840652719700915234162947441760617857771069124459825421351 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))]
    exact wtw_E_ge_cert (r0 := (137840652719700915234162947441760617857771069124459825421351 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (1702939973 / 1000000000 : ℝ)) (sU := (851469987 / 500000000 : ℝ)) (x := (7410613 / 12500000 : ℝ)) (uU := (581263707 / 500000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (7410613 / 12500000 : ℝ)) / (1 + (7410613 / 12500000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (7410613 / 12500000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hEb : (1477351 / 10000000 : ℝ) ≤ BookE.E r :=
    le_trans hb (wtw_E_mono (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (135596749644734467111362329277213820071726280278395134080181 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))) (Set.mem_Ioi.mpr hr) hlo)
  have hEc : (542883 / 5000000 : ℝ) ≤ BookE.E r / r :=
    le_trans hc (BookL1523.lemma_15_23 (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (137840652719700915234162947441760617857771069124459825421351 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))) hhi)
  have hy : (-120649 / 10000000 : ℝ) = (1477351 / 10000000 : ℝ) - 0.1598 := by norm_num
  have hY : (-120649 / 10000000 : ℝ) * t ≤ (BookE.E r - 0.1598) * t := by
    rw [hy]
    exact mul_le_mul_of_nonneg_right (by linarith [hEb]) (by linarith [ht100])
  have hq : (1407901051561277972017275064885311093804733968130576677154519323 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) = ((542883 / 5000000 : ℝ) - 0.1065) * (135596749644734467111362329277213820071726280278395134080181 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hX : (1407901051561277972017275064885311093804733968130576677154519323 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * t ≤ (BookE.E r - 0.1065 * r) * t := by
    rw [hq]
    have hr0 := hr.ne'
    have hrt : (BookE.E r - 0.1065 * r) * t = (BookE.E r / r - 0.1065) * (r * t) := by field_simp
    rw [hrt]
    have h2 : ((542883 / 5000000 : ℝ) - 0.1065) ≤ BookE.E r / r - 0.1065 := by linarith [hEc]
    have h3 : ((135596749644734467111362329277213820071726280278395134080181 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) : ℝ) * t ≤ r * t := by nlinarith [hr, ht100, hlo]
    have h4 : (0:ℝ) ≤ ((542883 / 5000000 : ℝ) - 0.1065) := by norm_num
    have h5 : (0:ℝ) ≤ r * t := by nlinarith [hr, ht100]
    calc (((542883 / 5000000 : ℝ) - 0.1065) * (135596749644734467111362329277213820071726280278395134080181 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) * t = ((542883 / 5000000 : ℝ) - 0.1065) * ((135596749644734467111362329277213820071726280278395134080181 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) * t) := by ring
      _ ≤ ((542883 / 5000000 : ℝ) - 0.1065) * (r * t) := mul_le_mul_of_nonneg_left h3 h4
      _ ≤ (BookE.E r / r - 0.1065) * (r * t) := mul_le_mul_of_nonneg_right h2 h5
  have ht0 : (57276281 / 500000 : ℝ) ≤ t := by
    have h1 : (157.9 : ℝ) / (137840652719700915234162947441760617857771069124459825421351 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ t := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (137840652719700915234162947441760617857771069124459825421351 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))]
      nlinarith [hz157, hhi, hr, ht100]
    have h2 : (57276281 / 500000 : ℝ) ≤ max 100 ((157.9 : ℝ) / (137840652719700915234162947441760617857771069124459825421351 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) := by norm_num
    exact le_trans h2 (max_le ht100 h1)
  have hsq : r ≤ (117405559 / 100000000 : ℝ) ^ 2 := by
    have h : (137840652719700915234162947441760617857771069124459825421351 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (117405559 / 100000000 : ℝ) ^ 2 := by norm_num
    linarith [hhi, h]
  have hs0 : (0:ℝ) ≤ (117405559 / 100000000 : ℝ) := by norm_num
  have ht2 : (57276281 / 500000 : ℝ) ≤ (57276281 / 500000 : ℝ) := by norm_num
  have ht21 : (57276281 / 500000 : ℝ) ≤ (57276281 / 500000 : ℝ) := by norm_num
  have hG0 : 1.3236 * (117405559 / 100000000 : ℝ) ≤ Real.exp ((-120649 / 10000000 : ℝ) * (57276281 / 500000 : ℝ)) + Real.exp ((1407901051561277972017275064885311093804733968130576677154519323 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (57276281 / 500000 : ℝ)) := by
    refine le_trans ?_ (add_le_add (wtw_exp_ge_pow32 _ (by norm_num)) (wtw_exp_ge_pow32 _ (by norm_num)))
    norm_num
  have hyb : ((-120649 / 10000000 : ℝ)) * (((1 - ((-120649 / 10000000 : ℝ)) * ((57276281 / 500000 : ℝ)) / 128) ^ 128)⁻¹) ≤ ((-120649 / 10000000 : ℝ)) * Real.exp (((-120649 / 10000000 : ℝ)) * ((57276281 / 500000 : ℝ))) := by
    exact mul_le_mul_of_nonpos_left (wtw_exp_le_inv_pow32 _ (by norm_num)) (by norm_num)
  have hqb : ((1407901051561277972017275064885311093804733968130576677154519323 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((1407901051561277972017275064885311093804733968130576677154519323 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((57276281 / 500000 : ℝ)) / 128) ^ 128) ≤ ((1407901051561277972017275064885311093804733968130576677154519323 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * Real.exp (((1407901051561277972017275064885311093804733968130576677154519323 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((57276281 / 500000 : ℝ))) := by
    exact mul_le_mul_of_nonneg_left (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)
  have hGP1 : 0 ≤ (-120649 / 10000000 : ℝ) * Real.exp ((-120649 / 10000000 : ℝ) * (57276281 / 500000 : ℝ)) + (1407901051561277972017275064885311093804733968130576677154519323 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * Real.exp ((1407901051561277972017275064885311093804733968130576677154519323 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (57276281 / 500000 : ℝ)) := by
    have hnum : (0:ℝ) ≤ ((-120649 / 10000000 : ℝ)) * (((1 - ((-120649 / 10000000 : ℝ)) * ((57276281 / 500000 : ℝ)) / 128) ^ 128)⁻¹) + ((1407901051561277972017275064885311093804733968130576677154519323 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((1407901051561277972017275064885311093804733968130576677154519323 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((57276281 / 500000 : ℝ)) / 128) ^ 128) := by norm_num
    linarith [hyb, hqb, hnum]
  have htan0 : 1.3236 * (117405559 / 100000000 : ℝ) ≤ Real.exp ((-120649 / 10000000 : ℝ) * (57276281 / 500000 : ℝ)) * (1 + (-120649 / 10000000 : ℝ) * ((57276281 / 500000 : ℝ) - (57276281 / 500000 : ℝ))) + Real.exp ((1407901051561277972017275064885311093804733968130576677154519323 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (57276281 / 500000 : ℝ)) * (1 + (1407901051561277972017275064885311093804733968130576677154519323 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((57276281 / 500000 : ℝ) - (57276281 / 500000 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  have htan1 : 1.3236 * (117405559 / 100000000 : ℝ) ≤ Real.exp ((-120649 / 10000000 : ℝ) * (57276281 / 500000 : ℝ)) * (1 + (-120649 / 10000000 : ℝ) * ((57276281 / 500000 : ℝ) - (57276281 / 500000 : ℝ))) + Real.exp ((1407901051561277972017275064885311093804733968130576677154519323 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (57276281 / 500000 : ℝ)) * (1 + (1407901051561277972017275064885311093804733968130576677154519323 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((57276281 / 500000 : ℝ) - (57276281 / 500000 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  exact wtw_pair_cell (by linarith [hr]) hY hX ht0 ht2 ht21 hs0 hsq hG0 hGP1 htan0 htan1

/-- Cell `[1.3784, 1.3950]` of the pointwise pair bound. -/
theorem wtw_cell_4 {r t : ℝ} (hr : 0 < r) (hlo : (137840652719700915234162947441760617857771069124459825421351 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ r) (hhi : r ≤ (69750721861970085569771033566673481405937474009207358789697 / 50000000000000000000000000000000000000000000000000000000000 : ℝ))
    (ht100 : 100 ≤ t) (hz157 : (157.9 : ℝ) ≤ r * t) :
    1.3236 * √r ≤ Real.exp ((BookE.E r - 0.1598) * t) + Real.exp ((BookE.E r - 0.1065 * r) * t) := by
  have hb : (1496627 / 10000000 : ℝ) ≤ BookE.E (137840652719700915234162947441760617857771069124459825421351 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) :=
    wtw_E_ge_cert (r0 := (137840652719700915234162947441760617857771069124459825421351 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (1702939973 / 1000000000 : ℝ)) (sU := (851469987 / 500000000 : ℝ)) (x := (7410613 / 12500000 : ℝ)) (uU := (581263707 / 500000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (7410613 / 12500000 : ℝ)) / (1 + (7410613 / 12500000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (7410613 / 12500000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hc : (67687 / 625000 : ℝ) ≤ BookE.E (69750721861970085569771033566673481405937474009207358789697 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) / (69750721861970085569771033566673481405937474009207358789697 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < (69750721861970085569771033566673481405937474009207358789697 / 50000000000000000000000000000000000000000000000000000000000 : ℝ))]
    exact wtw_E_ge_cert (r0 := (69750721861970085569771033566673481405937474009207358789697 / 50000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (85820529 / 50000000 : ℝ)) (sU := (1716410581 / 1000000000 : ℝ)) (x := (59850253 / 100000000 : ℝ)) (uU := (23308413 / 20000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (59850253 / 100000000 : ℝ)) / (1 + (59850253 / 100000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (59850253 / 100000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hEb : (1496627 / 10000000 : ℝ) ≤ BookE.E r :=
    le_trans hb (wtw_E_mono (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (137840652719700915234162947441760617857771069124459825421351 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))) (Set.mem_Ioi.mpr hr) hlo)
  have hEc : (67687 / 625000 : ℝ) ≤ BookE.E r / r :=
    le_trans hc (BookL1523.lemma_15_23 (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (69750721861970085569771033566673481405937474009207358789697 / 50000000000000000000000000000000000000000000000000000000000 : ℝ))) hhi)
  have hy : (-101373 / 10000000 : ℝ) = (1496627 / 10000000 : ℝ) - 0.1598 := by norm_num
  have hY : (-101373 / 10000000 : ℝ) * t ≤ (BookE.E r - 0.1598) * t := by
    rw [hy]
    exact mul_le_mul_of_nonneg_right (by linarith [hEb]) (by linarith [ht100])
  have hq : (310003627966607358361632468796519629562127134460910147372618399 / 125000000000000000000000000000000000000000000000000000000000000000 : ℝ) = ((67687 / 625000 : ℝ) - 0.1065) * (137840652719700915234162947441760617857771069124459825421351 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hX : (310003627966607358361632468796519629562127134460910147372618399 / 125000000000000000000000000000000000000000000000000000000000000000 : ℝ) * t ≤ (BookE.E r - 0.1065 * r) * t := by
    rw [hq]
    have hr0 := hr.ne'
    have hrt : (BookE.E r - 0.1065 * r) * t = (BookE.E r / r - 0.1065) * (r * t) := by field_simp
    rw [hrt]
    have h2 : ((67687 / 625000 : ℝ) - 0.1065) ≤ BookE.E r / r - 0.1065 := by linarith [hEc]
    have h3 : ((137840652719700915234162947441760617857771069124459825421351 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) : ℝ) * t ≤ r * t := by nlinarith [hr, ht100, hlo]
    have h4 : (0:ℝ) ≤ ((67687 / 625000 : ℝ) - 0.1065) := by norm_num
    have h5 : (0:ℝ) ≤ r * t := by nlinarith [hr, ht100]
    calc (((67687 / 625000 : ℝ) - 0.1065) * (137840652719700915234162947441760617857771069124459825421351 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) * t = ((67687 / 625000 : ℝ) - 0.1065) * ((137840652719700915234162947441760617857771069124459825421351 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) * t) := by ring
      _ ≤ ((67687 / 625000 : ℝ) - 0.1065) * (r * t) := mul_le_mul_of_nonneg_left h3 h4
      _ ≤ (BookE.E r / r - 0.1065) * (r * t) := mul_le_mul_of_nonneg_right h2 h5
  have ht0 : (14148599 / 125000 : ℝ) ≤ t := by
    have h1 : (157.9 : ℝ) / (69750721861970085569771033566673481405937474009207358789697 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ t := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (69750721861970085569771033566673481405937474009207358789697 / 50000000000000000000000000000000000000000000000000000000000 : ℝ))]
      nlinarith [hz157, hhi, hr, ht100]
    have h2 : (14148599 / 125000 : ℝ) ≤ max 100 ((157.9 : ℝ) / (69750721861970085569771033566673481405937474009207358789697 / 50000000000000000000000000000000000000000000000000000000000 : ℝ)) := by norm_num
    exact le_trans h2 (max_le ht100 h1)
  have hsq : r ≤ (11811073 / 10000000 : ℝ) ^ 2 := by
    have h : (69750721861970085569771033566673481405937474009207358789697 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (11811073 / 10000000 : ℝ) ^ 2 := by norm_num
    linarith [hhi, h]
  have hs0 : (0:ℝ) ≤ (11811073 / 10000000 : ℝ) := by norm_num
  have ht2 : (14148599 / 125000 : ℝ) ≤ (14148599 / 125000 : ℝ) := by norm_num
  have ht21 : (14148599 / 125000 : ℝ) ≤ (14148599 / 125000 : ℝ) := by norm_num
  have hG0 : 1.3236 * (11811073 / 10000000 : ℝ) ≤ Real.exp ((-101373 / 10000000 : ℝ) * (14148599 / 125000 : ℝ)) + Real.exp ((310003627966607358361632468796519629562127134460910147372618399 / 125000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (14148599 / 125000 : ℝ)) := by
    refine le_trans ?_ (add_le_add (wtw_exp_ge_pow32 _ (by norm_num)) (wtw_exp_ge_pow32 _ (by norm_num)))
    norm_num
  have hyb : ((-101373 / 10000000 : ℝ)) * (((1 - ((-101373 / 10000000 : ℝ)) * ((14148599 / 125000 : ℝ)) / 128) ^ 128)⁻¹) ≤ ((-101373 / 10000000 : ℝ)) * Real.exp (((-101373 / 10000000 : ℝ)) * ((14148599 / 125000 : ℝ))) := by
    exact mul_le_mul_of_nonpos_left (wtw_exp_le_inv_pow32 _ (by norm_num)) (by norm_num)
  have hqb : ((310003627966607358361632468796519629562127134460910147372618399 / 125000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((310003627966607358361632468796519629562127134460910147372618399 / 125000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((14148599 / 125000 : ℝ)) / 128) ^ 128) ≤ ((310003627966607358361632468796519629562127134460910147372618399 / 125000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * Real.exp (((310003627966607358361632468796519629562127134460910147372618399 / 125000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((14148599 / 125000 : ℝ))) := by
    exact mul_le_mul_of_nonneg_left (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)
  have hGP1 : 0 ≤ (-101373 / 10000000 : ℝ) * Real.exp ((-101373 / 10000000 : ℝ) * (14148599 / 125000 : ℝ)) + (310003627966607358361632468796519629562127134460910147372618399 / 125000000000000000000000000000000000000000000000000000000000000000 : ℝ) * Real.exp ((310003627966607358361632468796519629562127134460910147372618399 / 125000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (14148599 / 125000 : ℝ)) := by
    have hnum : (0:ℝ) ≤ ((-101373 / 10000000 : ℝ)) * (((1 - ((-101373 / 10000000 : ℝ)) * ((14148599 / 125000 : ℝ)) / 128) ^ 128)⁻¹) + ((310003627966607358361632468796519629562127134460910147372618399 / 125000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((310003627966607358361632468796519629562127134460910147372618399 / 125000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((14148599 / 125000 : ℝ)) / 128) ^ 128) := by norm_num
    linarith [hyb, hqb, hnum]
  have htan0 : 1.3236 * (11811073 / 10000000 : ℝ) ≤ Real.exp ((-101373 / 10000000 : ℝ) * (14148599 / 125000 : ℝ)) * (1 + (-101373 / 10000000 : ℝ) * ((14148599 / 125000 : ℝ) - (14148599 / 125000 : ℝ))) + Real.exp ((310003627966607358361632468796519629562127134460910147372618399 / 125000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (14148599 / 125000 : ℝ)) * (1 + (310003627966607358361632468796519629562127134460910147372618399 / 125000000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((14148599 / 125000 : ℝ) - (14148599 / 125000 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  have htan1 : 1.3236 * (11811073 / 10000000 : ℝ) ≤ Real.exp ((-101373 / 10000000 : ℝ) * (14148599 / 125000 : ℝ)) * (1 + (-101373 / 10000000 : ℝ) * ((14148599 / 125000 : ℝ) - (14148599 / 125000 : ℝ))) + Real.exp ((310003627966607358361632468796519629562127134460910147372618399 / 125000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (14148599 / 125000 : ℝ)) * (1 + (310003627966607358361632468796519629562127134460910147372618399 / 125000000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((14148599 / 125000 : ℝ) - (14148599 / 125000 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  exact wtw_pair_cell (by linarith [hr]) hY hX ht0 ht2 ht21 hs0 hsq hG0 hGP1 htan0 htan1

/-- Cell `[1.3950, 1.4091]` of the pointwise pair bound. -/
theorem wtw_cell_5 {r t : ℝ} (hr : 0 < r) (hlo : (69750721861970085569771033566673481405937474009207358789697 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ r) (hhi : r ≤ (70453415823642945423027542420890912183387725454617591267773 / 50000000000000000000000000000000000000000000000000000000000 : ℝ))
    (ht100 : 100 ≤ t) (hz157 : (157.9 : ℝ) ≤ r * t) :
    1.3236 * √r ≤ Real.exp ((BookE.E r - 0.1598) * t) + Real.exp ((BookE.E r - 0.1065 * r) * t) := by
  have hb : (1510789 / 10000000 : ℝ) ≤ BookE.E (69750721861970085569771033566673481405937474009207358789697 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) :=
    wtw_E_ge_cert (r0 := (69750721861970085569771033566673481405937474009207358789697 / 50000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (85820529 / 50000000 : ℝ)) (sU := (1716410581 / 1000000000 : ℝ)) (x := (59850253 / 100000000 : ℝ)) (uU := (23308413 / 20000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (59850253 / 100000000 : ℝ)) / (1 + (59850253 / 100000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (59850253 / 100000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hc : (216129 / 2000000 : ℝ) ≤ BookE.E (70453415823642945423027542420890912183387725454617591267773 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) / (70453415823642945423027542420890912183387725454617591267773 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < (70453415823642945423027542420890912183387725454617591267773 / 50000000000000000000000000000000000000000000000000000000000 : ℝ))]
    exact wtw_E_ge_cert (r0 := (70453415823642945423027542420890912183387725454617591267773 / 50000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (345570457 / 200000000 : ℝ)) (sU := (863926143 / 500000000 : ℝ)) (x := (60326291 / 100000000 : ℝ)) (uU := (583936243 / 500000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (60326291 / 100000000 : ℝ)) / (1 + (60326291 / 100000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (60326291 / 100000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hEb : (1510789 / 10000000 : ℝ) ≤ BookE.E r :=
    le_trans hb (wtw_E_mono (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (69750721861970085569771033566673481405937474009207358789697 / 50000000000000000000000000000000000000000000000000000000000 : ℝ))) (Set.mem_Ioi.mpr hr) hlo)
  have hEc : (216129 / 2000000 : ℝ) ≤ BookE.E r / r :=
    le_trans hc (BookL1523.lemma_15_23 (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (70453415823642945423027542420890912183387725454617591267773 / 50000000000000000000000000000000000000000000000000000000000 : ℝ))) hhi)
  have hy : (-87211 / 10000000 : ℝ) = (1510789 / 10000000 : ℝ) - 0.1598 := by norm_num
  have hY : (-87211 / 10000000 : ℝ) * t ≤ (BookE.E r - 0.1598) * t := by
    rw [hy]
    exact mul_le_mul_of_nonneg_right (by linarith [hEb]) (by linarith [ht100])
  have hq : (218250008706104397747813564030121323319178356174809825652961913 / 100000000000000000000000000000000000000000000000000000000000000000 : ℝ) = ((216129 / 2000000 : ℝ) - 0.1065) * (69750721861970085569771033566673481405937474009207358789697 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hX : (218250008706104397747813564030121323319178356174809825652961913 / 100000000000000000000000000000000000000000000000000000000000000000 : ℝ) * t ≤ (BookE.E r - 0.1065 * r) * t := by
    rw [hq]
    have hr0 := hr.ne'
    have hrt : (BookE.E r - 0.1065 * r) * t = (BookE.E r / r - 0.1065) * (r * t) := by field_simp
    rw [hrt]
    have h2 : ((216129 / 2000000 : ℝ) - 0.1065) ≤ BookE.E r / r - 0.1065 := by linarith [hEc]
    have h3 : ((69750721861970085569771033566673481405937474009207358789697 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) : ℝ) * t ≤ r * t := by nlinarith [hr, ht100, hlo]
    have h4 : (0:ℝ) ≤ ((216129 / 2000000 : ℝ) - 0.1065) := by norm_num
    have h5 : (0:ℝ) ≤ r * t := by nlinarith [hr, ht100]
    calc (((216129 / 2000000 : ℝ) - 0.1065) * (69750721861970085569771033566673481405937474009207358789697 / 50000000000000000000000000000000000000000000000000000000000 : ℝ)) * t = ((216129 / 2000000 : ℝ) - 0.1065) * ((69750721861970085569771033566673481405937474009207358789697 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) * t) := by ring
      _ ≤ ((216129 / 2000000 : ℝ) - 0.1065) * (r * t) := mul_le_mul_of_nonneg_left h3 h4
      _ ≤ (BookE.E r / r - 0.1065) * (r * t) := mul_le_mul_of_nonneg_right h2 h5
  have ht0 : (112059861 / 1000000 : ℝ) ≤ t := by
    have h1 : (157.9 : ℝ) / (70453415823642945423027542420890912183387725454617591267773 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ t := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (70453415823642945423027542420890912183387725454617591267773 / 50000000000000000000000000000000000000000000000000000000000 : ℝ))]
      nlinarith [hz157, hhi, hr, ht100]
    have h2 : (112059861 / 1000000 : ℝ) ≤ max 100 ((157.9 : ℝ) / (70453415823642945423027542420890912183387725454617591267773 / 50000000000000000000000000000000000000000000000000000000000 : ℝ)) := by norm_num
    exact le_trans h2 (max_le ht100 h1)
  have hsq : r ≤ (14838023 / 12500000 : ℝ) ^ 2 := by
    have h : (70453415823642945423027542420890912183387725454617591267773 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (14838023 / 12500000 : ℝ) ^ 2 := by norm_num
    linarith [hhi, h]
  have hs0 : (0:ℝ) ≤ (14838023 / 12500000 : ℝ) := by norm_num
  have ht2 : (112059861 / 1000000 : ℝ) ≤ (913419027 / 8000000 : ℝ) := by norm_num
  have ht21 : (913419027 / 8000000 : ℝ) ≤ (129 : ℝ) := by norm_num
  have hG0 : 1.3236 * (14838023 / 12500000 : ℝ) ≤ Real.exp ((-87211 / 10000000 : ℝ) * (112059861 / 1000000 : ℝ)) + Real.exp ((218250008706104397747813564030121323319178356174809825652961913 / 100000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (112059861 / 1000000 : ℝ)) := by
    refine le_trans ?_ (add_le_add (wtw_exp_ge_pow32 _ (by norm_num)) (wtw_exp_ge_pow32 _ (by norm_num)))
    norm_num
  have hyb : ((-87211 / 10000000 : ℝ)) * (((1 - ((-87211 / 10000000 : ℝ)) * ((129 : ℝ)) / 128) ^ 128)⁻¹) ≤ ((-87211 / 10000000 : ℝ)) * Real.exp (((-87211 / 10000000 : ℝ)) * ((129 : ℝ))) := by
    exact mul_le_mul_of_nonpos_left (wtw_exp_le_inv_pow32 _ (by norm_num)) (by norm_num)
  have hqb : ((218250008706104397747813564030121323319178356174809825652961913 / 100000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((218250008706104397747813564030121323319178356174809825652961913 / 100000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((129 : ℝ)) / 128) ^ 128) ≤ ((218250008706104397747813564030121323319178356174809825652961913 / 100000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * Real.exp (((218250008706104397747813564030121323319178356174809825652961913 / 100000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((129 : ℝ))) := by
    exact mul_le_mul_of_nonneg_left (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)
  have hGP1 : 0 ≤ (-87211 / 10000000 : ℝ) * Real.exp ((-87211 / 10000000 : ℝ) * (129 : ℝ)) + (218250008706104397747813564030121323319178356174809825652961913 / 100000000000000000000000000000000000000000000000000000000000000000 : ℝ) * Real.exp ((218250008706104397747813564030121323319178356174809825652961913 / 100000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (129 : ℝ)) := by
    have hnum : (0:ℝ) ≤ ((-87211 / 10000000 : ℝ)) * (((1 - ((-87211 / 10000000 : ℝ)) * ((129 : ℝ)) / 128) ^ 128)⁻¹) + ((218250008706104397747813564030121323319178356174809825652961913 / 100000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((218250008706104397747813564030121323319178356174809825652961913 / 100000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((129 : ℝ)) / 128) ^ 128) := by norm_num
    linarith [hyb, hqb, hnum]
  have htan0 : 1.3236 * (14838023 / 12500000 : ℝ) ≤ Real.exp ((-87211 / 10000000 : ℝ) * (112059861 / 1000000 : ℝ)) * (1 + (-87211 / 10000000 : ℝ) * ((913419027 / 8000000 : ℝ) - (112059861 / 1000000 : ℝ))) + Real.exp ((218250008706104397747813564030121323319178356174809825652961913 / 100000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (112059861 / 1000000 : ℝ)) * (1 + (218250008706104397747813564030121323319178356174809825652961913 / 100000000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((913419027 / 8000000 : ℝ) - (112059861 / 1000000 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  have htan1 : 1.3236 * (14838023 / 12500000 : ℝ) ≤ Real.exp ((-87211 / 10000000 : ℝ) * (129 : ℝ)) * (1 + (-87211 / 10000000 : ℝ) * ((913419027 / 8000000 : ℝ) - (129 : ℝ))) + Real.exp ((218250008706104397747813564030121323319178356174809825652961913 / 100000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (129 : ℝ)) * (1 + (218250008706104397747813564030121323319178356174809825652961913 / 100000000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((913419027 / 8000000 : ℝ) - (129 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  exact wtw_pair_cell (by linarith [hr]) hY hX ht0 ht2 ht21 hs0 hsq hG0 hGP1 htan0 htan1

/-- Cell `[1.4091, 1.4211]` of the pointwise pair bound. -/
theorem wtw_cell_6 {r t : ℝ} (hr : 0 < r) (hlo : (70453415823642945423027542420890912183387725454617591267773 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ r) (hhi : r ≤ (28422597996959919861298115242703288821291976809321567705781 / 20000000000000000000000000000000000000000000000000000000000 : ℝ))
    (ht100 : 100 ≤ t) (hz157 : (157.9 : ℝ) ≤ r * t) :
    1.3236 * √r ≤ Real.exp ((BookE.E r - 0.1598) * t) + Real.exp ((BookE.E r - 0.1065 * r) * t) := by
  have hb : (1522703 / 10000000 : ℝ) ≤ BookE.E (70453415823642945423027542420890912183387725454617591267773 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) :=
    wtw_E_ge_cert (r0 := (70453415823642945423027542420890912183387725454617591267773 / 50000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (345570457 / 200000000 : ℝ)) (sU := (863926143 / 500000000 : ℝ)) (x := (60326291 / 100000000 : ℝ)) (uU := (583936243 / 500000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (60326291 / 100000000 : ℝ)) / (1 + (60326291 / 100000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (60326291 / 100000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hc : (1078633 / 10000000 : ℝ) ≤ BookE.E (28422597996959919861298115242703288821291976809321567705781 / 20000000000000000000000000000000000000000000000000000000000 : ℝ) / (28422597996959919861298115242703288821291976809321567705781 / 20000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < (28422597996959919861298115242703288821291976809321567705781 / 20000000000000000000000000000000000000000000000000000000000 : ℝ))]
    exact wtw_E_ge_cert (r0 := (28422597996959919861298115242703288821291976809321567705781 / 20000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (1737702561 / 1000000000 : ℝ)) (sU := (868851281 / 500000000 : ℝ)) (x := (60733127 / 100000000 : ℝ)) (uU := (58498959 / 50000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (60733127 / 100000000 : ℝ)) / (1 + (60733127 / 100000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (60733127 / 100000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hEb : (1522703 / 10000000 : ℝ) ≤ BookE.E r :=
    le_trans hb (wtw_E_mono (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (70453415823642945423027542420890912183387725454617591267773 / 50000000000000000000000000000000000000000000000000000000000 : ℝ))) (Set.mem_Ioi.mpr hr) hlo)
  have hEc : (1078633 / 10000000 : ℝ) ≤ BookE.E r / r :=
    le_trans hc (BookL1523.lemma_15_23 (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (28422597996959919861298115242703288821291976809321567705781 / 20000000000000000000000000000000000000000000000000000000000 : ℝ))) hhi)
  have hy : (-75297 / 10000000 : ℝ) = (1522703 / 10000000 : ℝ) - 0.1598 := by norm_num
  have hY : (-75297 / 10000000 : ℝ) * t ≤ (BookE.E r - 0.1598) * t := by
    rw [hy]
    exact mul_le_mul_of_nonneg_right (by linarith [hEb]) (by linarith [ht100])
  have hq : (960491417923724274952134485824005805796124861122801621753549309 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) = ((1078633 / 10000000 : ℝ) - 0.1065) * (70453415823642945423027542420890912183387725454617591267773 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hX : (960491417923724274952134485824005805796124861122801621753549309 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * t ≤ (BookE.E r - 0.1065 * r) * t := by
    rw [hq]
    have hr0 := hr.ne'
    have hrt : (BookE.E r - 0.1065 * r) * t = (BookE.E r / r - 0.1065) * (r * t) := by field_simp
    rw [hrt]
    have h2 : ((1078633 / 10000000 : ℝ) - 0.1065) ≤ BookE.E r / r - 0.1065 := by linarith [hEc]
    have h3 : ((70453415823642945423027542420890912183387725454617591267773 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) : ℝ) * t ≤ r * t := by nlinarith [hr, ht100, hlo]
    have h4 : (0:ℝ) ≤ ((1078633 / 10000000 : ℝ) - 0.1065) := by norm_num
    have h5 : (0:ℝ) ≤ r * t := by nlinarith [hr, ht100]
    calc (((1078633 / 10000000 : ℝ) - 0.1065) * (70453415823642945423027542420890912183387725454617591267773 / 50000000000000000000000000000000000000000000000000000000000 : ℝ)) * t = ((1078633 / 10000000 : ℝ) - 0.1065) * ((70453415823642945423027542420890912183387725454617591267773 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) * t) := by ring
      _ ≤ ((1078633 / 10000000 : ℝ) - 0.1065) * (r * t) := mul_le_mul_of_nonneg_left h3 h4
      _ ≤ (BookE.E r / r - 0.1065) * (r * t) := mul_le_mul_of_nonneg_right h2 h5
  have ht0 : (111108773 / 1000000 : ℝ) ≤ t := by
    have h1 : (157.9 : ℝ) / (28422597996959919861298115242703288821291976809321567705781 / 20000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ t := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (28422597996959919861298115242703288821291976809321567705781 / 20000000000000000000000000000000000000000000000000000000000 : ℝ))]
      nlinarith [hz157, hhi, hr, ht100]
    have h2 : (111108773 / 1000000 : ℝ) ≤ max 100 ((157.9 : ℝ) / (28422597996959919861298115242703288821291976809321567705781 / 20000000000000000000000000000000000000000000000000000000000 : ℝ)) := by norm_num
    exact le_trans h2 (max_le ht100 h1)
  have hsq : r ≤ (119211153 / 100000000 : ℝ) ^ 2 := by
    have h : (28422597996959919861298115242703288821291976809321567705781 / 20000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (119211153 / 100000000 : ℝ) ^ 2 := by norm_num
    linarith [hhi, h]
  have hs0 : (0:ℝ) ≤ (119211153 / 100000000 : ℝ) := by norm_num
  have ht2 : (111108773 / 1000000 : ℝ) ≤ (923761411 / 8000000 : ℝ) := by norm_num
  have ht21 : (923761411 / 8000000 : ℝ) ≤ (146 : ℝ) := by norm_num
  have hG0 : 1.3236 * (119211153 / 100000000 : ℝ) ≤ Real.exp ((-75297 / 10000000 : ℝ) * (111108773 / 1000000 : ℝ)) + Real.exp ((960491417923724274952134485824005805796124861122801621753549309 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (111108773 / 1000000 : ℝ)) := by
    refine le_trans ?_ (add_le_add (wtw_exp_ge_pow32 _ (by norm_num)) (wtw_exp_ge_pow32 _ (by norm_num)))
    norm_num
  have hyb : ((-75297 / 10000000 : ℝ)) * (((1 - ((-75297 / 10000000 : ℝ)) * ((146 : ℝ)) / 128) ^ 128)⁻¹) ≤ ((-75297 / 10000000 : ℝ)) * Real.exp (((-75297 / 10000000 : ℝ)) * ((146 : ℝ))) := by
    exact mul_le_mul_of_nonpos_left (wtw_exp_le_inv_pow32 _ (by norm_num)) (by norm_num)
  have hqb : ((960491417923724274952134485824005805796124861122801621753549309 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((960491417923724274952134485824005805796124861122801621753549309 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((146 : ℝ)) / 128) ^ 128) ≤ ((960491417923724274952134485824005805796124861122801621753549309 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * Real.exp (((960491417923724274952134485824005805796124861122801621753549309 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((146 : ℝ))) := by
    exact mul_le_mul_of_nonneg_left (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)
  have hGP1 : 0 ≤ (-75297 / 10000000 : ℝ) * Real.exp ((-75297 / 10000000 : ℝ) * (146 : ℝ)) + (960491417923724274952134485824005805796124861122801621753549309 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * Real.exp ((960491417923724274952134485824005805796124861122801621753549309 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (146 : ℝ)) := by
    have hnum : (0:ℝ) ≤ ((-75297 / 10000000 : ℝ)) * (((1 - ((-75297 / 10000000 : ℝ)) * ((146 : ℝ)) / 128) ^ 128)⁻¹) + ((960491417923724274952134485824005805796124861122801621753549309 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((960491417923724274952134485824005805796124861122801621753549309 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((146 : ℝ)) / 128) ^ 128) := by norm_num
    linarith [hyb, hqb, hnum]
  have htan0 : 1.3236 * (119211153 / 100000000 : ℝ) ≤ Real.exp ((-75297 / 10000000 : ℝ) * (111108773 / 1000000 : ℝ)) * (1 + (-75297 / 10000000 : ℝ) * ((923761411 / 8000000 : ℝ) - (111108773 / 1000000 : ℝ))) + Real.exp ((960491417923724274952134485824005805796124861122801621753549309 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (111108773 / 1000000 : ℝ)) * (1 + (960491417923724274952134485824005805796124861122801621753549309 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((923761411 / 8000000 : ℝ) - (111108773 / 1000000 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  have htan1 : 1.3236 * (119211153 / 100000000 : ℝ) ≤ Real.exp ((-75297 / 10000000 : ℝ) * (146 : ℝ)) * (1 + (-75297 / 10000000 : ℝ) * ((923761411 / 8000000 : ℝ) - (146 : ℝ))) + Real.exp ((960491417923724274952134485824005805796124861122801621753549309 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (146 : ℝ)) * (1 + (960491417923724274952134485824005805796124861122801621753549309 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((923761411 / 8000000 : ℝ) - (146 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  exact wtw_pair_cell (by linarith [hr]) hY hX ht0 ht2 ht21 hs0 hsq hG0 hGP1 htan0 htan1

/-- Cell `[1.4211, 1.4316]` of the pointwise pair bound. -/
theorem wtw_cell_7 {r t : ℝ} (hr : 0 < r) (hlo : (28422597996959919861298115242703288821291976809321567705781 / 20000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ r) (hhi : r ≤ (143160465515933435690727935542622154487782906725511969104467 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))
    (ht100 : 100 ≤ t) (hz157 : (157.9 : ℝ) ≤ r * t) :
    1.3236 * √r ≤ Real.exp ((BookE.E r - 0.1598) * t) + Real.exp ((BookE.E r - 0.1065 * r) * t) := by
  have hb : (766439 / 5000000 : ℝ) ≤ BookE.E (28422597996959919861298115242703288821291976809321567705781 / 20000000000000000000000000000000000000000000000000000000000 : ℝ) :=
    wtw_E_ge_cert (r0 := (28422597996959919861298115242703288821291976809321567705781 / 20000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (1737702561 / 1000000000 : ℝ)) (sU := (868851281 / 500000000 : ℝ)) (x := (60733127 / 100000000 : ℝ)) (uU := (58498959 / 50000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (60733127 / 100000000 : ℝ)) / (1 + (60733127 / 100000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (60733127 / 100000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hc : (1076887 / 10000000 : ℝ) ≤ BookE.E (143160465515933435690727935542622154487782906725511969104467 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) / (143160465515933435690727935542622154487782906725511969104467 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < (143160465515933435690727935542622154487782906725511969104467 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))]
    exact wtw_E_ge_cert (r0 := (143160465515933435690727935542622154487782906725511969104467 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (1746279441 / 1000000000 : ℝ)) (sU := (873139721 / 500000000 : ℝ)) (x := (61085163 / 100000000 : ℝ)) (uU := (585905223 / 500000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (61085163 / 100000000 : ℝ)) / (1 + (61085163 / 100000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (61085163 / 100000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hEb : (766439 / 5000000 : ℝ) ≤ BookE.E r :=
    le_trans hb (wtw_E_mono (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (28422597996959919861298115242703288821291976809321567705781 / 20000000000000000000000000000000000000000000000000000000000 : ℝ))) (Set.mem_Ioi.mpr hr) hlo)
  have hEc : (1076887 / 10000000 : ℝ) ≤ BookE.E r / r :=
    le_trans hc (BookL1523.lemma_15_23 (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (143160465515933435690727935542622154487782906725511969104467 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))) hhi)
  have hy : (-32561 / 5000000 : ℝ) = (766439 / 5000000 : ℝ) - 0.1598 := by norm_num
  have hY : (-32561 / 5000000 : ℝ) * t ≤ (BookE.E r - 0.1598) * t := by
    rw [hy]
    exact mul_le_mul_of_nonneg_right (by linarith [hEb]) (by linarith [ht100])
  have hq : (337859422389862567391250695890013994218697728332405475318618747 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ) = ((1076887 / 10000000 : ℝ) - 0.1065) * (28422597996959919861298115242703288821291976809321567705781 / 20000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hX : (337859422389862567391250695890013994218697728332405475318618747 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ) * t ≤ (BookE.E r - 0.1065 * r) * t := by
    rw [hq]
    have hr0 := hr.ne'
    have hrt : (BookE.E r - 0.1065 * r) * t = (BookE.E r / r - 0.1065) * (r * t) := by field_simp
    rw [hrt]
    have h2 : ((1076887 / 10000000 : ℝ) - 0.1065) ≤ BookE.E r / r - 0.1065 := by linarith [hEc]
    have h3 : ((28422597996959919861298115242703288821291976809321567705781 / 20000000000000000000000000000000000000000000000000000000000 : ℝ) : ℝ) * t ≤ r * t := by nlinarith [hr, ht100, hlo]
    have h4 : (0:ℝ) ≤ ((1076887 / 10000000 : ℝ) - 0.1065) := by norm_num
    have h5 : (0:ℝ) ≤ r * t := by nlinarith [hr, ht100]
    calc (((1076887 / 10000000 : ℝ) - 0.1065) * (28422597996959919861298115242703288821291976809321567705781 / 20000000000000000000000000000000000000000000000000000000000 : ℝ)) * t = ((1076887 / 10000000 : ℝ) - 0.1065) * ((28422597996959919861298115242703288821291976809321567705781 / 20000000000000000000000000000000000000000000000000000000000 : ℝ) * t) := by ring
      _ ≤ ((1076887 / 10000000 : ℝ) - 0.1065) * (r * t) := mul_le_mul_of_nonneg_left h3 h4
      _ ≤ (BookE.E r / r - 0.1065) * (r * t) := mul_le_mul_of_nonneg_right h2 h5
  have ht0 : (110295813 / 1000000 : ℝ) ≤ t := by
    have h1 : (157.9 : ℝ) / (143160465515933435690727935542622154487782906725511969104467 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ t := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (143160465515933435690727935542622154487782906725511969104467 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))]
      nlinarith [hz157, hhi, hr, ht100]
    have h2 : (110295813 / 1000000 : ℝ) ≤ max 100 ((157.9 : ℝ) / (143160465515933435690727935542622154487782906725511969104467 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) := by norm_num
    exact le_trans h2 (max_le ht100 h1)
  have hsq : r ≤ (119649683 / 100000000 : ℝ) ^ 2 := by
    have h : (143160465515933435690727935542622154487782906725511969104467 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (119649683 / 100000000 : ℝ) ^ 2 := by norm_num
    linarith [hhi, h]
  have hs0 : (0:ℝ) ≤ (119649683 / 100000000 : ℝ) := by norm_num
  have ht2 : (110295813 / 1000000 : ℝ) ≤ (938070691 / 8000000 : ℝ) := by norm_num
  have ht21 : (938070691 / 8000000 : ℝ) ≤ (166 : ℝ) := by norm_num
  have hG0 : 1.3236 * (119649683 / 100000000 : ℝ) ≤ Real.exp ((-32561 / 5000000 : ℝ) * (110295813 / 1000000 : ℝ)) + Real.exp ((337859422389862567391250695890013994218697728332405475318618747 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (110295813 / 1000000 : ℝ)) := by
    refine le_trans ?_ (add_le_add (wtw_exp_ge_pow32 _ (by norm_num)) (wtw_exp_ge_pow32 _ (by norm_num)))
    norm_num
  have hyb : ((-32561 / 5000000 : ℝ)) * (((1 - ((-32561 / 5000000 : ℝ)) * ((166 : ℝ)) / 128) ^ 128)⁻¹) ≤ ((-32561 / 5000000 : ℝ)) * Real.exp (((-32561 / 5000000 : ℝ)) * ((166 : ℝ))) := by
    exact mul_le_mul_of_nonpos_left (wtw_exp_le_inv_pow32 _ (by norm_num)) (by norm_num)
  have hqb : ((337859422389862567391250695890013994218697728332405475318618747 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((337859422389862567391250695890013994218697728332405475318618747 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((166 : ℝ)) / 128) ^ 128) ≤ ((337859422389862567391250695890013994218697728332405475318618747 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * Real.exp (((337859422389862567391250695890013994218697728332405475318618747 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((166 : ℝ))) := by
    exact mul_le_mul_of_nonneg_left (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)
  have hGP1 : 0 ≤ (-32561 / 5000000 : ℝ) * Real.exp ((-32561 / 5000000 : ℝ) * (166 : ℝ)) + (337859422389862567391250695890013994218697728332405475318618747 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ) * Real.exp ((337859422389862567391250695890013994218697728332405475318618747 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (166 : ℝ)) := by
    have hnum : (0:ℝ) ≤ ((-32561 / 5000000 : ℝ)) * (((1 - ((-32561 / 5000000 : ℝ)) * ((166 : ℝ)) / 128) ^ 128)⁻¹) + ((337859422389862567391250695890013994218697728332405475318618747 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((337859422389862567391250695890013994218697728332405475318618747 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((166 : ℝ)) / 128) ^ 128) := by norm_num
    linarith [hyb, hqb, hnum]
  have htan0 : 1.3236 * (119649683 / 100000000 : ℝ) ≤ Real.exp ((-32561 / 5000000 : ℝ) * (110295813 / 1000000 : ℝ)) * (1 + (-32561 / 5000000 : ℝ) * ((938070691 / 8000000 : ℝ) - (110295813 / 1000000 : ℝ))) + Real.exp ((337859422389862567391250695890013994218697728332405475318618747 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (110295813 / 1000000 : ℝ)) * (1 + (337859422389862567391250695890013994218697728332405475318618747 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((938070691 / 8000000 : ℝ) - (110295813 / 1000000 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  have htan1 : 1.3236 * (119649683 / 100000000 : ℝ) ≤ Real.exp ((-32561 / 5000000 : ℝ) * (166 : ℝ)) * (1 + (-32561 / 5000000 : ℝ) * ((938070691 / 8000000 : ℝ) - (166 : ℝ))) + Real.exp ((337859422389862567391250695890013994218697728332405475318618747 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (166 : ℝ)) * (1 + (337859422389862567391250695890013994218697728332405475318618747 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((938070691 / 8000000 : ℝ) - (166 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  exact wtw_pair_cell (by linarith [hr]) hY hX ht0 ht2 ht21 hs0 hsq hG0 hGP1 htan0 htan1

/-- Cell `[1.4316, 1.4408]` of the pointwise pair bound. -/
theorem wtw_cell_8 {r t : ℝ} (hr : 0 < r) (hlo : (143160465515933435690727935542622154487782906725511969104467 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ r) (hhi : r ≤ (144079892544065822341496814296227117075353383549166215873047 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))
    (ht100 : 100 ≤ t) (hz157 : (157.9 : ℝ) ≤ r * t) :
    1.3236 * √r ≤ Real.exp ((BookE.E r - 0.1598) * t) + Real.exp ((BookE.E r - 0.1065 * r) * t) := by
  have hb : (1541677 / 10000000 : ℝ) ≤ BookE.E (143160465515933435690727935542622154487782906725511969104467 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) :=
    wtw_E_ge_cert (r0 := (143160465515933435690727935542622154487782906725511969104467 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (1746279441 / 1000000000 : ℝ)) (sU := (873139721 / 500000000 : ℝ)) (x := (61085163 / 100000000 : ℝ)) (uU := (585905223 / 500000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (61085163 / 100000000 : ℝ)) / (1 + (61085163 / 100000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (61085163 / 100000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hc : (215071 / 2000000 : ℝ) ≤ BookE.E (144079892544065822341496814296227117075353383549166215873047 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) / (144079892544065822341496814296227117075353383549166215873047 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < (144079892544065822341496814296227117075353383549166215873047 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))]
    exact wtw_E_ge_cert (r0 := (144079892544065822341496814296227117075353383549166215873047 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (27403513 / 15625000 : ℝ)) (sU := (1753824833 / 1000000000 : ℝ)) (x := (61393193 / 100000000 : ℝ)) (uU := (586709557 / 500000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (61393193 / 100000000 : ℝ)) / (1 + (61393193 / 100000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (61393193 / 100000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hEb : (1541677 / 10000000 : ℝ) ≤ BookE.E r :=
    le_trans hb (wtw_E_mono (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (143160465515933435690727935542622154487782906725511969104467 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))) (Set.mem_Ioi.mpr hr) hlo)
  have hEc : (215071 / 2000000 : ℝ) ≤ BookE.E r / r :=
    le_trans hc (BookL1523.lemma_15_23 (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (144079892544065822341496814296227117075353383549166215873047 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))) hhi)
  have hy : (-56323 / 10000000 : ℝ) = (1541677 / 10000000 : ℝ) - 0.1598 := by norm_num
  have hY : (-56323 / 10000000 : ℝ) * t ≤ (BookE.E r - 0.1598) * t := by
    rw [hy]
    exact mul_le_mul_of_nonneg_right (by linarith [hEb]) (by linarith [ht100])
  have hq : (296485324083498145315497554508770481944198399828535288015351157 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ) = ((215071 / 2000000 : ℝ) - 0.1065) * (143160465515933435690727935542622154487782906725511969104467 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hX : (296485324083498145315497554508770481944198399828535288015351157 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ) * t ≤ (BookE.E r - 0.1065 * r) * t := by
    rw [hq]
    have hr0 := hr.ne'
    have hrt : (BookE.E r - 0.1065 * r) * t = (BookE.E r / r - 0.1065) * (r * t) := by field_simp
    rw [hrt]
    have h2 : ((215071 / 2000000 : ℝ) - 0.1065) ≤ BookE.E r / r - 0.1065 := by linarith [hEc]
    have h3 : ((143160465515933435690727935542622154487782906725511969104467 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) : ℝ) * t ≤ r * t := by nlinarith [hr, ht100, hlo]
    have h4 : (0:ℝ) ≤ ((215071 / 2000000 : ℝ) - 0.1065) := by norm_num
    have h5 : (0:ℝ) ≤ r * t := by nlinarith [hr, ht100]
    calc (((215071 / 2000000 : ℝ) - 0.1065) * (143160465515933435690727935542622154487782906725511969104467 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) * t = ((215071 / 2000000 : ℝ) - 0.1065) * ((143160465515933435690727935542622154487782906725511969104467 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) * t) := by ring
      _ ≤ ((215071 / 2000000 : ℝ) - 0.1065) * (r * t) := mul_le_mul_of_nonneg_left h3 h4
      _ ≤ (BookE.E r / r - 0.1065) * (r * t) := mul_le_mul_of_nonneg_right h2 h5
  have ht0 : (4383679 / 40000 : ℝ) ≤ t := by
    have h1 : (157.9 : ℝ) / (144079892544065822341496814296227117075353383549166215873047 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ t := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (144079892544065822341496814296227117075353383549166215873047 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))]
      nlinarith [hz157, hhi, hr, ht100]
    have h2 : (4383679 / 40000 : ℝ) ≤ max 100 ((157.9 : ℝ) / (144079892544065822341496814296227117075353383549166215873047 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) := by norm_num
    exact le_trans h2 (max_le ht100 h1)
  have hsq : r ≤ (30008321 / 25000000 : ℝ) ^ 2 := by
    have h : (144079892544065822341496814296227117075353383549166215873047 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (30008321 / 25000000 : ℝ) ^ 2 := by norm_num
    linarith [hhi, h]
  have hs0 : (0:ℝ) ≤ (30008321 / 25000000 : ℝ) := by norm_num
  have ht2 : (4383679 / 40000 : ℝ) ≤ (38245753 / 320000 : ℝ) := by norm_num
  have ht21 : (38245753 / 320000 : ℝ) ≤ (189 : ℝ) := by norm_num
  have hG0 : 1.3236 * (30008321 / 25000000 : ℝ) ≤ Real.exp ((-56323 / 10000000 : ℝ) * (4383679 / 40000 : ℝ)) + Real.exp ((296485324083498145315497554508770481944198399828535288015351157 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (4383679 / 40000 : ℝ)) := by
    refine le_trans ?_ (add_le_add (wtw_exp_ge_pow32 _ (by norm_num)) (wtw_exp_ge_pow32 _ (by norm_num)))
    norm_num
  have hyb : ((-56323 / 10000000 : ℝ)) * (((1 - ((-56323 / 10000000 : ℝ)) * ((189 : ℝ)) / 128) ^ 128)⁻¹) ≤ ((-56323 / 10000000 : ℝ)) * Real.exp (((-56323 / 10000000 : ℝ)) * ((189 : ℝ))) := by
    exact mul_le_mul_of_nonpos_left (wtw_exp_le_inv_pow32 _ (by norm_num)) (by norm_num)
  have hqb : ((296485324083498145315497554508770481944198399828535288015351157 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((296485324083498145315497554508770481944198399828535288015351157 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((189 : ℝ)) / 128) ^ 128) ≤ ((296485324083498145315497554508770481944198399828535288015351157 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * Real.exp (((296485324083498145315497554508770481944198399828535288015351157 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((189 : ℝ))) := by
    exact mul_le_mul_of_nonneg_left (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)
  have hGP1 : 0 ≤ (-56323 / 10000000 : ℝ) * Real.exp ((-56323 / 10000000 : ℝ) * (189 : ℝ)) + (296485324083498145315497554508770481944198399828535288015351157 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ) * Real.exp ((296485324083498145315497554508770481944198399828535288015351157 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (189 : ℝ)) := by
    have hnum : (0:ℝ) ≤ ((-56323 / 10000000 : ℝ)) * (((1 - ((-56323 / 10000000 : ℝ)) * ((189 : ℝ)) / 128) ^ 128)⁻¹) + ((296485324083498145315497554508770481944198399828535288015351157 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((296485324083498145315497554508770481944198399828535288015351157 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((189 : ℝ)) / 128) ^ 128) := by norm_num
    linarith [hyb, hqb, hnum]
  have htan0 : 1.3236 * (30008321 / 25000000 : ℝ) ≤ Real.exp ((-56323 / 10000000 : ℝ) * (4383679 / 40000 : ℝ)) * (1 + (-56323 / 10000000 : ℝ) * ((38245753 / 320000 : ℝ) - (4383679 / 40000 : ℝ))) + Real.exp ((296485324083498145315497554508770481944198399828535288015351157 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (4383679 / 40000 : ℝ)) * (1 + (296485324083498145315497554508770481944198399828535288015351157 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((38245753 / 320000 : ℝ) - (4383679 / 40000 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  have htan1 : 1.3236 * (30008321 / 25000000 : ℝ) ≤ Real.exp ((-56323 / 10000000 : ℝ) * (189 : ℝ)) * (1 + (-56323 / 10000000 : ℝ) * ((38245753 / 320000 : ℝ) - (189 : ℝ))) + Real.exp ((296485324083498145315497554508770481944198399828535288015351157 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (189 : ℝ)) * (1 + (296485324083498145315497554508770481944198399828535288015351157 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((38245753 / 320000 : ℝ) - (189 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  exact wtw_pair_cell (by linarith [hr]) hY hX ht0 ht2 ht21 hs0 hsq hG0 hGP1 htan0 htan1

/-- Cell `[1.4408, 1.4489]` of the pointwise pair bound. -/
theorem wtw_cell_9 {r t : ℝ} (hr : 0 < r) (hlo : (144079892544065822341496814296227117075353383549166215873047 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ r) (hhi : r ≤ (144894788261750364689370150449562317044613831664712892098651 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))
    (ht100 : 100 ≤ t) (hz157 : (157.9 : ℝ) ≤ r * t) :
    1.3236 * √r ≤ Real.exp ((BookE.E r - 0.1598) * t) + Real.exp ((BookE.E r - 0.1065 * r) * t) := by
  have hb : (1549371 / 10000000 : ℝ) ≤ BookE.E (144079892544065822341496814296227117075353383549166215873047 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) :=
    wtw_E_ge_cert (r0 := (144079892544065822341496814296227117075353383549166215873047 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (27403513 / 15625000 : ℝ)) (sU := (1753824833 / 1000000000 : ℝ)) (x := (61393193 / 100000000 : ℝ)) (uU := (586709557 / 500000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (61393193 / 100000000 : ℝ)) / (1 + (61393193 / 100000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (61393193 / 100000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hc : (1073999 / 10000000 : ℝ) ≤ BookE.E (144894788261750364689370150449562317044613831664712892098651 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) / (144894788261750364689370150449562317044613831664712892098651 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < (144894788261750364689370150449562317044613831664712892098651 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))]
    exact wtw_E_ge_cert (r0 := (144894788261750364689370150449562317044613831664712892098651 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (44013137 / 25000000 : ℝ)) (sU := (1760525481 / 1000000000 : ℝ)) (x := (61665447 / 100000000 : ℝ)) (uU := (1174845837 / 1000000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (61665447 / 100000000 : ℝ)) / (1 + (61665447 / 100000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (61665447 / 100000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hEb : (1549371 / 10000000 : ℝ) ≤ BookE.E r :=
    le_trans hb (wtw_E_mono (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (144079892544065822341496814296227117075353383549166215873047 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))) (Set.mem_Ioi.mpr hr) hlo)
  have hEc : (1073999 / 10000000 : ℝ) ≤ BookE.E r / r :=
    le_trans hc (BookL1523.lemma_15_23 (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (144894788261750364689370150449562317044613831664712892098651 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))) hhi)
  have hy : (-48629 / 10000000 : ℝ) = (1549371 / 10000000 : ℝ) - 0.1598 := by norm_num
  have hY : (-48629 / 10000000 : ℝ) * t ≤ (BookE.E r - 0.1598) * t := by
    rw [hy]
    exact mul_le_mul_of_nonneg_right (by linarith [hEb]) (by linarith [ht100])
  have hq : (1296574953004048335251129831851747826561105098558946776641549953 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ) = ((1073999 / 10000000 : ℝ) - 0.1065) * (144079892544065822341496814296227117075353383549166215873047 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hX : (1296574953004048335251129831851747826561105098558946776641549953 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * t ≤ (BookE.E r - 0.1065 * r) * t := by
    rw [hq]
    have hr0 := hr.ne'
    have hrt : (BookE.E r - 0.1065 * r) * t = (BookE.E r / r - 0.1065) * (r * t) := by field_simp
    rw [hrt]
    have h2 : ((1073999 / 10000000 : ℝ) - 0.1065) ≤ BookE.E r / r - 0.1065 := by linarith [hEc]
    have h3 : ((144079892544065822341496814296227117075353383549166215873047 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) : ℝ) * t ≤ r * t := by nlinarith [hr, ht100, hlo]
    have h4 : (0:ℝ) ≤ ((1073999 / 10000000 : ℝ) - 0.1065) := by norm_num
    have h5 : (0:ℝ) ≤ r * t := by nlinarith [hr, ht100]
    calc (((1073999 / 10000000 : ℝ) - 0.1065) * (144079892544065822341496814296227117075353383549166215873047 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) * t = ((1073999 / 10000000 : ℝ) - 0.1065) * ((144079892544065822341496814296227117075353383549166215873047 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) * t) := by ring
      _ ≤ ((1073999 / 10000000 : ℝ) - 0.1065) * (r * t) := mul_le_mul_of_nonneg_left h3 h4
      _ ≤ (BookE.E r / r - 0.1065) * (r * t) := mul_le_mul_of_nonneg_right h2 h5
  have ht0 : (13621953 / 125000 : ℝ) ≤ t := by
    have h1 : (157.9 : ℝ) / (144894788261750364689370150449562317044613831664712892098651 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ t := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (144894788261750364689370150449562317044613831664712892098651 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))]
      nlinarith [hz157, hhi, hr, ht100]
    have h2 : (13621953 / 125000 : ℝ) ≤ max 100 ((157.9 : ℝ) / (144894788261750364689370150449562317044613831664712892098651 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) := by norm_num
    exact le_trans h2 (max_le ht100 h1)
  have hsq : r ≤ (30093063 / 25000000 : ℝ) ^ 2 := by
    have h : (144894788261750364689370150449562317044613831664712892098651 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (30093063 / 25000000 : ℝ) ^ 2 := by norm_num
    linarith [hhi, h]
  have hs0 : (0:ℝ) ≤ (30093063 / 25000000 : ℝ) := by norm_num
  have ht2 : (13621953 / 125000 : ℝ) ≤ (122353671 / 1000000 : ℝ) := by norm_num
  have ht21 : (122353671 / 1000000 : ℝ) ≤ (216 : ℝ) := by norm_num
  have hG0 : 1.3236 * (30093063 / 25000000 : ℝ) ≤ Real.exp ((-48629 / 10000000 : ℝ) * (13621953 / 125000 : ℝ)) + Real.exp ((1296574953004048335251129831851747826561105098558946776641549953 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (13621953 / 125000 : ℝ)) := by
    refine le_trans ?_ (add_le_add (wtw_exp_ge_pow32 _ (by norm_num)) (wtw_exp_ge_pow32 _ (by norm_num)))
    norm_num
  have hyb : ((-48629 / 10000000 : ℝ)) * (((1 - ((-48629 / 10000000 : ℝ)) * ((216 : ℝ)) / 128) ^ 128)⁻¹) ≤ ((-48629 / 10000000 : ℝ)) * Real.exp (((-48629 / 10000000 : ℝ)) * ((216 : ℝ))) := by
    exact mul_le_mul_of_nonpos_left (wtw_exp_le_inv_pow32 _ (by norm_num)) (by norm_num)
  have hqb : ((1296574953004048335251129831851747826561105098558946776641549953 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((1296574953004048335251129831851747826561105098558946776641549953 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((216 : ℝ)) / 128) ^ 128) ≤ ((1296574953004048335251129831851747826561105098558946776641549953 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * Real.exp (((1296574953004048335251129831851747826561105098558946776641549953 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((216 : ℝ))) := by
    exact mul_le_mul_of_nonneg_left (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)
  have hGP1 : 0 ≤ (-48629 / 10000000 : ℝ) * Real.exp ((-48629 / 10000000 : ℝ) * (216 : ℝ)) + (1296574953004048335251129831851747826561105098558946776641549953 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * Real.exp ((1296574953004048335251129831851747826561105098558946776641549953 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (216 : ℝ)) := by
    have hnum : (0:ℝ) ≤ ((-48629 / 10000000 : ℝ)) * (((1 - ((-48629 / 10000000 : ℝ)) * ((216 : ℝ)) / 128) ^ 128)⁻¹) + ((1296574953004048335251129831851747826561105098558946776641549953 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((1296574953004048335251129831851747826561105098558946776641549953 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((216 : ℝ)) / 128) ^ 128) := by norm_num
    linarith [hyb, hqb, hnum]
  have htan0 : 1.3236 * (30093063 / 25000000 : ℝ) ≤ Real.exp ((-48629 / 10000000 : ℝ) * (13621953 / 125000 : ℝ)) * (1 + (-48629 / 10000000 : ℝ) * ((122353671 / 1000000 : ℝ) - (13621953 / 125000 : ℝ))) + Real.exp ((1296574953004048335251129831851747826561105098558946776641549953 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (13621953 / 125000 : ℝ)) * (1 + (1296574953004048335251129831851747826561105098558946776641549953 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((122353671 / 1000000 : ℝ) - (13621953 / 125000 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  have htan1 : 1.3236 * (30093063 / 25000000 : ℝ) ≤ Real.exp ((-48629 / 10000000 : ℝ) * (216 : ℝ)) * (1 + (-48629 / 10000000 : ℝ) * ((122353671 / 1000000 : ℝ) - (216 : ℝ))) + Real.exp ((1296574953004048335251129831851747826561105098558946776641549953 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (216 : ℝ)) * (1 + (1296574953004048335251129831851747826561105098558946776641549953 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((122353671 / 1000000 : ℝ) - (216 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  exact wtw_pair_cell (by linarith [hr]) hY hX ht0 ht2 ht21 hs0 hsq hG0 hGP1 htan0 htan1

/-- Cell `[1.4489, 1.4562]` of the pointwise pair bound. -/
theorem wtw_cell_10 {r t : ℝ} (hr : 0 < r) (hlo : (144894788261750364689370150449562317044613831664712892098651 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ r) (hhi : r ≤ (1456234700174546489490894507066893331800594149270122132059 / 1000000000000000000000000000000000000000000000000000000000 : ℝ))
    (ht100 : 100 ≤ t) (hz157 : (157.9 : ℝ) ≤ r * t) :
    1.3236 * √r ≤ Real.exp ((BookE.E r - 0.1598) * t) + Real.exp ((BookE.E r - 0.1065 * r) * t) := by
  have hb : (194521 / 1250000 : ℝ) ≤ BookE.E (144894788261750364689370150449562317044613831664712892098651 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) :=
    wtw_E_ge_cert (r0 := (144894788261750364689370150449562317044613831664712892098651 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (44013137 / 25000000 : ℝ)) (sU := (1760525481 / 1000000000 : ℝ)) (x := (61665447 / 100000000 : ℝ)) (uU := (1174845837 / 1000000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (61665447 / 100000000 : ℝ)) / (1 + (61665447 / 100000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (61665447 / 100000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hc : (536393 / 5000000 : ℝ) ≤ BookE.E (1456234700174546489490894507066893331800594149270122132059 / 1000000000000000000000000000000000000000000000000000000000 : ℝ) / (1456234700174546489490894507066893331800594149270122132059 / 1000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < (1456234700174546489490894507066893331800594149270122132059 / 1000000000000000000000000000000000000000000000000000000000 : ℝ))]
    exact wtw_E_ge_cert (r0 := (1456234700174546489490894507066893331800594149270122132059 / 1000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (883263763 / 500000000 : ℝ)) (sU := (1766527527 / 1000000000 : ℝ)) (x := (619083 / 1000000 : ℝ)) (uU := (1176122343 / 1000000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (619083 / 1000000 : ℝ)) / (1 + (619083 / 1000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (619083 / 1000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hEb : (194521 / 1250000 : ℝ) ≤ BookE.E r :=
    le_trans hb (wtw_E_mono (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (144894788261750364689370150449562317044613831664712892098651 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))) (Set.mem_Ioi.mpr hr) hlo)
  have hEc : (536393 / 5000000 : ℝ) ≤ BookE.E r / r :=
    le_trans hc (BookL1523.lemma_15_23 (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (1456234700174546489490894507066893331800594149270122132059 / 1000000000000000000000000000000000000000000000000000000000 : ℝ))) hhi)
  have hy : (-5229 / 1250000 : ℝ) = (194521 / 1250000 : ℝ) - 0.1598 := by norm_num
  have hY : (-5229 / 1250000 : ℝ) * t ≤ (BookE.E r - 0.1598) * t := by
    rw [hy]
    exact mul_le_mul_of_nonneg_right (by linarith [hEb]) (by linarith [ht100])
  have hq : (564075410702994169735717995700146100254681646670727288940048343 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) = ((536393 / 5000000 : ℝ) - 0.1065) * (144894788261750364689370150449562317044613831664712892098651 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hX : (564075410702994169735717995700146100254681646670727288940048343 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * t ≤ (BookE.E r - 0.1065 * r) * t := by
    rw [hq]
    have hr0 := hr.ne'
    have hrt : (BookE.E r - 0.1065 * r) * t = (BookE.E r / r - 0.1065) * (r * t) := by field_simp
    rw [hrt]
    have h2 : ((536393 / 5000000 : ℝ) - 0.1065) ≤ BookE.E r / r - 0.1065 := by linarith [hEc]
    have h3 : ((144894788261750364689370150449562317044613831664712892098651 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) : ℝ) * t ≤ r * t := by nlinarith [hr, ht100, hlo]
    have h4 : (0:ℝ) ≤ ((536393 / 5000000 : ℝ) - 0.1065) := by norm_num
    have h5 : (0:ℝ) ≤ r * t := by nlinarith [hr, ht100]
    calc (((536393 / 5000000 : ℝ) - 0.1065) * (144894788261750364689370150449562317044613831664712892098651 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) * t = ((536393 / 5000000 : ℝ) - 0.1065) * ((144894788261750364689370150449562317044613831664712892098651 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) * t) := by ring
      _ ≤ ((536393 / 5000000 : ℝ) - 0.1065) * (r * t) := mul_le_mul_of_nonneg_left h3 h4
      _ ≤ (BookE.E r / r - 0.1065) * (r * t) := mul_le_mul_of_nonneg_right h2 h5
  have ht0 : (108430323 / 1000000 : ℝ) ≤ t := by
    have h1 : (157.9 : ℝ) / (1456234700174546489490894507066893331800594149270122132059 / 1000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ t := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (1456234700174546489490894507066893331800594149270122132059 / 1000000000000000000000000000000000000000000000000000000000 : ℝ))]
      nlinarith [hz157, hhi, hr, ht100]
    have h2 : (108430323 / 1000000 : ℝ) ≤ max 100 ((157.9 : ℝ) / (1456234700174546489490894507066893331800594149270122132059 / 1000000000000000000000000000000000000000000000000000000000 : ℝ)) := by norm_num
    exact le_trans h2 (max_le ht100 h1)
  have hsq : r ≤ (2413491 / 2000000 : ℝ) ^ 2 := by
    have h : (1456234700174546489490894507066893331800594149270122132059 / 1000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (2413491 / 2000000 : ℝ) ^ 2 := by norm_num
    linarith [hhi, h]
  have hs0 : (0:ℝ) ≤ (2413491 / 2000000 : ℝ) := by norm_num
  have ht2 : (108430323 / 1000000 : ℝ) ≤ (1007012261 / 8000000 : ℝ) := by norm_num
  have ht21 : (1007012261 / 8000000 : ℝ) ≤ (248 : ℝ) := by norm_num
  have hG0 : 1.3236 * (2413491 / 2000000 : ℝ) ≤ Real.exp ((-5229 / 1250000 : ℝ) * (108430323 / 1000000 : ℝ)) + Real.exp ((564075410702994169735717995700146100254681646670727288940048343 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (108430323 / 1000000 : ℝ)) := by
    refine le_trans ?_ (add_le_add (wtw_exp_ge_pow32 _ (by norm_num)) (wtw_exp_ge_pow32 _ (by norm_num)))
    norm_num
  have hyb : ((-5229 / 1250000 : ℝ)) * (((1 - ((-5229 / 1250000 : ℝ)) * ((248 : ℝ)) / 128) ^ 128)⁻¹) ≤ ((-5229 / 1250000 : ℝ)) * Real.exp (((-5229 / 1250000 : ℝ)) * ((248 : ℝ))) := by
    exact mul_le_mul_of_nonpos_left (wtw_exp_le_inv_pow32 _ (by norm_num)) (by norm_num)
  have hqb : ((564075410702994169735717995700146100254681646670727288940048343 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((564075410702994169735717995700146100254681646670727288940048343 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((248 : ℝ)) / 128) ^ 128) ≤ ((564075410702994169735717995700146100254681646670727288940048343 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * Real.exp (((564075410702994169735717995700146100254681646670727288940048343 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((248 : ℝ))) := by
    exact mul_le_mul_of_nonneg_left (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)
  have hGP1 : 0 ≤ (-5229 / 1250000 : ℝ) * Real.exp ((-5229 / 1250000 : ℝ) * (248 : ℝ)) + (564075410702994169735717995700146100254681646670727288940048343 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * Real.exp ((564075410702994169735717995700146100254681646670727288940048343 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (248 : ℝ)) := by
    have hnum : (0:ℝ) ≤ ((-5229 / 1250000 : ℝ)) * (((1 - ((-5229 / 1250000 : ℝ)) * ((248 : ℝ)) / 128) ^ 128)⁻¹) + ((564075410702994169735717995700146100254681646670727288940048343 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((564075410702994169735717995700146100254681646670727288940048343 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((248 : ℝ)) / 128) ^ 128) := by norm_num
    linarith [hyb, hqb, hnum]
  have htan0 : 1.3236 * (2413491 / 2000000 : ℝ) ≤ Real.exp ((-5229 / 1250000 : ℝ) * (108430323 / 1000000 : ℝ)) * (1 + (-5229 / 1250000 : ℝ) * ((1007012261 / 8000000 : ℝ) - (108430323 / 1000000 : ℝ))) + Real.exp ((564075410702994169735717995700146100254681646670727288940048343 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (108430323 / 1000000 : ℝ)) * (1 + (564075410702994169735717995700146100254681646670727288940048343 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((1007012261 / 8000000 : ℝ) - (108430323 / 1000000 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  have htan1 : 1.3236 * (2413491 / 2000000 : ℝ) ≤ Real.exp ((-5229 / 1250000 : ℝ) * (248 : ℝ)) * (1 + (-5229 / 1250000 : ℝ) * ((1007012261 / 8000000 : ℝ) - (248 : ℝ))) + Real.exp ((564075410702994169735717995700146100254681646670727288940048343 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (248 : ℝ)) * (1 + (564075410702994169735717995700146100254681646670727288940048343 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((1007012261 / 8000000 : ℝ) - (248 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  exact wtw_pair_cell (by linarith [hr]) hY hX ht0 ht2 ht21 hs0 hsq hG0 hGP1 htan0 htan1

/-- Cell `[1.4562, 1.4628]` of the pointwise pair bound. -/
theorem wtw_cell_11 {r t : ℝ} (hr : 0 < r) (hlo : (1456234700174546489490894507066893331800594149270122132059 / 1000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ r) (hhi : r ≤ (29256079121934345454264749958387510409355394668879394234379 / 20000000000000000000000000000000000000000000000000000000000 : ℝ))
    (ht100 : 100 ≤ t) (hz157 : (157.9 : ℝ) ≤ r * t) :
    1.3236 * √r ≤ Real.exp ((BookE.E r - 0.1598) * t) + Real.exp ((BookE.E r - 0.1065 * r) * t) := by
  have hb : (390557 / 2500000 : ℝ) ≤ BookE.E (1456234700174546489490894507066893331800594149270122132059 / 1000000000000000000000000000000000000000000000000000000000 : ℝ) :=
    wtw_E_ge_cert (r0 := (1456234700174546489490894507066893331800594149270122132059 / 1000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (883263763 / 500000000 : ℝ)) (sU := (1766527527 / 1000000000 : ℝ)) (x := (619083 / 1000000 : ℝ)) (uU := (1176122343 / 1000000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (619083 / 1000000 : ℝ)) / (1 + (619083 / 1000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (619083 / 1000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hc : (1071693 / 10000000 : ℝ) ≤ BookE.E (29256079121934345454264749958387510409355394668879394234379 / 20000000000000000000000000000000000000000000000000000000000 : ℝ) / (29256079121934345454264749958387510409355394668879394234379 / 20000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < (29256079121934345454264749958387510409355394668879394234379 / 20000000000000000000000000000000000000000000000000000000000 : ℝ))]
    exact wtw_E_ge_cert (r0 := (29256079121934345454264749958387510409355394668879394234379 / 20000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (885973393 / 500000000 : ℝ)) (sU := (1771946787 / 1000000000 : ℝ)) (x := (15531689 / 25000000 : ℝ)) (uU := (1177273713 / 1000000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (15531689 / 25000000 : ℝ)) / (1 + (15531689 / 25000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (15531689 / 25000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hEb : (390557 / 2500000 : ℝ) ≤ BookE.E r :=
    le_trans hb (wtw_E_mono (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (1456234700174546489490894507066893331800594149270122132059 / 1000000000000000000000000000000000000000000000000000000000 : ℝ))) (Set.mem_Ioi.mpr hr) hlo)
  have hEc : (1071693 / 10000000 : ℝ) ≤ BookE.E r / r :=
    le_trans hc (BookL1523.lemma_15_23 (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (29256079121934345454264749958387510409355394668879394234379 / 20000000000000000000000000000000000000000000000000000000000 : ℝ))) hhi)
  have hy : (-8943 / 2500000 : ℝ) = (390557 / 2500000 : ℝ) - 0.1598 := by norm_num
  have hY : (-8943 / 2500000 : ℝ) * t ≤ (BookE.E r - 0.1598) * t := by
    rw [hy]
    exact mul_le_mul_of_nonneg_right (by linarith [hEb]) (by linarith [ht100])
  have hq : (9746578848268239654162556935798717069741376641064927429870887 / 10000000000000000000000000000000000000000000000000000000000000000 : ℝ) = ((1071693 / 10000000 : ℝ) - 0.1065) * (1456234700174546489490894507066893331800594149270122132059 / 1000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hX : (9746578848268239654162556935798717069741376641064927429870887 / 10000000000000000000000000000000000000000000000000000000000000000 : ℝ) * t ≤ (BookE.E r - 0.1065 * r) * t := by
    rw [hq]
    have hr0 := hr.ne'
    have hrt : (BookE.E r - 0.1065 * r) * t = (BookE.E r / r - 0.1065) * (r * t) := by field_simp
    rw [hrt]
    have h2 : ((1071693 / 10000000 : ℝ) - 0.1065) ≤ BookE.E r / r - 0.1065 := by linarith [hEc]
    have h3 : ((1456234700174546489490894507066893331800594149270122132059 / 1000000000000000000000000000000000000000000000000000000000 : ℝ) : ℝ) * t ≤ r * t := by nlinarith [hr, ht100, hlo]
    have h4 : (0:ℝ) ≤ ((1071693 / 10000000 : ℝ) - 0.1065) := by norm_num
    have h5 : (0:ℝ) ≤ r * t := by nlinarith [hr, ht100]
    calc (((1071693 / 10000000 : ℝ) - 0.1065) * (1456234700174546489490894507066893331800594149270122132059 / 1000000000000000000000000000000000000000000000000000000000 : ℝ)) * t = ((1071693 / 10000000 : ℝ) - 0.1065) * ((1456234700174546489490894507066893331800594149270122132059 / 1000000000000000000000000000000000000000000000000000000000 : ℝ) * t) := by ring
      _ ≤ ((1071693 / 10000000 : ℝ) - 0.1065) * (r * t) := mul_le_mul_of_nonneg_left h3 h4
      _ ≤ (BookE.E r / r - 0.1065) * (r * t) := mul_le_mul_of_nonneg_right h2 h5
  have ht0 : (107943377 / 1000000 : ℝ) ≤ t := by
    have h1 : (157.9 : ℝ) / (29256079121934345454264749958387510409355394668879394234379 / 20000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ t := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (29256079121934345454264749958387510409355394668879394234379 / 20000000000000000000000000000000000000000000000000000000000 : ℝ))]
      nlinarith [hz157, hhi, hr, ht100]
    have h2 : (107943377 / 1000000 : ℝ) ≤ max 100 ((157.9 : ℝ) / (29256079121934345454264749958387510409355394668879394234379 / 20000000000000000000000000000000000000000000000000000000000 : ℝ)) := by norm_num
    exact le_trans h2 (max_le ht100 h1)
  have hsq : r ≤ (120946433 / 100000000 : ℝ) ^ 2 := by
    have h : (29256079121934345454264749958387510409355394668879394234379 / 20000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (120946433 / 100000000 : ℝ) ^ 2 := by norm_num
    linarith [hhi, h]
  have hs0 : (0:ℝ) ≤ (120946433 / 100000000 : ℝ) := by norm_num
  have ht2 : (107943377 / 1000000 : ℝ) ≤ (1042603639 / 8000000 : ℝ) := by norm_num
  have ht21 : (1042603639 / 8000000 : ℝ) ≤ (287 : ℝ) := by norm_num
  have hG0 : 1.3236 * (120946433 / 100000000 : ℝ) ≤ Real.exp ((-8943 / 2500000 : ℝ) * (107943377 / 1000000 : ℝ)) + Real.exp ((9746578848268239654162556935798717069741376641064927429870887 / 10000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (107943377 / 1000000 : ℝ)) := by
    refine le_trans ?_ (add_le_add (wtw_exp_ge_pow32 _ (by norm_num)) (wtw_exp_ge_pow32 _ (by norm_num)))
    norm_num
  have hyb : ((-8943 / 2500000 : ℝ)) * (((1 - ((-8943 / 2500000 : ℝ)) * ((287 : ℝ)) / 128) ^ 128)⁻¹) ≤ ((-8943 / 2500000 : ℝ)) * Real.exp (((-8943 / 2500000 : ℝ)) * ((287 : ℝ))) := by
    exact mul_le_mul_of_nonpos_left (wtw_exp_le_inv_pow32 _ (by norm_num)) (by norm_num)
  have hqb : ((9746578848268239654162556935798717069741376641064927429870887 / 10000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((9746578848268239654162556935798717069741376641064927429870887 / 10000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((287 : ℝ)) / 128) ^ 128) ≤ ((9746578848268239654162556935798717069741376641064927429870887 / 10000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * Real.exp (((9746578848268239654162556935798717069741376641064927429870887 / 10000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((287 : ℝ))) := by
    exact mul_le_mul_of_nonneg_left (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)
  have hGP1 : 0 ≤ (-8943 / 2500000 : ℝ) * Real.exp ((-8943 / 2500000 : ℝ) * (287 : ℝ)) + (9746578848268239654162556935798717069741376641064927429870887 / 10000000000000000000000000000000000000000000000000000000000000000 : ℝ) * Real.exp ((9746578848268239654162556935798717069741376641064927429870887 / 10000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (287 : ℝ)) := by
    have hnum : (0:ℝ) ≤ ((-8943 / 2500000 : ℝ)) * (((1 - ((-8943 / 2500000 : ℝ)) * ((287 : ℝ)) / 128) ^ 128)⁻¹) + ((9746578848268239654162556935798717069741376641064927429870887 / 10000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((9746578848268239654162556935798717069741376641064927429870887 / 10000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((287 : ℝ)) / 128) ^ 128) := by norm_num
    linarith [hyb, hqb, hnum]
  have htan0 : 1.3236 * (120946433 / 100000000 : ℝ) ≤ Real.exp ((-8943 / 2500000 : ℝ) * (107943377 / 1000000 : ℝ)) * (1 + (-8943 / 2500000 : ℝ) * ((1042603639 / 8000000 : ℝ) - (107943377 / 1000000 : ℝ))) + Real.exp ((9746578848268239654162556935798717069741376641064927429870887 / 10000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (107943377 / 1000000 : ℝ)) * (1 + (9746578848268239654162556935798717069741376641064927429870887 / 10000000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((1042603639 / 8000000 : ℝ) - (107943377 / 1000000 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  have htan1 : 1.3236 * (120946433 / 100000000 : ℝ) ≤ Real.exp ((-8943 / 2500000 : ℝ) * (287 : ℝ)) * (1 + (-8943 / 2500000 : ℝ) * ((1042603639 / 8000000 : ℝ) - (287 : ℝ))) + Real.exp ((9746578848268239654162556935798717069741376641064927429870887 / 10000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (287 : ℝ)) * (1 + (9746578848268239654162556935798717069741376641064927429870887 / 10000000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((1042603639 / 8000000 : ℝ) - (287 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  exact wtw_pair_cell (by linarith [hr]) hY hX ht0 ht2 ht21 hs0 hsq hG0 hGP1 htan0 htan1

/-- Cell `[1.4628, 1.4688]` of the pointwise pair bound. -/
theorem wtw_cell_12 {r t : ℝ} (hr : 0 < r) (hlo : (29256079121934345454264749958387510409355394668879394234379 / 20000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ r) (hhi : r ≤ (73438558359377547377489460945518160782295780157693994636493 / 50000000000000000000000000000000000000000000000000000000000 : ℝ))
    (ht100 : 100 ≤ t) (hz157 : (157.9 : ℝ) ≤ r * t) :
    1.3236 * √r ≤ Real.exp ((BookE.E r - 0.1598) * t) + Real.exp ((BookE.E r - 0.1065 * r) * t) := by
  have hb : (1567677 / 10000000 : ℝ) ≤ BookE.E (29256079121934345454264749958387510409355394668879394234379 / 20000000000000000000000000000000000000000000000000000000000 : ℝ) :=
    wtw_E_ge_cert (r0 := (29256079121934345454264749958387510409355394668879394234379 / 20000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (885973393 / 500000000 : ℝ)) (sU := (1771946787 / 1000000000 : ℝ)) (x := (15531689 / 25000000 : ℝ)) (uU := (1177273713 / 1000000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (15531689 / 25000000 : ℝ)) / (1 + (15531689 / 25000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (15531689 / 25000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hc : (1070701 / 10000000 : ℝ) ≤ BookE.E (73438558359377547377489460945518160782295780157693994636493 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) / (73438558359377547377489460945518160782295780157693994636493 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < (73438558359377547377489460945518160782295780157693994636493 / 50000000000000000000000000000000000000000000000000000000000 : ℝ))]
    exact wtw_E_ge_cert (r0 := (73438558359377547377489460945518160782295780157693994636493 / 50000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (888438059 / 500000000 : ℝ)) (sU := (1776876119 / 1000000000 : ℝ)) (x := (62324799 / 100000000 : ℝ)) (uU := (73645001 / 62500000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (62324799 / 100000000 : ℝ)) / (1 + (62324799 / 100000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (62324799 / 100000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hEb : (1567677 / 10000000 : ℝ) ≤ BookE.E r :=
    le_trans hb (wtw_E_mono (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (29256079121934345454264749958387510409355394668879394234379 / 20000000000000000000000000000000000000000000000000000000000 : ℝ))) (Set.mem_Ioi.mpr hr) hlo)
  have hEc : (1070701 / 10000000 : ℝ) ≤ BookE.E r / r :=
    le_trans hc (BookL1523.lemma_15_23 (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (73438558359377547377489460945518160782295780157693994636493 / 50000000000000000000000000000000000000000000000000000000000 : ℝ))) hhi)
  have hy : (-30323 / 10000000 : ℝ) = (1567677 / 10000000 : ℝ) - 0.1598 := by norm_num
  have hY : (-30323 / 10000000 : ℝ) * t ≤ (BookE.E r - 0.1598) * t := by
    rw [hy]
    exact mul_le_mul_of_nonneg_right (by linarith [hEb]) (by linarith [ht100])
  have hq : (166788907074147703434763339512767196843735105007281426530194679 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ) = ((1070701 / 10000000 : ℝ) - 0.1065) * (29256079121934345454264749958387510409355394668879394234379 / 20000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hX : (166788907074147703434763339512767196843735105007281426530194679 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ) * t ≤ (BookE.E r - 0.1065 * r) * t := by
    rw [hq]
    have hr0 := hr.ne'
    have hrt : (BookE.E r - 0.1065 * r) * t = (BookE.E r / r - 0.1065) * (r * t) := by field_simp
    rw [hrt]
    have h2 : ((1070701 / 10000000 : ℝ) - 0.1065) ≤ BookE.E r / r - 0.1065 := by linarith [hEc]
    have h3 : ((29256079121934345454264749958387510409355394668879394234379 / 20000000000000000000000000000000000000000000000000000000000 : ℝ) : ℝ) * t ≤ r * t := by nlinarith [hr, ht100, hlo]
    have h4 : (0:ℝ) ≤ ((1070701 / 10000000 : ℝ) - 0.1065) := by norm_num
    have h5 : (0:ℝ) ≤ r * t := by nlinarith [hr, ht100]
    calc (((1070701 / 10000000 : ℝ) - 0.1065) * (29256079121934345454264749958387510409355394668879394234379 / 20000000000000000000000000000000000000000000000000000000000 : ℝ)) * t = ((1070701 / 10000000 : ℝ) - 0.1065) * ((29256079121934345454264749958387510409355394668879394234379 / 20000000000000000000000000000000000000000000000000000000000 : ℝ) * t) := by ring
      _ ≤ ((1070701 / 10000000 : ℝ) - 0.1065) * (r * t) := mul_le_mul_of_nonneg_left h3 h4
      _ ≤ (BookE.E r / r - 0.1065) * (r * t) := mul_le_mul_of_nonneg_right h2 h5
  have ht0 : (107504833 / 1000000 : ℝ) ≤ t := by
    have h1 : (157.9 : ℝ) / (73438558359377547377489460945518160782295780157693994636493 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ t := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (73438558359377547377489460945518160782295780157693994636493 / 50000000000000000000000000000000000000000000000000000000000 : ℝ))]
      nlinarith [hz157, hhi, hr, ht100]
    have h2 : (107504833 / 1000000 : ℝ) ≤ max 100 ((157.9 : ℝ) / (73438558359377547377489460945518160782295780157693994636493 / 50000000000000000000000000000000000000000000000000000000000 : ℝ)) := by norm_num
    exact le_trans h2 (max_le ht100 h1)
  have hsq : r ≤ (12119287 / 10000000 : ℝ) ^ 2 := by
    have h : (73438558359377547377489460945518160782295780157693994636493 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (12119287 / 10000000 : ℝ) ^ 2 := by norm_num
    linarith [hhi, h]
  have hs0 : (0:ℝ) ≤ (12119287 / 10000000 : ℝ) := by norm_num
  have ht2 : (107504833 / 1000000 : ℝ) ≤ (1088533831 / 8000000 : ℝ) := by norm_num
  have ht21 : (1088533831 / 8000000 : ℝ) ≤ (336 : ℝ) := by norm_num
  have hG0 : 1.3236 * (12119287 / 10000000 : ℝ) ≤ Real.exp ((-30323 / 10000000 : ℝ) * (107504833 / 1000000 : ℝ)) + Real.exp ((166788907074147703434763339512767196843735105007281426530194679 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (107504833 / 1000000 : ℝ)) := by
    refine le_trans ?_ (add_le_add (wtw_exp_ge_pow32 _ (by norm_num)) (wtw_exp_ge_pow32 _ (by norm_num)))
    norm_num
  have hyb : ((-30323 / 10000000 : ℝ)) * (((1 - ((-30323 / 10000000 : ℝ)) * ((336 : ℝ)) / 128) ^ 128)⁻¹) ≤ ((-30323 / 10000000 : ℝ)) * Real.exp (((-30323 / 10000000 : ℝ)) * ((336 : ℝ))) := by
    exact mul_le_mul_of_nonpos_left (wtw_exp_le_inv_pow32 _ (by norm_num)) (by norm_num)
  have hqb : ((166788907074147703434763339512767196843735105007281426530194679 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((166788907074147703434763339512767196843735105007281426530194679 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((336 : ℝ)) / 128) ^ 128) ≤ ((166788907074147703434763339512767196843735105007281426530194679 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * Real.exp (((166788907074147703434763339512767196843735105007281426530194679 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((336 : ℝ))) := by
    exact mul_le_mul_of_nonneg_left (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)
  have hGP1 : 0 ≤ (-30323 / 10000000 : ℝ) * Real.exp ((-30323 / 10000000 : ℝ) * (336 : ℝ)) + (166788907074147703434763339512767196843735105007281426530194679 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ) * Real.exp ((166788907074147703434763339512767196843735105007281426530194679 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (336 : ℝ)) := by
    have hnum : (0:ℝ) ≤ ((-30323 / 10000000 : ℝ)) * (((1 - ((-30323 / 10000000 : ℝ)) * ((336 : ℝ)) / 128) ^ 128)⁻¹) + ((166788907074147703434763339512767196843735105007281426530194679 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((166788907074147703434763339512767196843735105007281426530194679 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((336 : ℝ)) / 128) ^ 128) := by norm_num
    linarith [hyb, hqb, hnum]
  have htan0 : 1.3236 * (12119287 / 10000000 : ℝ) ≤ Real.exp ((-30323 / 10000000 : ℝ) * (107504833 / 1000000 : ℝ)) * (1 + (-30323 / 10000000 : ℝ) * ((1088533831 / 8000000 : ℝ) - (107504833 / 1000000 : ℝ))) + Real.exp ((166788907074147703434763339512767196843735105007281426530194679 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (107504833 / 1000000 : ℝ)) * (1 + (166788907074147703434763339512767196843735105007281426530194679 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((1088533831 / 8000000 : ℝ) - (107504833 / 1000000 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  have htan1 : 1.3236 * (12119287 / 10000000 : ℝ) ≤ Real.exp ((-30323 / 10000000 : ℝ) * (336 : ℝ)) * (1 + (-30323 / 10000000 : ℝ) * ((1088533831 / 8000000 : ℝ) - (336 : ℝ))) + Real.exp ((166788907074147703434763339512767196843735105007281426530194679 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (336 : ℝ)) * (1 + (166788907074147703434763339512767196843735105007281426530194679 / 200000000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((1088533831 / 8000000 : ℝ) - (336 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  exact wtw_pair_cell (by linarith [hr]) hY hX ht0 ht2 ht21 hs0 hsq hG0 hGP1 htan0 htan1

/-- Cell `[1.4688, 1.4742]` of the pointwise pair bound. -/
theorem wtw_cell_13 {r t : ℝ} (hr : 0 < r) (hlo : (73438558359377547377489460945518160782295780157693994636493 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ r) (hhi : r ≤ (14742296808982159680257284423660240998910102036701616136479 / 10000000000000000000000000000000000000000000000000000000000 : ℝ))
    (ht100 : 100 ≤ t) (hz157 : (157.9 : ℝ) ≤ r * t) :
    1.3236 * √r ≤ Real.exp ((BookE.E r - 0.1598) * t) + Real.exp ((BookE.E r - 0.1065 * r) * t) := by
  have hb : (196577 / 1250000 : ℝ) ≤ BookE.E (73438558359377547377489460945518160782295780157693994636493 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) :=
    wtw_E_ge_cert (r0 := (73438558359377547377489460945518160782295780157693994636493 / 50000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (888438059 / 500000000 : ℝ)) (sU := (1776876119 / 1000000000 : ℝ)) (x := (62324799 / 100000000 : ℝ)) (uU := (73645001 / 62500000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (62324799 / 100000000 : ℝ)) / (1 + (62324799 / 100000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (62324799 / 100000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hc : (534897 / 5000000 : ℝ) ≤ BookE.E (14742296808982159680257284423660240998910102036701616136479 / 10000000000000000000000000000000000000000000000000000000000 : ℝ) / (14742296808982159680257284423660240998910102036701616136479 / 10000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < (14742296808982159680257284423660240998910102036701616136479 / 10000000000000000000000000000000000000000000000000000000000 : ℝ))]
    exact wtw_E_ge_cert (r0 := (14742296808982159680257284423660240998910102036701616136479 / 10000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (1781390791 / 1000000000 : ℝ)) (sU := (222673849 / 125000000 : ℝ)) (x := (62505631 / 100000000 : ℝ)) (uU := (1179277489 / 1000000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (62505631 / 100000000 : ℝ)) / (1 + (62505631 / 100000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (62505631 / 100000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hEb : (196577 / 1250000 : ℝ) ≤ BookE.E r :=
    le_trans hb (wtw_E_mono (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (73438558359377547377489460945518160782295780157693994636493 / 50000000000000000000000000000000000000000000000000000000000 : ℝ))) (Set.mem_Ioi.mpr hr) hlo)
  have hEc : (534897 / 5000000 : ℝ) ≤ BookE.E r / r :=
    le_trans hc (BookL1523.lemma_15_23 (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (14742296808982159680257284423660240998910102036701616136479 / 10000000000000000000000000000000000000000000000000000000000 : ℝ))) hhi)
  have hy : (-3173 / 1250000 : ℝ) = (196577 / 1250000 : ℝ) - 0.1598 := by norm_num
  have hY : (-3173 / 1250000 : ℝ) * t ≤ (BookE.E r - 0.1598) * t := by
    rw [hy]
    exact mul_le_mul_of_nonneg_right (by linarith [hEb]) (by linarith [ht100])
  have hq : (176032224387427981063842237886407031395162985037992505143673721 / 250000000000000000000000000000000000000000000000000000000000000000 : ℝ) = ((534897 / 5000000 : ℝ) - 0.1065) * (73438558359377547377489460945518160782295780157693994636493 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hX : (176032224387427981063842237886407031395162985037992505143673721 / 250000000000000000000000000000000000000000000000000000000000000000 : ℝ) * t ≤ (BookE.E r - 0.1065 * r) * t := by
    rw [hq]
    have hr0 := hr.ne'
    have hrt : (BookE.E r - 0.1065 * r) * t = (BookE.E r / r - 0.1065) * (r * t) := by field_simp
    rw [hrt]
    have h2 : ((534897 / 5000000 : ℝ) - 0.1065) ≤ BookE.E r / r - 0.1065 := by linarith [hEc]
    have h3 : ((73438558359377547377489460945518160782295780157693994636493 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) : ℝ) * t ≤ r * t := by nlinarith [hr, ht100, hlo]
    have h4 : (0:ℝ) ≤ ((534897 / 5000000 : ℝ) - 0.1065) := by norm_num
    have h5 : (0:ℝ) ≤ r * t := by nlinarith [hr, ht100]
    calc (((534897 / 5000000 : ℝ) - 0.1065) * (73438558359377547377489460945518160782295780157693994636493 / 50000000000000000000000000000000000000000000000000000000000 : ℝ)) * t = ((534897 / 5000000 : ℝ) - 0.1065) * ((73438558359377547377489460945518160782295780157693994636493 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) * t) := by ring
      _ ≤ ((534897 / 5000000 : ℝ) - 0.1065) * (r * t) := mul_le_mul_of_nonneg_left h3 h4
      _ ≤ (BookE.E r / r - 0.1065) * (r * t) := mul_le_mul_of_nonneg_right h2 h5
  have ht0 : (3347087 / 31250 : ℝ) ≤ t := by
    have h1 : (157.9 : ℝ) / (14742296808982159680257284423660240998910102036701616136479 / 10000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ t := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (14742296808982159680257284423660240998910102036701616136479 / 10000000000000000000000000000000000000000000000000000000000 : ℝ))]
      nlinarith [hz157, hhi, hr, ht100]
    have h2 : (3347087 / 31250 : ℝ) ≤ max 100 ((157.9 : ℝ) / (14742296808982159680257284423660240998910102036701616136479 / 10000000000000000000000000000000000000000000000000000000000 : ℝ)) := by norm_num
    exact le_trans h2 (max_le ht100 h1)
  have hsq : r ≤ (121417861 / 100000000 : ℝ) ^ 2 := by
    have h : (14742296808982159680257284423660240998910102036701616136479 / 10000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (121417861 / 100000000 : ℝ) ^ 2 := by norm_num
    linarith [hhi, h]
  have hs0 : (0:ℝ) ≤ (121417861 / 100000000 : ℝ) := by norm_num
  have ht2 : (3347087 / 31250 : ℝ) ≤ (35835859 / 250000 : ℝ) := by norm_num
  have ht21 : (35835859 / 250000 : ℝ) ≤ (397 : ℝ) := by norm_num
  have hG0 : 1.3236 * (121417861 / 100000000 : ℝ) ≤ Real.exp ((-3173 / 1250000 : ℝ) * (3347087 / 31250 : ℝ)) + Real.exp ((176032224387427981063842237886407031395162985037992505143673721 / 250000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (3347087 / 31250 : ℝ)) := by
    refine le_trans ?_ (add_le_add (wtw_exp_ge_pow32 _ (by norm_num)) (wtw_exp_ge_pow32 _ (by norm_num)))
    norm_num
  have hyb : ((-3173 / 1250000 : ℝ)) * (((1 - ((-3173 / 1250000 : ℝ)) * ((397 : ℝ)) / 128) ^ 128)⁻¹) ≤ ((-3173 / 1250000 : ℝ)) * Real.exp (((-3173 / 1250000 : ℝ)) * ((397 : ℝ))) := by
    exact mul_le_mul_of_nonpos_left (wtw_exp_le_inv_pow32 _ (by norm_num)) (by norm_num)
  have hqb : ((176032224387427981063842237886407031395162985037992505143673721 / 250000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((176032224387427981063842237886407031395162985037992505143673721 / 250000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((397 : ℝ)) / 128) ^ 128) ≤ ((176032224387427981063842237886407031395162985037992505143673721 / 250000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * Real.exp (((176032224387427981063842237886407031395162985037992505143673721 / 250000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((397 : ℝ))) := by
    exact mul_le_mul_of_nonneg_left (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)
  have hGP1 : 0 ≤ (-3173 / 1250000 : ℝ) * Real.exp ((-3173 / 1250000 : ℝ) * (397 : ℝ)) + (176032224387427981063842237886407031395162985037992505143673721 / 250000000000000000000000000000000000000000000000000000000000000000 : ℝ) * Real.exp ((176032224387427981063842237886407031395162985037992505143673721 / 250000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (397 : ℝ)) := by
    have hnum : (0:ℝ) ≤ ((-3173 / 1250000 : ℝ)) * (((1 - ((-3173 / 1250000 : ℝ)) * ((397 : ℝ)) / 128) ^ 128)⁻¹) + ((176032224387427981063842237886407031395162985037992505143673721 / 250000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((176032224387427981063842237886407031395162985037992505143673721 / 250000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((397 : ℝ)) / 128) ^ 128) := by norm_num
    linarith [hyb, hqb, hnum]
  have htan0 : 1.3236 * (121417861 / 100000000 : ℝ) ≤ Real.exp ((-3173 / 1250000 : ℝ) * (3347087 / 31250 : ℝ)) * (1 + (-3173 / 1250000 : ℝ) * ((35835859 / 250000 : ℝ) - (3347087 / 31250 : ℝ))) + Real.exp ((176032224387427981063842237886407031395162985037992505143673721 / 250000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (3347087 / 31250 : ℝ)) * (1 + (176032224387427981063842237886407031395162985037992505143673721 / 250000000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((35835859 / 250000 : ℝ) - (3347087 / 31250 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  have htan1 : 1.3236 * (121417861 / 100000000 : ℝ) ≤ Real.exp ((-3173 / 1250000 : ℝ) * (397 : ℝ)) * (1 + (-3173 / 1250000 : ℝ) * ((35835859 / 250000 : ℝ) - (397 : ℝ))) + Real.exp ((176032224387427981063842237886407031395162985037992505143673721 / 250000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (397 : ℝ)) * (1 + (176032224387427981063842237886407031395162985037992505143673721 / 250000000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((35835859 / 250000 : ℝ) - (397 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  exact wtw_pair_cell (by linarith [hr]) hY hX ht0 ht2 ht21 hs0 hsq hG0 hGP1 htan0 htan1

/-- Cell `[1.4742, 1.4793]` of the pointwise pair bound. -/
theorem wtw_cell_14 {r t : ℝ} (hr : 0 < r) (hlo : (14742296808982159680257284423660240998910102036701616136479 / 10000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ r) (hhi : r ≤ (147925573116939896038978415797320180900918459587582250310583 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))
    (ht100 : 100 ≤ t) (hz157 : (157.9 : ℝ) ≤ r * t) :
    1.3236 * √r ≤ Real.exp ((BookE.E r - 0.1598) * t) + Real.exp ((BookE.E r - 0.1065 * r) * t) := by
  have hb : (1577123 / 10000000 : ℝ) ≤ BookE.E (14742296808982159680257284423660240998910102036701616136479 / 10000000000000000000000000000000000000000000000000000000000 : ℝ) :=
    wtw_E_ge_cert (r0 := (14742296808982159680257284423660240998910102036701616136479 / 10000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (1781390791 / 1000000000 : ℝ)) (sU := (222673849 / 125000000 : ℝ)) (x := (62505631 / 100000000 : ℝ)) (uU := (1179277489 / 1000000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (62505631 / 100000000 : ℝ)) / (1 + (62505631 / 100000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (62505631 / 100000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hc : (6681 / 62500 : ℝ) ≤ BookE.E (147925573116939896038978415797320180900918459587582250310583 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) / (147925573116939896038978415797320180900918459587582250310583 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < (147925573116939896038978415797320180900918459587582250310583 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))]
    exact wtw_E_ge_cert (r0 := (147925573116939896038978415797320180900918459587582250310583 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (44638811 / 25000000 : ℝ)) (sU := (1785552441 / 1000000000 : ℝ)) (x := (62671861 / 100000000 : ℝ)) (uU := (236031881 / 200000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (62671861 / 100000000 : ℝ)) / (1 + (62671861 / 100000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (62671861 / 100000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hEb : (1577123 / 10000000 : ℝ) ≤ BookE.E r :=
    le_trans hb (wtw_E_mono (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (14742296808982159680257284423660240998910102036701616136479 / 10000000000000000000000000000000000000000000000000000000000 : ℝ))) (Set.mem_Ioi.mpr hr) hlo)
  have hEc : (6681 / 62500 : ℝ) ≤ BookE.E r / r :=
    le_trans hc (BookL1523.lemma_15_23 (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (147925573116939896038978415797320180900918459587582250310583 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))) hhi)
  have hy : (-20877 / 10000000 : ℝ) = (1577123 / 10000000 : ℝ) - 0.1598 := by norm_num
  have hY : (-20877 / 10000000 : ℝ) * t ≤ (BookE.E r - 0.1598) * t := by
    rw [hy]
    exact mul_le_mul_of_nonneg_right (by linarith [hEb]) (by linarith [ht100])
  have hq : (1459487384089233808345471157942363858892100101633459997511421 / 2500000000000000000000000000000000000000000000000000000000000000 : ℝ) = ((6681 / 62500 : ℝ) - 0.1065) * (14742296808982159680257284423660240998910102036701616136479 / 10000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hX : (1459487384089233808345471157942363858892100101633459997511421 / 2500000000000000000000000000000000000000000000000000000000000000 : ℝ) * t ≤ (BookE.E r - 0.1065 * r) * t := by
    rw [hq]
    have hr0 := hr.ne'
    have hrt : (BookE.E r - 0.1065 * r) * t = (BookE.E r / r - 0.1065) * (r * t) := by field_simp
    rw [hrt]
    have h2 : ((6681 / 62500 : ℝ) - 0.1065) ≤ BookE.E r / r - 0.1065 := by linarith [hEc]
    have h3 : ((14742296808982159680257284423660240998910102036701616136479 / 10000000000000000000000000000000000000000000000000000000000 : ℝ) : ℝ) * t ≤ r * t := by nlinarith [hr, ht100, hlo]
    have h4 : (0:ℝ) ≤ ((6681 / 62500 : ℝ) - 0.1065) := by norm_num
    have h5 : (0:ℝ) ≤ r * t := by nlinarith [hr, ht100]
    calc (((6681 / 62500 : ℝ) - 0.1065) * (14742296808982159680257284423660240998910102036701616136479 / 10000000000000000000000000000000000000000000000000000000000 : ℝ)) * t = ((6681 / 62500 : ℝ) - 0.1065) * ((14742296808982159680257284423660240998910102036701616136479 / 10000000000000000000000000000000000000000000000000000000000 : ℝ) * t) := by ring
      _ ≤ ((6681 / 62500 : ℝ) - 0.1065) * (r * t) := mul_le_mul_of_nonneg_left h3 h4
      _ ≤ (BookE.E r / r - 0.1065) * (r * t) := mul_le_mul_of_nonneg_right h2 h5
  have ht0 : (26685717 / 250000 : ℝ) ≤ t := by
    have h1 : (157.9 : ℝ) / (147925573116939896038978415797320180900918459587582250310583 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ t := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (147925573116939896038978415797320180900918459587582250310583 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))]
      nlinarith [hz157, hhi, hr, ht100]
    have h2 : (26685717 / 250000 : ℝ) ≤ max 100 ((157.9 : ℝ) / (147925573116939896038978415797320180900918459587582250310583 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) := by norm_num
    exact le_trans h2 (max_le ht100 h1)
  have hsq : r ≤ (60812329 / 50000000 : ℝ) ^ 2 := by
    have h : (147925573116939896038978415797320180900918459587582250310583 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (60812329 / 50000000 : ℝ) ^ 2 := by norm_num
    linarith [hhi, h]
  have hs0 : (0:ℝ) ≤ (60812329 / 50000000 : ℝ) := by norm_num
  have ht2 : (26685717 / 250000 : ℝ) ≤ (306550019 / 2000000 : ℝ) := by norm_num
  have ht21 : (306550019 / 2000000 : ℝ) ≤ (479 : ℝ) := by norm_num
  have hG0 : 1.3236 * (60812329 / 50000000 : ℝ) ≤ Real.exp ((-20877 / 10000000 : ℝ) * (26685717 / 250000 : ℝ)) + Real.exp ((1459487384089233808345471157942363858892100101633459997511421 / 2500000000000000000000000000000000000000000000000000000000000000 : ℝ) * (26685717 / 250000 : ℝ)) := by
    refine le_trans ?_ (add_le_add (wtw_exp_ge_pow32 _ (by norm_num)) (wtw_exp_ge_pow32 _ (by norm_num)))
    norm_num
  have hyb : ((-20877 / 10000000 : ℝ)) * (((1 - ((-20877 / 10000000 : ℝ)) * ((479 : ℝ)) / 128) ^ 128)⁻¹) ≤ ((-20877 / 10000000 : ℝ)) * Real.exp (((-20877 / 10000000 : ℝ)) * ((479 : ℝ))) := by
    exact mul_le_mul_of_nonpos_left (wtw_exp_le_inv_pow32 _ (by norm_num)) (by norm_num)
  have hqb : ((1459487384089233808345471157942363858892100101633459997511421 / 2500000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((1459487384089233808345471157942363858892100101633459997511421 / 2500000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((479 : ℝ)) / 128) ^ 128) ≤ ((1459487384089233808345471157942363858892100101633459997511421 / 2500000000000000000000000000000000000000000000000000000000000000 : ℝ)) * Real.exp (((1459487384089233808345471157942363858892100101633459997511421 / 2500000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((479 : ℝ))) := by
    exact mul_le_mul_of_nonneg_left (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)
  have hGP1 : 0 ≤ (-20877 / 10000000 : ℝ) * Real.exp ((-20877 / 10000000 : ℝ) * (479 : ℝ)) + (1459487384089233808345471157942363858892100101633459997511421 / 2500000000000000000000000000000000000000000000000000000000000000 : ℝ) * Real.exp ((1459487384089233808345471157942363858892100101633459997511421 / 2500000000000000000000000000000000000000000000000000000000000000 : ℝ) * (479 : ℝ)) := by
    have hnum : (0:ℝ) ≤ ((-20877 / 10000000 : ℝ)) * (((1 - ((-20877 / 10000000 : ℝ)) * ((479 : ℝ)) / 128) ^ 128)⁻¹) + ((1459487384089233808345471157942363858892100101633459997511421 / 2500000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((1459487384089233808345471157942363858892100101633459997511421 / 2500000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((479 : ℝ)) / 128) ^ 128) := by norm_num
    linarith [hyb, hqb, hnum]
  have htan0 : 1.3236 * (60812329 / 50000000 : ℝ) ≤ Real.exp ((-20877 / 10000000 : ℝ) * (26685717 / 250000 : ℝ)) * (1 + (-20877 / 10000000 : ℝ) * ((306550019 / 2000000 : ℝ) - (26685717 / 250000 : ℝ))) + Real.exp ((1459487384089233808345471157942363858892100101633459997511421 / 2500000000000000000000000000000000000000000000000000000000000000 : ℝ) * (26685717 / 250000 : ℝ)) * (1 + (1459487384089233808345471157942363858892100101633459997511421 / 2500000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((306550019 / 2000000 : ℝ) - (26685717 / 250000 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  have htan1 : 1.3236 * (60812329 / 50000000 : ℝ) ≤ Real.exp ((-20877 / 10000000 : ℝ) * (479 : ℝ)) * (1 + (-20877 / 10000000 : ℝ) * ((306550019 / 2000000 : ℝ) - (479 : ℝ))) + Real.exp ((1459487384089233808345471157942363858892100101633459997511421 / 2500000000000000000000000000000000000000000000000000000000000000 : ℝ) * (479 : ℝ)) * (1 + (1459487384089233808345471157942363858892100101633459997511421 / 2500000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((306550019 / 2000000 : ℝ) - (479 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  exact wtw_pair_cell (by linarith [hr]) hY hX ht0 ht2 ht21 hs0 hsq hG0 hGP1 htan0 htan1

/-- Cell `[1.4793, 1.4839]` of the pointwise pair bound. -/
theorem wtw_cell_15 {r t : ℝ} (hr : 0 < r) (hlo : (147925573116939896038978415797320180900918459587582250310583 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ r) (hhi : r ≤ (148391219848681701385895272381237502333771174940314941137241 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))
    (ht100 : 100 ≤ t) (hz157 : (157.9 : ℝ) ≤ r * t) :
    1.3236 * √r ≤ Real.exp ((BookE.E r - 0.1598) * t) + Real.exp ((BookE.E r - 0.1065 * r) * t) := by
  have hb : (316253 / 2000000 : ℝ) ≤ BookE.E (147925573116939896038978415797320180900918459587582250310583 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) :=
    wtw_E_ge_cert (r0 := (147925573116939896038978415797320180900918459587582250310583 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (44638811 / 25000000 : ℝ)) (sU := (1785552441 / 1000000000 : ℝ)) (x := (62671861 / 100000000 : ℝ)) (uU := (236031881 / 200000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (62671861 / 100000000 : ℝ)) / (1 + (62671861 / 100000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (62671861 / 100000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hc : (1068187 / 10000000 : ℝ) ≤ BookE.E (148391219848681701385895272381237502333771174940314941137241 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) / (148391219848681701385895272381237502333771174940314941137241 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < (148391219848681701385895272381237502333771174940314941137241 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))]
    exact wtw_E_ge_cert (r0 := (148391219848681701385895272381237502333771174940314941137241 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (1789412029 / 1000000000 : ℝ)) (sU := (178941203 / 100000000 : ℝ)) (x := (1963301 / 3125000 : ℝ)) (uU := (1180976721 / 1000000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (1963301 / 3125000 : ℝ)) / (1 + (1963301 / 3125000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (1963301 / 3125000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hEb : (316253 / 2000000 : ℝ) ≤ BookE.E r :=
    le_trans hb (wtw_E_mono (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (147925573116939896038978415797320180900918459587582250310583 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))) (Set.mem_Ioi.mpr hr) hlo)
  have hEc : (1068187 / 10000000 : ℝ) ≤ BookE.E r / r :=
    le_trans hc (BookL1523.lemma_15_23 (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (148391219848681701385895272381237502333771174940314941137241 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))) hhi)
  have hy : (-3347 / 2000000 : ℝ) = (316253 / 2000000 : ℝ) - 0.1598 := by norm_num
  have hY : (-3347 / 2000000 : ℝ) * t ≤ (BookE.E r - 0.1598) * t := by
    rw [hy]
    exact mul_le_mul_of_nonneg_right (by linarith [hEb]) (by linarith [ht100])
  have hq : (471438801523687448676224211146059416531227130705624631739828021 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ) = ((1068187 / 10000000 : ℝ) - 0.1065) * (147925573116939896038978415797320180900918459587582250310583 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hX : (471438801523687448676224211146059416531227130705624631739828021 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * t ≤ (BookE.E r - 0.1065 * r) * t := by
    rw [hq]
    have hr0 := hr.ne'
    have hrt : (BookE.E r - 0.1065 * r) * t = (BookE.E r / r - 0.1065) * (r * t) := by field_simp
    rw [hrt]
    have h2 : ((1068187 / 10000000 : ℝ) - 0.1065) ≤ BookE.E r / r - 0.1065 := by linarith [hEc]
    have h3 : ((147925573116939896038978415797320180900918459587582250310583 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) : ℝ) * t ≤ r * t := by nlinarith [hr, ht100, hlo]
    have h4 : (0:ℝ) ≤ ((1068187 / 10000000 : ℝ) - 0.1065) := by norm_num
    have h5 : (0:ℝ) ≤ r * t := by nlinarith [hr, ht100]
    calc (((1068187 / 10000000 : ℝ) - 0.1065) * (147925573116939896038978415797320180900918459587582250310583 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) * t = ((1068187 / 10000000 : ℝ) - 0.1065) * ((147925573116939896038978415797320180900918459587582250310583 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) * t) := by ring
      _ ≤ ((1068187 / 10000000 : ℝ) - 0.1065) * (r * t) := mul_le_mul_of_nonneg_left h3 h4
      _ ≤ (BookE.E r / r - 0.1065) * (r * t) := mul_le_mul_of_nonneg_right h2 h5
  have ht0 : (13300989 / 125000 : ℝ) ≤ t := by
    have h1 : (157.9 : ℝ) / (148391219848681701385895272381237502333771174940314941137241 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ t := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (148391219848681701385895272381237502333771174940314941137241 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))]
      nlinarith [hz157, hhi, hr, ht100]
    have h2 : (13300989 / 125000 : ℝ) ≤ max 100 ((157.9 : ℝ) / (148391219848681701385895272381237502333771174940314941137241 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) := by norm_num
    exact le_trans h2 (max_le ht100 h1)
  have hsq : r ≤ (24363187 / 20000000 : ℝ) ^ 2 := by
    have h : (148391219848681701385895272381237502333771174940314941137241 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (24363187 / 20000000 : ℝ) ^ 2 := by norm_num
    linarith [hhi, h]
  have hs0 : (0:ℝ) ≤ (24363187 / 20000000 : ℝ) := by norm_num
  have ht2 : (13300989 / 125000 : ℝ) ≤ (167231923 / 1000000 : ℝ) := by norm_num
  have ht21 : (167231923 / 1000000 : ℝ) ≤ (593 : ℝ) := by norm_num
  have hG0 : 1.3236 * (24363187 / 20000000 : ℝ) ≤ Real.exp ((-3347 / 2000000 : ℝ) * (13300989 / 125000 : ℝ)) + Real.exp ((471438801523687448676224211146059416531227130705624631739828021 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (13300989 / 125000 : ℝ)) := by
    refine le_trans ?_ (add_le_add (wtw_exp_ge_pow32 _ (by norm_num)) (wtw_exp_ge_pow32 _ (by norm_num)))
    norm_num
  have hyb : ((-3347 / 2000000 : ℝ)) * (((1 - ((-3347 / 2000000 : ℝ)) * ((593 : ℝ)) / 128) ^ 128)⁻¹) ≤ ((-3347 / 2000000 : ℝ)) * Real.exp (((-3347 / 2000000 : ℝ)) * ((593 : ℝ))) := by
    exact mul_le_mul_of_nonpos_left (wtw_exp_le_inv_pow32 _ (by norm_num)) (by norm_num)
  have hqb : ((471438801523687448676224211146059416531227130705624631739828021 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((471438801523687448676224211146059416531227130705624631739828021 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((593 : ℝ)) / 128) ^ 128) ≤ ((471438801523687448676224211146059416531227130705624631739828021 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * Real.exp (((471438801523687448676224211146059416531227130705624631739828021 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((593 : ℝ))) := by
    exact mul_le_mul_of_nonneg_left (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)
  have hGP1 : 0 ≤ (-3347 / 2000000 : ℝ) * Real.exp ((-3347 / 2000000 : ℝ) * (593 : ℝ)) + (471438801523687448676224211146059416531227130705624631739828021 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * Real.exp ((471438801523687448676224211146059416531227130705624631739828021 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (593 : ℝ)) := by
    have hnum : (0:ℝ) ≤ ((-3347 / 2000000 : ℝ)) * (((1 - ((-3347 / 2000000 : ℝ)) * ((593 : ℝ)) / 128) ^ 128)⁻¹) + ((471438801523687448676224211146059416531227130705624631739828021 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((471438801523687448676224211146059416531227130705624631739828021 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((593 : ℝ)) / 128) ^ 128) := by norm_num
    linarith [hyb, hqb, hnum]
  have htan0 : 1.3236 * (24363187 / 20000000 : ℝ) ≤ Real.exp ((-3347 / 2000000 : ℝ) * (13300989 / 125000 : ℝ)) * (1 + (-3347 / 2000000 : ℝ) * ((167231923 / 1000000 : ℝ) - (13300989 / 125000 : ℝ))) + Real.exp ((471438801523687448676224211146059416531227130705624631739828021 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (13300989 / 125000 : ℝ)) * (1 + (471438801523687448676224211146059416531227130705624631739828021 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((167231923 / 1000000 : ℝ) - (13300989 / 125000 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  have htan1 : 1.3236 * (24363187 / 20000000 : ℝ) ≤ Real.exp ((-3347 / 2000000 : ℝ) * (593 : ℝ)) * (1 + (-3347 / 2000000 : ℝ) * ((167231923 / 1000000 : ℝ) - (593 : ℝ))) + Real.exp ((471438801523687448676224211146059416531227130705624631739828021 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (593 : ℝ)) * (1 + (471438801523687448676224211146059416531227130705624631739828021 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((167231923 / 1000000 : ℝ) - (593 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  exact wtw_pair_cell (by linarith [hr]) hY hX ht0 ht2 ht21 hs0 hsq hG0 hGP1 htan0 htan1

/-- Cell `[1.4839, 1.4883]` of the pointwise pair bound. -/
theorem wtw_cell_16 {r t : ℝ} (hr : 0 < r) (hlo : (148391219848681701385895272381237502333771174940314941137241 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ r) (hhi : r ≤ (29765028842286818171716014711405064517620933703518637785441 / 20000000000000000000000000000000000000000000000000000000000 : ℝ))
    (ht100 : 100 ≤ t) (hz157 : (157.9 : ℝ) ≤ r * t) :
    1.3236 * √r ≤ Real.exp ((BookE.E r - 0.1598) * t) + Real.exp ((BookE.E r - 0.1065 * r) * t) := by
  have hb : (317019 / 2000000 : ℝ) ≤ BookE.E (148391219848681701385895272381237502333771174940314941137241 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) :=
    wtw_E_ge_cert (r0 := (148391219848681701385895272381237502333771174940314941137241 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (1789412029 / 1000000000 : ℝ)) (sU := (178941203 / 100000000 : ℝ)) (x := (1963301 / 3125000 : ℝ)) (uU := (1180976721 / 1000000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (1963301 / 3125000 : ℝ)) / (1 + (1963301 / 3125000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (1963301 / 3125000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hc : (533733 / 5000000 : ℝ) ≤ BookE.E (29765028842286818171716014711405064517620933703518637785441 / 20000000000000000000000000000000000000000000000000000000000 : ℝ) / (29765028842286818171716014711405064517620933703518637785441 / 20000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < (29765028842286818171716014711405064517620933703518637785441 / 20000000000000000000000000000000000000000000000000000000000 : ℝ))]
    exact wtw_E_ge_cert (r0 := (29765028842286818171716014711405064517620933703518637785441 / 20000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (179301209 / 100000000 : ℝ)) (sU := (1793012091 / 1000000000 : ℝ)) (x := (2518749 / 4000000 : ℝ)) (uU := (118173857 / 100000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (2518749 / 4000000 : ℝ)) / (1 + (2518749 / 4000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (2518749 / 4000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hEb : (317019 / 2000000 : ℝ) ≤ BookE.E r :=
    le_trans hb (wtw_E_mono (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (148391219848681701385895272381237502333771174940314941137241 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))) (Set.mem_Ioi.mpr hr) hlo)
  have hEc : (533733 / 5000000 : ℝ) ≤ BookE.E r / r :=
    le_trans hc (BookL1523.lemma_15_23 (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (29765028842286818171716014711405064517620933703518637785441 / 20000000000000000000000000000000000000000000000000000000000 : ℝ))) hhi)
  have hy : (-2581 / 2000000 : ℝ) = (317019 / 2000000 : ℝ) - 0.1598 := by norm_num
  have hY : (-2581 / 2000000 : ℝ) * t ≤ (BookE.E r - 0.1598) * t := by
    rw [hy]
    exact mul_le_mul_of_nonneg_right (by linarith [hEb]) (by linarith [ht100])
  have hq : (182966374073424537808808870846065840377539858701408322422218153 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) = ((533733 / 5000000 : ℝ) - 0.1065) * (148391219848681701385895272381237502333771174940314941137241 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hX : (182966374073424537808808870846065840377539858701408322422218153 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * t ≤ (BookE.E r - 0.1065 * r) * t := by
    rw [hq]
    have hr0 := hr.ne'
    have hrt : (BookE.E r - 0.1065 * r) * t = (BookE.E r / r - 0.1065) * (r * t) := by field_simp
    rw [hrt]
    have h2 : ((533733 / 5000000 : ℝ) - 0.1065) ≤ BookE.E r / r - 0.1065 := by linarith [hEc]
    have h3 : ((148391219848681701385895272381237502333771174940314941137241 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) : ℝ) * t ≤ r * t := by nlinarith [hr, ht100, hlo]
    have h4 : (0:ℝ) ≤ ((533733 / 5000000 : ℝ) - 0.1065) := by norm_num
    have h5 : (0:ℝ) ≤ r * t := by nlinarith [hr, ht100]
    calc (((533733 / 5000000 : ℝ) - 0.1065) * (148391219848681701385895272381237502333771174940314941137241 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) * t = ((533733 / 5000000 : ℝ) - 0.1065) * ((148391219848681701385895272381237502333771174940314941137241 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) * t) := by ring
      _ ≤ ((533733 / 5000000 : ℝ) - 0.1065) * (r * t) := mul_le_mul_of_nonneg_left h3 h4
      _ ≤ (BookE.E r / r - 0.1065) * (r * t) := mul_le_mul_of_nonneg_right h2 h5
  have ht0 : (106097663 / 1000000 : ℝ) ≤ t := by
    have h1 : (157.9 : ℝ) / (29765028842286818171716014711405064517620933703518637785441 / 20000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ t := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (29765028842286818171716014711405064517620933703518637785441 / 20000000000000000000000000000000000000000000000000000000000 : ℝ))]
      nlinarith [hz157, hhi, hr, ht100]
    have h2 : (106097663 / 1000000 : ℝ) ≤ max 100 ((157.9 : ℝ) / (29765028842286818171716014711405064517620933703518637785441 / 20000000000000000000000000000000000000000000000000000000000 : ℝ)) := by norm_num
    exact le_trans h2 (max_le ht100 h1)
  have hsq : r ≤ (15249239 / 12500000 : ℝ) ^ 2 := by
    have h : (29765028842286818171716014711405064517620933703518637785441 / 20000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (15249239 / 12500000 : ℝ) ^ 2 := by norm_num
    linarith [hhi, h]
  have hs0 : (0:ℝ) ≤ (15249239 / 12500000 : ℝ) := by norm_num
  have ht2 : (106097663 / 1000000 : ℝ) ≤ (1506683641 / 8000000 : ℝ) := by norm_num
  have ht21 : (1506683641 / 8000000 : ℝ) ≤ (764 : ℝ) := by norm_num
  have hG0 : 1.3236 * (15249239 / 12500000 : ℝ) ≤ Real.exp ((-2581 / 2000000 : ℝ) * (106097663 / 1000000 : ℝ)) + Real.exp ((182966374073424537808808870846065840377539858701408322422218153 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (106097663 / 1000000 : ℝ)) := by
    refine le_trans ?_ (add_le_add (wtw_exp_ge_pow32 _ (by norm_num)) (wtw_exp_ge_pow32 _ (by norm_num)))
    norm_num
  have hyb : ((-2581 / 2000000 : ℝ)) * (((1 - ((-2581 / 2000000 : ℝ)) * ((764 : ℝ)) / 128) ^ 128)⁻¹) ≤ ((-2581 / 2000000 : ℝ)) * Real.exp (((-2581 / 2000000 : ℝ)) * ((764 : ℝ))) := by
    exact mul_le_mul_of_nonpos_left (wtw_exp_le_inv_pow32 _ (by norm_num)) (by norm_num)
  have hqb : ((182966374073424537808808870846065840377539858701408322422218153 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((182966374073424537808808870846065840377539858701408322422218153 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((764 : ℝ)) / 128) ^ 128) ≤ ((182966374073424537808808870846065840377539858701408322422218153 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * Real.exp (((182966374073424537808808870846065840377539858701408322422218153 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((764 : ℝ))) := by
    exact mul_le_mul_of_nonneg_left (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)
  have hGP1 : 0 ≤ (-2581 / 2000000 : ℝ) * Real.exp ((-2581 / 2000000 : ℝ) * (764 : ℝ)) + (182966374073424537808808870846065840377539858701408322422218153 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * Real.exp ((182966374073424537808808870846065840377539858701408322422218153 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (764 : ℝ)) := by
    have hnum : (0:ℝ) ≤ ((-2581 / 2000000 : ℝ)) * (((1 - ((-2581 / 2000000 : ℝ)) * ((764 : ℝ)) / 128) ^ 128)⁻¹) + ((182966374073424537808808870846065840377539858701408322422218153 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((182966374073424537808808870846065840377539858701408322422218153 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((764 : ℝ)) / 128) ^ 128) := by norm_num
    linarith [hyb, hqb, hnum]
  have htan0 : 1.3236 * (15249239 / 12500000 : ℝ) ≤ Real.exp ((-2581 / 2000000 : ℝ) * (106097663 / 1000000 : ℝ)) * (1 + (-2581 / 2000000 : ℝ) * ((1506683641 / 8000000 : ℝ) - (106097663 / 1000000 : ℝ))) + Real.exp ((182966374073424537808808870846065840377539858701408322422218153 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (106097663 / 1000000 : ℝ)) * (1 + (182966374073424537808808870846065840377539858701408322422218153 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((1506683641 / 8000000 : ℝ) - (106097663 / 1000000 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  have htan1 : 1.3236 * (15249239 / 12500000 : ℝ) ≤ Real.exp ((-2581 / 2000000 : ℝ) * (764 : ℝ)) * (1 + (-2581 / 2000000 : ℝ) * ((1506683641 / 8000000 : ℝ) - (764 : ℝ))) + Real.exp ((182966374073424537808808870846065840377539858701408322422218153 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (764 : ℝ)) * (1 + (182966374073424537808808870846065840377539858701408322422218153 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((1506683641 / 8000000 : ℝ) - (764 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  exact wtw_pair_cell (by linarith [hr]) hY hX ht0 ht2 ht21 hs0 hsq hG0 hGP1 htan0 htan1

/-- Cell `[1.4883, 1.4923]` of the pointwise pair bound. -/
theorem wtw_cell_17 {r t : ℝ} (hr : 0 < r) (hlo : (29765028842286818171716014711405064517620933703518637785441 / 20000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ r) (hhi : r ≤ (5969269836374413087271556805903902067791873328916497285981 / 4000000000000000000000000000000000000000000000000000000000 : ℝ))
    (ht100 : 100 ≤ t) (hz157 : (157.9 : ℝ) ≤ r * t) :
    1.3236 * √r ≤ Real.exp ((BookE.E r - 0.1598) * t) + Real.exp ((BookE.E r - 0.1065 * r) * t) := by
  have hb : (1588659 / 10000000 : ℝ) ≤ BookE.E (29765028842286818171716014711405064517620933703518637785441 / 20000000000000000000000000000000000000000000000000000000000 : ℝ) :=
    wtw_E_ge_cert (r0 := (29765028842286818171716014711405064517620933703518637785441 / 20000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (179301209 / 100000000 : ℝ)) (sU := (1793012091 / 1000000000 : ℝ)) (x := (2518749 / 4000000 : ℝ)) (uU := (118173857 / 100000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (2518749 / 4000000 : ℝ)) / (1 + (2518749 / 4000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (2518749 / 4000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hc : (133349 / 1250000 : ℝ) ≤ BookE.E (5969269836374413087271556805903902067791873328916497285981 / 4000000000000000000000000000000000000000000000000000000000 : ℝ) / (5969269836374413087271556805903902067791873328916497285981 / 4000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < (5969269836374413087271556805903902067791873328916497285981 / 4000000000000000000000000000000000000000000000000000000000 : ℝ))]
    exact wtw_E_ge_cert (r0 := (5969269836374413087271556805903902067791873328916497285981 / 4000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (112274277 / 62500000 : ℝ)) (sU := (1796388433 / 1000000000 : ℝ)) (x := (63102631 / 100000000 : ℝ)) (uU := (295613157 / 250000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (63102631 / 100000000 : ℝ)) / (1 + (63102631 / 100000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (63102631 / 100000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hEb : (1588659 / 10000000 : ℝ) ≤ BookE.E r :=
    le_trans hb (wtw_E_mono (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (29765028842286818171716014711405064517620933703518637785441 / 20000000000000000000000000000000000000000000000000000000000 : ℝ))) (Set.mem_Ioi.mpr hr) hlo)
  have hEc : (133349 / 1250000 : ℝ) ≤ BookE.E r / r :=
    le_trans hc (BookL1523.lemma_15_23 (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (5969269836374413087271556805903902067791873328916497285981 / 4000000000000000000000000000000000000000000000000000000000 : ℝ))) hhi)
  have hy : (-9341 / 10000000 : ℝ) = (1588659 / 10000000 : ℝ) - 0.1598 := by norm_num
  have hY : (-9341 / 10000000 : ℝ) * t ≤ (BookE.E r - 0.1598) * t := by
    rw [hy]
    exact mul_le_mul_of_nonneg_right (by linarith [hEb]) (by linarith [ht100])
  have hq : (208355201896007727202012102979835451623346535924630464498087 / 781250000000000000000000000000000000000000000000000000000000000 : ℝ) = ((133349 / 1250000 : ℝ) - 0.1065) * (29765028842286818171716014711405064517620933703518637785441 / 20000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hX : (208355201896007727202012102979835451623346535924630464498087 / 781250000000000000000000000000000000000000000000000000000000000 : ℝ) * t ≤ (BookE.E r - 0.1065 * r) * t := by
    rw [hq]
    have hr0 := hr.ne'
    have hrt : (BookE.E r - 0.1065 * r) * t = (BookE.E r / r - 0.1065) * (r * t) := by field_simp
    rw [hrt]
    have h2 : ((133349 / 1250000 : ℝ) - 0.1065) ≤ BookE.E r / r - 0.1065 := by linarith [hEc]
    have h3 : ((29765028842286818171716014711405064517620933703518637785441 / 20000000000000000000000000000000000000000000000000000000000 : ℝ) : ℝ) * t ≤ r * t := by nlinarith [hr, ht100, hlo]
    have h4 : (0:ℝ) ≤ ((133349 / 1250000 : ℝ) - 0.1065) := by norm_num
    have h5 : (0:ℝ) ≤ r * t := by nlinarith [hr, ht100]
    calc (((133349 / 1250000 : ℝ) - 0.1065) * (29765028842286818171716014711405064517620933703518637785441 / 20000000000000000000000000000000000000000000000000000000000 : ℝ)) * t = ((133349 / 1250000 : ℝ) - 0.1065) * ((29765028842286818171716014711405064517620933703518637785441 / 20000000000000000000000000000000000000000000000000000000000 : ℝ) * t) := by ring
      _ ≤ ((133349 / 1250000 : ℝ) - 0.1065) * (r * t) := mul_le_mul_of_nonneg_left h3 h4
      _ ≤ (BookE.E r / r - 0.1065) * (r * t) := mul_le_mul_of_nonneg_right h2 h5
  have ht0 : (21161717 / 200000 : ℝ) ≤ t := by
    have h1 : (157.9 : ℝ) / (5969269836374413087271556805903902067791873328916497285981 / 4000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ t := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (5969269836374413087271556805903902067791873328916497285981 / 4000000000000000000000000000000000000000000000000000000000 : ℝ))]
      nlinarith [hz157, hhi, hr, ht100]
    have h2 : (21161717 / 200000 : ℝ) ≤ max 100 ((157.9 : ℝ) / (5969269836374413087271556805903902067791873328916497285981 / 4000000000000000000000000000000000000000000000000000000000 : ℝ)) := by norm_num
    exact le_trans h2 (max_le ht100 h1)
  have hsq : r ≤ (122160447 / 100000000 : ℝ) ^ 2 := by
    have h : (5969269836374413087271556805903902067791873328916497285981 / 4000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (122160447 / 100000000 : ℝ) ^ 2 := by norm_num
    linarith [hhi, h]
  have hs0 : (0:ℝ) ≤ (122160447 / 100000000 : ℝ) := by norm_num
  have ht2 : (21161717 / 200000 : ℝ) ≤ (357732019 / 1600000 : ℝ) := by norm_num
  have ht21 : (357732019 / 1600000 : ℝ) ≤ (1048 : ℝ) := by norm_num
  have hG0 : 1.3236 * (122160447 / 100000000 : ℝ) ≤ Real.exp ((-9341 / 10000000 : ℝ) * (21161717 / 200000 : ℝ)) + Real.exp ((208355201896007727202012102979835451623346535924630464498087 / 781250000000000000000000000000000000000000000000000000000000000 : ℝ) * (21161717 / 200000 : ℝ)) := by
    refine le_trans ?_ (add_le_add (wtw_exp_ge_pow32 _ (by norm_num)) (wtw_exp_ge_pow32 _ (by norm_num)))
    norm_num
  have hyb : ((-9341 / 10000000 : ℝ)) * (((1 - ((-9341 / 10000000 : ℝ)) * ((1048 : ℝ)) / 128) ^ 128)⁻¹) ≤ ((-9341 / 10000000 : ℝ)) * Real.exp (((-9341 / 10000000 : ℝ)) * ((1048 : ℝ))) := by
    exact mul_le_mul_of_nonpos_left (wtw_exp_le_inv_pow32 _ (by norm_num)) (by norm_num)
  have hqb : ((208355201896007727202012102979835451623346535924630464498087 / 781250000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((208355201896007727202012102979835451623346535924630464498087 / 781250000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1048 : ℝ)) / 128) ^ 128) ≤ ((208355201896007727202012102979835451623346535924630464498087 / 781250000000000000000000000000000000000000000000000000000000000 : ℝ)) * Real.exp (((208355201896007727202012102979835451623346535924630464498087 / 781250000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1048 : ℝ))) := by
    exact mul_le_mul_of_nonneg_left (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)
  have hGP1 : 0 ≤ (-9341 / 10000000 : ℝ) * Real.exp ((-9341 / 10000000 : ℝ) * (1048 : ℝ)) + (208355201896007727202012102979835451623346535924630464498087 / 781250000000000000000000000000000000000000000000000000000000000 : ℝ) * Real.exp ((208355201896007727202012102979835451623346535924630464498087 / 781250000000000000000000000000000000000000000000000000000000000 : ℝ) * (1048 : ℝ)) := by
    have hnum : (0:ℝ) ≤ ((-9341 / 10000000 : ℝ)) * (((1 - ((-9341 / 10000000 : ℝ)) * ((1048 : ℝ)) / 128) ^ 128)⁻¹) + ((208355201896007727202012102979835451623346535924630464498087 / 781250000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((208355201896007727202012102979835451623346535924630464498087 / 781250000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1048 : ℝ)) / 128) ^ 128) := by norm_num
    linarith [hyb, hqb, hnum]
  have htan0 : 1.3236 * (122160447 / 100000000 : ℝ) ≤ Real.exp ((-9341 / 10000000 : ℝ) * (21161717 / 200000 : ℝ)) * (1 + (-9341 / 10000000 : ℝ) * ((357732019 / 1600000 : ℝ) - (21161717 / 200000 : ℝ))) + Real.exp ((208355201896007727202012102979835451623346535924630464498087 / 781250000000000000000000000000000000000000000000000000000000000 : ℝ) * (21161717 / 200000 : ℝ)) * (1 + (208355201896007727202012102979835451623346535924630464498087 / 781250000000000000000000000000000000000000000000000000000000000 : ℝ) * ((357732019 / 1600000 : ℝ) - (21161717 / 200000 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  have htan1 : 1.3236 * (122160447 / 100000000 : ℝ) ≤ Real.exp ((-9341 / 10000000 : ℝ) * (1048 : ℝ)) * (1 + (-9341 / 10000000 : ℝ) * ((357732019 / 1600000 : ℝ) - (1048 : ℝ))) + Real.exp ((208355201896007727202012102979835451623346535924630464498087 / 781250000000000000000000000000000000000000000000000000000000000 : ℝ) * (1048 : ℝ)) * (1 + (208355201896007727202012102979835451623346535924630464498087 / 781250000000000000000000000000000000000000000000000000000000000 : ℝ) * ((357732019 / 1600000 : ℝ) - (1048 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  exact wtw_pair_cell (by linarith [hr]) hY hX ht0 ht2 ht21 hs0 hsq hG0 hGP1 htan0 htan1

/-- Cell `[1.4923, 1.4961]` of the pointwise pair bound. -/
theorem wtw_cell_18 {r t : ℝ} (hr : 0 < r) (hlo : (5969269836374413087271556805903902067791873328916497285981 / 4000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ r) (hhi : r ≤ (4675461089818547863405881879141375807643584806766497370743 / 3125000000000000000000000000000000000000000000000000000000 : ℝ))
    (ht100 : 100 ≤ t) (hz157 : (157.9 : ℝ) ≤ r * t) :
    1.3236 * √r ≤ Real.exp ((BookE.E r - 0.1598) * t) + Real.exp ((BookE.E r - 0.1065 * r) * t) := by
  have hb : (198999 / 1250000 : ℝ) ≤ BookE.E (5969269836374413087271556805903902067791873328916497285981 / 4000000000000000000000000000000000000000000000000000000000 : ℝ) :=
    wtw_E_ge_cert (r0 := (5969269836374413087271556805903902067791873328916497285981 / 4000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (112274277 / 62500000 : ℝ)) (sU := (1796388433 / 1000000000 : ℝ)) (x := (63102631 / 100000000 : ℝ)) (uU := (295613157 / 250000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (63102631 / 100000000 : ℝ)) / (1 + (63102631 / 100000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (63102631 / 100000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hc : (1066157 / 10000000 : ℝ) ≤ BookE.E (4675461089818547863405881879141375807643584806766497370743 / 3125000000000000000000000000000000000000000000000000000000 : ℝ) / (4675461089818547863405881879141375807643584806766497370743 / 3125000000000000000000000000000000000000000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < (4675461089818547863405881879141375807643584806766497370743 / 3125000000000000000000000000000000000000000000000000000000 : ℝ))]
    exact wtw_E_ge_cert (r0 := (4675461089818547863405881879141375807643584806766497370743 / 3125000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (1799571473 / 1000000000 : ℝ)) (sU := (899785737 / 500000000 : ℝ)) (x := (63228611 / 100000000 : ℝ)) (uU := (1183125411 / 1000000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (63228611 / 100000000 : ℝ)) / (1 + (63228611 / 100000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (63228611 / 100000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hEb : (198999 / 1250000 : ℝ) ≤ BookE.E r :=
    le_trans hb (wtw_E_mono (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (5969269836374413087271556805903902067791873328916497285981 / 4000000000000000000000000000000000000000000000000000000000 : ℝ))) (Set.mem_Ioi.mpr hr) hlo)
  have hEc : (1066157 / 10000000 : ℝ) ≤ BookE.E r / r :=
    le_trans hc (BookL1523.lemma_15_23 (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (4675461089818547863405881879141375807643584806766497370743 / 3125000000000000000000000000000000000000000000000000000000 : ℝ))) hhi)
  have hy : (-751 / 1250000 : ℝ) = (198999 / 1250000 : ℝ) - 0.1598 := by norm_num
  have hY : (-751 / 1250000 : ℝ) * t ≤ (BookE.E r - 0.1598) * t := by
    rw [hy]
    exact mul_le_mul_of_nonneg_right (by linarith [hEb]) (by linarith [ht100])
  have hq : (6906445200685195941973191224430814692435197441556387359880017 / 40000000000000000000000000000000000000000000000000000000000000000 : ℝ) = ((1066157 / 10000000 : ℝ) - 0.1065) * (5969269836374413087271556805903902067791873328916497285981 / 4000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hX : (6906445200685195941973191224430814692435197441556387359880017 / 40000000000000000000000000000000000000000000000000000000000000000 : ℝ) * t ≤ (BookE.E r - 0.1065 * r) * t := by
    rw [hq]
    have hr0 := hr.ne'
    have hrt : (BookE.E r - 0.1065 * r) * t = (BookE.E r / r - 0.1065) * (r * t) := by field_simp
    rw [hrt]
    have h2 : ((1066157 / 10000000 : ℝ) - 0.1065) ≤ BookE.E r / r - 0.1065 := by linarith [hEc]
    have h3 : ((5969269836374413087271556805903902067791873328916497285981 / 4000000000000000000000000000000000000000000000000000000000 : ℝ) : ℝ) * t ≤ r * t := by nlinarith [hr, ht100, hlo]
    have h4 : (0:ℝ) ≤ ((1066157 / 10000000 : ℝ) - 0.1065) := by norm_num
    have h5 : (0:ℝ) ≤ r * t := by nlinarith [hr, ht100]
    calc (((1066157 / 10000000 : ℝ) - 0.1065) * (5969269836374413087271556805903902067791873328916497285981 / 4000000000000000000000000000000000000000000000000000000000 : ℝ)) * t = ((1066157 / 10000000 : ℝ) - 0.1065) * ((5969269836374413087271556805903902067791873328916497285981 / 4000000000000000000000000000000000000000000000000000000000 : ℝ) * t) := by ring
      _ ≤ ((1066157 / 10000000 : ℝ) - 0.1065) * (r * t) := mul_le_mul_of_nonneg_left h3 h4
      _ ≤ (BookE.E r / r - 0.1065) * (r * t) := mul_le_mul_of_nonneg_right h2 h5
  have ht0 : (105537719 / 1000000 : ℝ) ≤ t := by
    have h1 : (157.9 : ℝ) / (4675461089818547863405881879141375807643584806766497370743 / 3125000000000000000000000000000000000000000000000000000000 : ℝ) ≤ t := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (4675461089818547863405881879141375807643584806766497370743 / 3125000000000000000000000000000000000000000000000000000000 : ℝ))]
      nlinarith [hz157, hhi, hr, ht100]
    have h2 : (105537719 / 1000000 : ℝ) ≤ max 100 ((157.9 : ℝ) / (4675461089818547863405881879141375807643584806766497370743 / 3125000000000000000000000000000000000000000000000000000000 : ℝ)) := by norm_num
    exact le_trans h2 (max_le ht100 h1)
  have hsq : r ≤ (122317111 / 100000000 : ℝ) ^ 2 := by
    have h : (4675461089818547863405881879141375807643584806766497370743 / 3125000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (122317111 / 100000000 : ℝ) ^ 2 := by norm_num
    linarith [hhi, h]
  have hs0 : (0:ℝ) ≤ (122317111 / 100000000 : ℝ) := by norm_num
  have ht2 : (105537719 / 1000000 : ℝ) ≤ (2356764033 / 8000000 : ℝ) := by norm_num
  have ht21 : (2356764033 / 8000000 : ℝ) ≤ (1618 : ℝ) := by norm_num
  have hG0 : 1.3236 * (122317111 / 100000000 : ℝ) ≤ Real.exp ((-751 / 1250000 : ℝ) * (105537719 / 1000000 : ℝ)) + Real.exp ((6906445200685195941973191224430814692435197441556387359880017 / 40000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (105537719 / 1000000 : ℝ)) := by
    refine le_trans ?_ (add_le_add (wtw_exp_ge_pow32 _ (by norm_num)) (wtw_exp_ge_pow32 _ (by norm_num)))
    norm_num
  have hyb : ((-751 / 1250000 : ℝ)) * (((1 - ((-751 / 1250000 : ℝ)) * ((1618 : ℝ)) / 128) ^ 128)⁻¹) ≤ ((-751 / 1250000 : ℝ)) * Real.exp (((-751 / 1250000 : ℝ)) * ((1618 : ℝ))) := by
    exact mul_le_mul_of_nonpos_left (wtw_exp_le_inv_pow32 _ (by norm_num)) (by norm_num)
  have hqb : ((6906445200685195941973191224430814692435197441556387359880017 / 40000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((6906445200685195941973191224430814692435197441556387359880017 / 40000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1618 : ℝ)) / 128) ^ 128) ≤ ((6906445200685195941973191224430814692435197441556387359880017 / 40000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * Real.exp (((6906445200685195941973191224430814692435197441556387359880017 / 40000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1618 : ℝ))) := by
    exact mul_le_mul_of_nonneg_left (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)
  have hGP1 : 0 ≤ (-751 / 1250000 : ℝ) * Real.exp ((-751 / 1250000 : ℝ) * (1618 : ℝ)) + (6906445200685195941973191224430814692435197441556387359880017 / 40000000000000000000000000000000000000000000000000000000000000000 : ℝ) * Real.exp ((6906445200685195941973191224430814692435197441556387359880017 / 40000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (1618 : ℝ)) := by
    have hnum : (0:ℝ) ≤ ((-751 / 1250000 : ℝ)) * (((1 - ((-751 / 1250000 : ℝ)) * ((1618 : ℝ)) / 128) ^ 128)⁻¹) + ((6906445200685195941973191224430814692435197441556387359880017 / 40000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((6906445200685195941973191224430814692435197441556387359880017 / 40000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1618 : ℝ)) / 128) ^ 128) := by norm_num
    linarith [hyb, hqb, hnum]
  have htan0 : 1.3236 * (122317111 / 100000000 : ℝ) ≤ Real.exp ((-751 / 1250000 : ℝ) * (105537719 / 1000000 : ℝ)) * (1 + (-751 / 1250000 : ℝ) * ((2356764033 / 8000000 : ℝ) - (105537719 / 1000000 : ℝ))) + Real.exp ((6906445200685195941973191224430814692435197441556387359880017 / 40000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (105537719 / 1000000 : ℝ)) * (1 + (6906445200685195941973191224430814692435197441556387359880017 / 40000000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((2356764033 / 8000000 : ℝ) - (105537719 / 1000000 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  have htan1 : 1.3236 * (122317111 / 100000000 : ℝ) ≤ Real.exp ((-751 / 1250000 : ℝ) * (1618 : ℝ)) * (1 + (-751 / 1250000 : ℝ) * ((2356764033 / 8000000 : ℝ) - (1618 : ℝ))) + Real.exp ((6906445200685195941973191224430814692435197441556387359880017 / 40000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (1618 : ℝ)) * (1 + (6906445200685195941973191224430814692435197441556387359880017 / 40000000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((2356764033 / 8000000 : ℝ) - (1618 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  exact wtw_pair_cell (by linarith [hr]) hY hX ht0 ht2 ht21 hs0 hsq hG0 hGP1 htan0 htan1

/-- Cell `[1.4961, 1.4998]` of the pointwise pair bound. -/
theorem wtw_cell_19 {r t : ℝ} (hr : 0 < r) (hlo : (4675461089818547863405881879141375807643584806766497370743 / 3125000000000000000000000000000000000000000000000000000000 : ℝ) ≤ r) (hhi : r ≤ (74988680492582222012703689907989342104592566288679047550053 / 50000000000000000000000000000000000000000000000000000000000 : ℝ))
    (ht100 : 100 ≤ t) (hz157 : (157.9 : ℝ) ≤ r * t) :
    1.3236 * √r ≤ Real.exp ((BookE.E r - 0.1598) * t) + Real.exp ((BookE.E r - 0.1065 * r) * t) := by
  have hb : (199391 / 1250000 : ℝ) ≤ BookE.E (4675461089818547863405881879141375807643584806766497370743 / 3125000000000000000000000000000000000000000000000000000000 : ℝ) :=
    wtw_E_ge_cert (r0 := (4675461089818547863405881879141375807643584806766497370743 / 3125000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (1799571473 / 1000000000 : ℝ)) (sU := (899785737 / 500000000 : ℝ)) (x := (63228611 / 100000000 : ℝ)) (uU := (1183125411 / 1000000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (63228611 / 100000000 : ℝ)) / (1 + (63228611 / 100000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (63228611 / 100000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hc : (266389 / 2500000 : ℝ) ≤ BookE.E (74988680492582222012703689907989342104592566288679047550053 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) / (74988680492582222012703689907989342104592566288679047550053 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < (74988680492582222012703689907989342104592566288679047550053 / 50000000000000000000000000000000000000000000000000000000000 : ℝ))]
    exact wtw_E_ge_cert (r0 := (74988680492582222012703689907989342104592566288679047550053 / 50000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (901293637 / 500000000 : ℝ)) (sU := (72103491 / 40000000 : ℝ)) (x := (63347741 / 100000000 : ℝ)) (uU := (1183762493 / 1000000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (63347741 / 100000000 : ℝ)) / (1 + (63347741 / 100000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (63347741 / 100000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hEb : (199391 / 1250000 : ℝ) ≤ BookE.E r :=
    le_trans hb (wtw_E_mono (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (4675461089818547863405881879141375807643584806766497370743 / 3125000000000000000000000000000000000000000000000000000000 : ℝ))) (Set.mem_Ioi.mpr hr) hlo)
  have hEc : (266389 / 2500000 : ℝ) ≤ BookE.E r / r :=
    le_trans hc (BookL1523.lemma_15_23 (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (74988680492582222012703689907989342104592566288679047550053 / 50000000000000000000000000000000000000000000000000000000000 : ℝ))) hhi)
  have hy : (-359 / 1250000 : ℝ) = (199391 / 1250000 : ℝ) - 0.1598 := by norm_num
  have hY : (-359 / 1250000 : ℝ) * t ≤ (BookE.E r - 0.1598) * t := by
    rw [hy]
    exact mul_le_mul_of_nonneg_right (by linarith [hEb]) (by linarith [ht100])
  have hq : (649889091484778153013417581200651237262458288140543134533277 / 7812500000000000000000000000000000000000000000000000000000000000 : ℝ) = ((266389 / 2500000 : ℝ) - 0.1065) * (4675461089818547863405881879141375807643584806766497370743 / 3125000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hX : (649889091484778153013417581200651237262458288140543134533277 / 7812500000000000000000000000000000000000000000000000000000000000 : ℝ) * t ≤ (BookE.E r - 0.1065 * r) * t := by
    rw [hq]
    have hr0 := hr.ne'
    have hrt : (BookE.E r - 0.1065 * r) * t = (BookE.E r / r - 0.1065) * (r * t) := by field_simp
    rw [hrt]
    have h2 : ((266389 / 2500000 : ℝ) - 0.1065) ≤ BookE.E r / r - 0.1065 := by linarith [hEc]
    have h3 : ((4675461089818547863405881879141375807643584806766497370743 / 3125000000000000000000000000000000000000000000000000000000 : ℝ) : ℝ) * t ≤ r * t := by nlinarith [hr, ht100, hlo]
    have h4 : (0:ℝ) ≤ ((266389 / 2500000 : ℝ) - 0.1065) := by norm_num
    have h5 : (0:ℝ) ≤ r * t := by nlinarith [hr, ht100]
    calc (((266389 / 2500000 : ℝ) - 0.1065) * (4675461089818547863405881879141375807643584806766497370743 / 3125000000000000000000000000000000000000000000000000000000 : ℝ)) * t = ((266389 / 2500000 : ℝ) - 0.1065) * ((4675461089818547863405881879141375807643584806766497370743 / 3125000000000000000000000000000000000000000000000000000000 : ℝ) * t) := by ring
      _ ≤ ((266389 / 2500000 : ℝ) - 0.1065) * (r * t) := mul_le_mul_of_nonneg_left h3 h4
      _ ≤ (BookE.E r / r - 0.1065) * (r * t) := mul_le_mul_of_nonneg_right h2 h5
  have ht0 : (26320639 / 250000 : ℝ) ≤ t := by
    have h1 : (157.9 : ℝ) / (74988680492582222012703689907989342104592566288679047550053 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ t := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (74988680492582222012703689907989342104592566288679047550053 / 50000000000000000000000000000000000000000000000000000000000 : ℝ))]
      nlinarith [hz157, hhi, hr, ht100]
    have h2 : (26320639 / 250000 : ℝ) ≤ max 100 ((157.9 : ℝ) / (74988680492582222012703689907989342104592566288679047550053 / 50000000000000000000000000000000000000000000000000000000000 : ℝ)) := by norm_num
    exact le_trans h2 (max_le ht100 h1)
  have hsq : r ≤ (24493049 / 20000000 : ℝ) ^ 2 := by
    have h : (74988680492582222012703689907989342104592566288679047550053 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (24493049 / 20000000 : ℝ) ^ 2 := by norm_num
    linarith [hhi, h]
  have hs0 : (0:ℝ) ≤ (24493049 / 20000000 : ℝ) := by norm_num
  have ht2 : (26320639 / 250000 : ℝ) ≤ (1023494473 / 2000000 : ℝ) := by norm_num
  have ht21 : (1023494473 / 2000000 : ℝ) ≤ (3357 : ℝ) := by norm_num
  have hG0 : 1.3236 * (24493049 / 20000000 : ℝ) ≤ Real.exp ((-359 / 1250000 : ℝ) * (26320639 / 250000 : ℝ)) + Real.exp ((649889091484778153013417581200651237262458288140543134533277 / 7812500000000000000000000000000000000000000000000000000000000000 : ℝ) * (26320639 / 250000 : ℝ)) := by
    refine le_trans ?_ (add_le_add (wtw_exp_ge_pow32 _ (by norm_num)) (wtw_exp_ge_pow32 _ (by norm_num)))
    norm_num
  have hyb : ((-359 / 1250000 : ℝ)) * (((1 - ((-359 / 1250000 : ℝ)) * ((3357 : ℝ)) / 128) ^ 128)⁻¹) ≤ ((-359 / 1250000 : ℝ)) * Real.exp (((-359 / 1250000 : ℝ)) * ((3357 : ℝ))) := by
    exact mul_le_mul_of_nonpos_left (wtw_exp_le_inv_pow32 _ (by norm_num)) (by norm_num)
  have hqb : ((649889091484778153013417581200651237262458288140543134533277 / 7812500000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((649889091484778153013417581200651237262458288140543134533277 / 7812500000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((3357 : ℝ)) / 128) ^ 128) ≤ ((649889091484778153013417581200651237262458288140543134533277 / 7812500000000000000000000000000000000000000000000000000000000000 : ℝ)) * Real.exp (((649889091484778153013417581200651237262458288140543134533277 / 7812500000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((3357 : ℝ))) := by
    exact mul_le_mul_of_nonneg_left (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)
  have hGP1 : 0 ≤ (-359 / 1250000 : ℝ) * Real.exp ((-359 / 1250000 : ℝ) * (3357 : ℝ)) + (649889091484778153013417581200651237262458288140543134533277 / 7812500000000000000000000000000000000000000000000000000000000000 : ℝ) * Real.exp ((649889091484778153013417581200651237262458288140543134533277 / 7812500000000000000000000000000000000000000000000000000000000000 : ℝ) * (3357 : ℝ)) := by
    have hnum : (0:ℝ) ≤ ((-359 / 1250000 : ℝ)) * (((1 - ((-359 / 1250000 : ℝ)) * ((3357 : ℝ)) / 128) ^ 128)⁻¹) + ((649889091484778153013417581200651237262458288140543134533277 / 7812500000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((1 + ((649889091484778153013417581200651237262458288140543134533277 / 7812500000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((3357 : ℝ)) / 128) ^ 128) := by norm_num
    linarith [hyb, hqb, hnum]
  have htan0 : 1.3236 * (24493049 / 20000000 : ℝ) ≤ Real.exp ((-359 / 1250000 : ℝ) * (26320639 / 250000 : ℝ)) * (1 + (-359 / 1250000 : ℝ) * ((1023494473 / 2000000 : ℝ) - (26320639 / 250000 : ℝ))) + Real.exp ((649889091484778153013417581200651237262458288140543134533277 / 7812500000000000000000000000000000000000000000000000000000000000 : ℝ) * (26320639 / 250000 : ℝ)) * (1 + (649889091484778153013417581200651237262458288140543134533277 / 7812500000000000000000000000000000000000000000000000000000000000 : ℝ) * ((1023494473 / 2000000 : ℝ) - (26320639 / 250000 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  have htan1 : 1.3236 * (24493049 / 20000000 : ℝ) ≤ Real.exp ((-359 / 1250000 : ℝ) * (3357 : ℝ)) * (1 + (-359 / 1250000 : ℝ) * ((1023494473 / 2000000 : ℝ) - (3357 : ℝ))) + Real.exp ((649889091484778153013417581200651237262458288140543134533277 / 7812500000000000000000000000000000000000000000000000000000000000 : ℝ) * (3357 : ℝ)) * (1 + (649889091484778153013417581200651237262458288140543134533277 / 7812500000000000000000000000000000000000000000000000000000000000 : ℝ) * ((1023494473 / 2000000 : ℝ) - (3357 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  exact wtw_pair_cell (by linarith [hr]) hY hX ht0 ht2 ht21 hs0 hsq hG0 hGP1 htan0 htan1

/-- Cell `[1.4998, 1.5031]` (trivial: `y + q ≥ 0`). -/
theorem wtw_cell_20 {r t : ℝ} (hr : 0 < r) (hlo : (74988680492582222012703689907989342104592566288679047550053 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ r) (hhi : r ≤ (9394481663202875615074123419095190084640948789987606723431 / 6250000000000000000000000000000000000000000000000000000000 : ℝ))
    (ht100 : 100 ≤ t) (hz157 : (157.9 : ℝ) ≤ r * t) :
    1.3236 * √r ≤ Real.exp ((BookE.E r - 0.1598) * t) + Real.exp ((BookE.E r - 0.1065 * r) * t) := by
  have hb : (399523 / 2500000 : ℝ) ≤ BookE.E (74988680492582222012703689907989342104592566288679047550053 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) :=
    wtw_E_ge_cert (r0 := (74988680492582222012703689907989342104592566288679047550053 / 50000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (901293637 / 500000000 : ℝ)) (sU := (72103491 / 40000000 : ℝ)) (x := (63347741 / 100000000 : ℝ)) (uU := (1183762493 / 1000000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (63347741 / 100000000 : ℝ)) / (1 + (63347741 / 100000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (63347741 / 100000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hc : (1065001 / 10000000 : ℝ) ≤ BookE.E (9394481663202875615074123419095190084640948789987606723431 / 6250000000000000000000000000000000000000000000000000000000 : ℝ) / (9394481663202875615074123419095190084640948789987606723431 / 6250000000000000000000000000000000000000000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < (9394481663202875615074123419095190084640948789987606723431 / 6250000000000000000000000000000000000000000000000000000000 : ℝ))]
    exact wtw_E_ge_cert (r0 := (9394481663202875615074123419095190084640948789987606723431 / 6250000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (1805370021 / 1000000000 : ℝ)) (sU := (902685011 / 500000000 : ℝ)) (x := (31728733 / 50000000 : ℝ)) (uU := (592175019 / 500000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (31728733 / 50000000 : ℝ)) / (1 + (31728733 / 50000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (31728733 / 50000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hEb : (399523 / 2500000 : ℝ) ≤ BookE.E r :=
    le_trans hb (wtw_E_mono (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (74988680492582222012703689907989342104592566288679047550053 / 50000000000000000000000000000000000000000000000000000000000 : ℝ))) (Set.mem_Ioi.mpr hr) hlo)
  have hEc : (1065001 / 10000000 : ℝ) ≤ BookE.E r / r :=
    le_trans hc (BookL1523.lemma_15_23 (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (9394481663202875615074123419095190084640948789987606723431 / 6250000000000000000000000000000000000000000000000000000000 : ℝ))) hhi)
  have hy : (23 / 2500000 : ℝ) = (399523 / 2500000 : ℝ) - 0.1598 := by norm_num
  have hY : (23 / 2500000 : ℝ) * t ≤ (BookE.E r - 0.1598) * t := by
    rw [hy]
    exact mul_le_mul_of_nonneg_right (by linarith [hEb]) (by linarith [ht100])
  have hq : (74988680492582222012703689907989342104592566288679047550053 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) = ((1065001 / 10000000 : ℝ) - 0.1065) * (74988680492582222012703689907989342104592566288679047550053 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hX : (74988680492582222012703689907989342104592566288679047550053 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * t ≤ (BookE.E r - 0.1065 * r) * t := by
    rw [hq]
    have hr0 := hr.ne'
    have hrt : (BookE.E r - 0.1065 * r) * t = (BookE.E r / r - 0.1065) * (r * t) := by field_simp
    rw [hrt]
    have h2 : ((1065001 / 10000000 : ℝ) - 0.1065) ≤ BookE.E r / r - 0.1065 := by linarith [hEc]
    have h3 : ((74988680492582222012703689907989342104592566288679047550053 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) : ℝ) * t ≤ r * t := by nlinarith [hr, ht100, hlo]
    have h4 : (0:ℝ) ≤ ((1065001 / 10000000 : ℝ) - 0.1065) := by norm_num
    have h5 : (0:ℝ) ≤ r * t := by nlinarith [hr, ht100]
    calc (((1065001 / 10000000 : ℝ) - 0.1065) * (74988680492582222012703689907989342104592566288679047550053 / 50000000000000000000000000000000000000000000000000000000000 : ℝ)) * t = ((1065001 / 10000000 : ℝ) - 0.1065) * ((74988680492582222012703689907989342104592566288679047550053 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) * t) := by ring
      _ ≤ ((1065001 / 10000000 : ℝ) - 0.1065) * (r * t) := mul_le_mul_of_nonneg_left h3 h4
      _ ≤ (BookE.E r / r - 0.1065) * (r * t) := mul_le_mul_of_nonneg_right h2 h5
  have ht0 : (105048371 / 1000000 : ℝ) ≤ t := by
    have h1 : (157.9 : ℝ) / (9394481663202875615074123419095190084640948789987606723431 / 6250000000000000000000000000000000000000000000000000000000 : ℝ) ≤ t := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (9394481663202875615074123419095190084640948789987606723431 / 6250000000000000000000000000000000000000000000000000000000 : ℝ))]
      nlinarith [hz157, hhi, hr, ht100]
    have h2 : (105048371 / 1000000 : ℝ) ≤ max 100 ((157.9 : ℝ) / (9394481663202875615074123419095190084640948789987606723431 / 6250000000000000000000000000000000000000000000000000000000 : ℝ)) := by norm_num
    exact le_trans h2 (max_le ht100 h1)
  have hsq : r ≤ (4904067 / 4000000 : ℝ) ^ 2 := by
    have h : (9394481663202875615074123419095190084640948789987606723431 / 6250000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (4904067 / 4000000 : ℝ) ^ 2 := by norm_num
    linarith [hhi, h]
  have hsqrt : √r ≤ (4904067 / 4000000 : ℝ) := Real.sqrt_le_iff.mpr ⟨by linarith [hr], hsq⟩
  have hL : 1.3236 * √r ≤ 2 + ((23 / 2500000 : ℝ) + (74988680492582222012703689907989342104592566288679047550053 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (105048371 / 1000000 : ℝ) := by
    have h : 1.3236 * (4904067 / 4000000 : ℝ) ≤ 2 + ((23 / 2500000 : ℝ) + (74988680492582222012703689907989342104592566288679047550053 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (105048371 / 1000000 : ℝ) := by norm_num
    have h2 : 1.3236 * √r ≤ 1.3236 * (4904067 / 4000000 : ℝ) := mul_le_mul_of_nonneg_left hsqrt (by norm_num)
    linarith
  have hsum : 2 + ((23 / 2500000 : ℝ) + (74988680492582222012703689907989342104592566288679047550053 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * t ≤ Real.exp ((23 / 2500000 : ℝ) * t) + Real.exp ((74988680492582222012703689907989342104592566288679047550053 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * t) := by
    have h1 := Real.add_one_le_exp ((23 / 2500000 : ℝ) * t)
    have h2 := Real.add_one_le_exp ((74988680492582222012703689907989342104592566288679047550053 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * t)
    linarith
  have hyq0 : (0:ℝ) ≤ (23 / 2500000 : ℝ) + (74988680492582222012703689907989342104592566288679047550053 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hyq2 : (2:ℝ) + ((23 / 2500000 : ℝ) + (74988680492582222012703689907989342104592566288679047550053 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (105048371 / 1000000 : ℝ) ≤ 2 + ((23 / 2500000 : ℝ) + (74988680492582222012703689907989342104592566288679047550053 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * t := by
    have h3 : ((23 / 2500000 : ℝ) + (74988680492582222012703689907989342104592566288679047550053 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (105048371 / 1000000 : ℝ) ≤ ((23 / 2500000 : ℝ) + (74988680492582222012703689907989342104592566288679047550053 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * t := mul_le_mul_of_nonneg_left (by linarith [ht100, ht0]) hyq0
    linarith
  have hexpY : Real.exp ((23 / 2500000 : ℝ) * t) ≤ Real.exp ((BookE.E r - 0.1598) * t) := Real.exp_le_exp.mpr hY
  have hexpX : Real.exp ((74988680492582222012703689907989342104592566288679047550053 / 500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * t) ≤ Real.exp ((BookE.E r - 0.1065 * r) * t) := Real.exp_le_exp.mpr hX
  linarith [hL, hsum, hyq2, hexpY, hexpX]

/-- Cell `[1.5031, 1.5121]` of the pointwise pair bound. -/
theorem wtw_cell_21 {r t : ℝ} (hr : 0 < r) (hlo : (9394481663202875615074123419095190084640948789987606723431 / 6250000000000000000000000000000000000000000000000000000000 : ℝ) ≤ r) (hhi : r ≤ (18901566540496904384365455996208866470373332264568393944603 / 12500000000000000000000000000000000000000000000000000000000 : ℝ))
    (ht100 : 100 ≤ t) (hz157 : (157.9 : ℝ) ≤ r * t) :
    1.3236 * √r ≤ Real.exp ((BookE.E r - 0.1598) * t) + Real.exp ((BookE.E r - 0.1065 * r) * t) := by
  have hb : (800411 / 5000000 : ℝ) ≤ BookE.E (9394481663202875615074123419095190084640948789987606723431 / 6250000000000000000000000000000000000000000000000000000000 : ℝ) :=
    wtw_E_ge_cert (r0 := (9394481663202875615074123419095190084640948789987606723431 / 6250000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (1805370021 / 1000000000 : ℝ)) (sU := (902685011 / 500000000 : ℝ)) (x := (31728733 / 50000000 : ℝ)) (uU := (592175019 / 500000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (31728733 / 50000000 : ℝ)) / (1 + (31728733 / 50000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (31728733 / 50000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hc : (1063509 / 10000000 : ℝ) ≤ BookE.E (18901566540496904384365455996208866470373332264568393944603 / 12500000000000000000000000000000000000000000000000000000000 : ℝ) / (18901566540496904384365455996208866470373332264568393944603 / 12500000000000000000000000000000000000000000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < (18901566540496904384365455996208866470373332264568393944603 / 12500000000000000000000000000000000000000000000000000000000 : ℝ))]
    exact wtw_E_ge_cert (r0 := (18901566540496904384365455996208866470373332264568393944603 / 12500000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (1812876993 / 1000000000 : ℝ)) (sU := (906438497 / 500000000 : ℝ)) (x := (63752529 / 100000000 : ℝ)) (uU := (592966799 / 500000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (63752529 / 100000000 : ℝ)) / (1 + (63752529 / 100000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (63752529 / 100000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hEb : (800411 / 5000000 : ℝ) ≤ BookE.E r :=
    le_trans hb (wtw_E_mono (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (9394481663202875615074123419095190084640948789987606723431 / 6250000000000000000000000000000000000000000000000000000000 : ℝ))) (Set.mem_Ioi.mpr hr) hlo)
  have hEc : (1063509 / 10000000 : ℝ) ≤ BookE.E r / r :=
    le_trans hc (BookL1523.lemma_15_23 (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (18901566540496904384365455996208866470373332264568393944603 / 12500000000000000000000000000000000000000000000000000000000 : ℝ))) hhi)
  have hy : (1411 / 5000000 : ℝ) = (800411 / 5000000 : ℝ) - 0.1598 := by norm_num
  have hY : (1411 / 5000000 : ℝ) * t ≤ (BookE.E r - 0.1598) * t := by
    rw [hy]
    exact mul_le_mul_of_nonneg_right (by linarith [hEb]) (by linarith [ht100])
  have hq : (-23978673125840633869842127192488558189519772353067910200439 / 25000000000000000000000000000000000000000000000000000000000000 : ℝ) = (800411 / 5000000 : ℝ) - 0.1065 * (18901566540496904384365455996208866470373332264568393944603 / 12500000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hX : (-23978673125840633869842127192488558189519772353067910200439 / 25000000000000000000000000000000000000000000000000000000000000 : ℝ) * t ≤ (BookE.E r - 0.1065 * r) * t := by
    rw [hq]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith [ht100])
    nlinarith [hEb, hhi]
  have ht0 : (104422561 / 1000000 : ℝ) ≤ t := by
    have h1 : (157.9 : ℝ) / (18901566540496904384365455996208866470373332264568393944603 / 12500000000000000000000000000000000000000000000000000000000 : ℝ) ≤ t := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (18901566540496904384365455996208866470373332264568393944603 / 12500000000000000000000000000000000000000000000000000000000 : ℝ))]
      nlinarith [hz157, hhi, hr, ht100]
    have h2 : (104422561 / 1000000 : ℝ) ≤ max 100 ((157.9 : ℝ) / (18901566540496904384365455996208866470373332264568393944603 / 12500000000000000000000000000000000000000000000000000000000 : ℝ)) := by norm_num
    exact le_trans h2 (max_le ht100 h1)
  have hsq : r ≤ (61484253 / 50000000 : ℝ) ^ 2 := by
    have h : (18901566540496904384365455996208866470373332264568393944603 / 12500000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (61484253 / 50000000 : ℝ) ^ 2 := by norm_num
    linarith [hhi, h]
  have hs0 : (0:ℝ) ≤ (61484253 / 50000000 : ℝ) := by norm_num
  have ht2 : (104422561 / 1000000 : ℝ) ≤ (1719957927 / 8000000 : ℝ) := by norm_num
  have ht21 : (1719957927 / 8000000 : ℝ) ≤ (989 : ℝ) := by norm_num
  have hG0 : 1.3236 * (61484253 / 50000000 : ℝ) ≤ Real.exp ((1411 / 5000000 : ℝ) * (104422561 / 1000000 : ℝ)) + Real.exp ((-23978673125840633869842127192488558189519772353067910200439 / 25000000000000000000000000000000000000000000000000000000000000 : ℝ) * (104422561 / 1000000 : ℝ)) := by
    refine le_trans ?_ (add_le_add (wtw_exp_ge_pow32 _ (by norm_num)) (wtw_exp_ge_pow32 _ (by norm_num)))
    norm_num
  have hyb : ((1411 / 5000000 : ℝ)) * ((1 + ((1411 / 5000000 : ℝ)) * ((989 : ℝ)) / 128) ^ 128) ≤ ((1411 / 5000000 : ℝ)) * Real.exp (((1411 / 5000000 : ℝ)) * ((989 : ℝ))) := by
    exact mul_le_mul_of_nonneg_left (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)
  have hqb : ((-23978673125840633869842127192488558189519772353067910200439 / 25000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (((1 - ((-23978673125840633869842127192488558189519772353067910200439 / 25000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((989 : ℝ)) / 128) ^ 128)⁻¹) ≤ ((-23978673125840633869842127192488558189519772353067910200439 / 25000000000000000000000000000000000000000000000000000000000000 : ℝ)) * Real.exp (((-23978673125840633869842127192488558189519772353067910200439 / 25000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((989 : ℝ))) := by
    exact mul_le_mul_of_nonpos_left (wtw_exp_le_inv_pow32 _ (by norm_num)) (by norm_num)
  have hGP1 : 0 ≤ (1411 / 5000000 : ℝ) * Real.exp ((1411 / 5000000 : ℝ) * (989 : ℝ)) + (-23978673125840633869842127192488558189519772353067910200439 / 25000000000000000000000000000000000000000000000000000000000000 : ℝ) * Real.exp ((-23978673125840633869842127192488558189519772353067910200439 / 25000000000000000000000000000000000000000000000000000000000000 : ℝ) * (989 : ℝ)) := by
    have hnum : (0:ℝ) ≤ ((1411 / 5000000 : ℝ)) * ((1 + ((1411 / 5000000 : ℝ)) * ((989 : ℝ)) / 128) ^ 128) + ((-23978673125840633869842127192488558189519772353067910200439 / 25000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (((1 - ((-23978673125840633869842127192488558189519772353067910200439 / 25000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((989 : ℝ)) / 128) ^ 128)⁻¹) := by norm_num
    linarith [hyb, hqb, hnum]
  have htan0 : 1.3236 * (61484253 / 50000000 : ℝ) ≤ Real.exp ((1411 / 5000000 : ℝ) * (104422561 / 1000000 : ℝ)) * (1 + (1411 / 5000000 : ℝ) * ((1719957927 / 8000000 : ℝ) - (104422561 / 1000000 : ℝ))) + Real.exp ((-23978673125840633869842127192488558189519772353067910200439 / 25000000000000000000000000000000000000000000000000000000000000 : ℝ) * (104422561 / 1000000 : ℝ)) * (1 + (-23978673125840633869842127192488558189519772353067910200439 / 25000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((1719957927 / 8000000 : ℝ) - (104422561 / 1000000 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  have htan1 : 1.3236 * (61484253 / 50000000 : ℝ) ≤ Real.exp ((1411 / 5000000 : ℝ) * (989 : ℝ)) * (1 + (1411 / 5000000 : ℝ) * ((1719957927 / 8000000 : ℝ) - (989 : ℝ))) + Real.exp ((-23978673125840633869842127192488558189519772353067910200439 / 25000000000000000000000000000000000000000000000000000000000000 : ℝ) * (989 : ℝ)) * (1 + (-23978673125840633869842127192488558189519772353067910200439 / 25000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((1719957927 / 8000000 : ℝ) - (989 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  exact wtw_pair_cell (by linarith [hr]) hY hX ht0 ht2 ht21 hs0 hsq hG0 hGP1 htan0 htan1

/-- Cell `[1.5121, 1.5410]` of the pointwise pair bound. -/
theorem wtw_cell_22 {r t : ℝ} (hr : 0 < r) (hlo : (18901566540496904384365455996208866470373332264568393944603 / 12500000000000000000000000000000000000000000000000000000000 : ℝ) ≤ r) (hhi : r ≤ (240787464535925999910376612474075845578454958621591745647 / 156250000000000000000000000000000000000000000000000000000 : ℝ))
    (ht100 : 100 ≤ t) (hz157 : (157.9 : ℝ) ≤ r * t) :
    1.3236 * √r ≤ Real.exp ((BookE.E r - 0.1598) * t) + Real.exp ((BookE.E r - 0.1065 * r) * t) := by
  have hb : (10051 / 62500 : ℝ) ≤ BookE.E (18901566540496904384365455996208866470373332264568393944603 / 12500000000000000000000000000000000000000000000000000000000 : ℝ) :=
    wtw_E_ge_cert (r0 := (18901566540496904384365455996208866470373332264568393944603 / 12500000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (1812876993 / 1000000000 : ℝ)) (sU := (906438497 / 500000000 : ℝ)) (x := (63752529 / 100000000 : ℝ)) (uU := (592966799 / 500000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (63752529 / 100000000 : ℝ)) / (1 + (63752529 / 100000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (63752529 / 100000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hc : (105873 / 1000000 : ℝ) ≤ BookE.E (240787464535925999910376612474075845578454958621591745647 / 156250000000000000000000000000000000000000000000000000000 : ℝ) / (240787464535925999910376612474075845578454958621591745647 / 156250000000000000000000000000000000000000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < (240787464535925999910376612474075845578454958621591745647 / 156250000000000000000000000000000000000000000000000000000 : ℝ))]
    exact wtw_E_ge_cert (r0 := (240787464535925999910376612474075845578454958621591745647 / 156250000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (229632981 / 125000000 : ℝ)) (sU := (1837063849 / 1000000000 : ℝ)) (x := (64694043 / 100000000 : ℝ)) (uU := (1191021379 / 1000000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (64694043 / 100000000 : ℝ)) / (1 + (64694043 / 100000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (64694043 / 100000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hEb : (10051 / 62500 : ℝ) ≤ BookE.E r :=
    le_trans hb (wtw_E_mono (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (18901566540496904384365455996208866470373332264568393944603 / 12500000000000000000000000000000000000000000000000000000000 : ℝ))) (Set.mem_Ioi.mpr hr) hlo)
  have hEc : (105873 / 1000000 : ℝ) ≤ BookE.E r / r :=
    le_trans hc (BookL1523.lemma_15_23 (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (240787464535925999910376612474075845578454958621591745647 / 156250000000000000000000000000000000000000000000000000000 : ℝ))) hhi)
  have hy : (127 / 125000 : ℝ) = (10051 / 62500 : ℝ) - 0.1598 := by norm_num
  have hY : (127 / 125000 : ℝ) * t ≤ (BookE.E r - 0.1598) * t := by
    rw [hy]
    exact mul_le_mul_of_nonneg_right (by linarith [hEb]) (by linarith [ht100])
  have hq : (-1032729946152237980910218456978155108210906186399041822811 / 312500000000000000000000000000000000000000000000000000000000 : ℝ) = (10051 / 62500 : ℝ) - 0.1065 * (240787464535925999910376612474075845578454958621591745647 / 156250000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hX : (-1032729946152237980910218456978155108210906186399041822811 / 312500000000000000000000000000000000000000000000000000000000 : ℝ) * t ≤ (BookE.E r - 0.1065 * r) * t := by
    rw [hq]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith [ht100])
    nlinarith [hEb, hhi]
  have ht0 : (51231643 / 500000 : ℝ) ≤ t := by
    have h1 : (157.9 : ℝ) / (240787464535925999910376612474075845578454958621591745647 / 156250000000000000000000000000000000000000000000000000000 : ℝ) ≤ t := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (240787464535925999910376612474075845578454958621591745647 / 156250000000000000000000000000000000000000000000000000000 : ℝ))]
      nlinarith [hz157, hhi, hr, ht100]
    have h2 : (51231643 / 500000 : ℝ) ≤ max 100 ((157.9 : ℝ) / (240787464535925999910376612474075845578454958621591745647 / 156250000000000000000000000000000000000000000000000000000 : ℝ)) := by norm_num
    exact le_trans h2 (max_le ht100 h1)
  have hsq : r ≤ (969833 / 781250 : ℝ) ^ 2 := by
    have h : (240787464535925999910376612474075845578454958621591745647 / 156250000000000000000000000000000000000000000000000000000 : ℝ) ≤ (969833 / 781250 : ℝ) ^ 2 := by norm_num
    linarith [hhi, h]
  have hs0 : (0:ℝ) ≤ (969833 / 781250 : ℝ) := by norm_num
  have ht2 : (51231643 / 500000 : ℝ) ≤ (495621501 / 4000000 : ℝ) := by norm_num
  have ht21 : (495621501 / 4000000 : ℝ) ≤ (274 : ℝ) := by norm_num
  have hG0 : 1.3236 * (969833 / 781250 : ℝ) ≤ Real.exp ((127 / 125000 : ℝ) * (51231643 / 500000 : ℝ)) + Real.exp ((-1032729946152237980910218456978155108210906186399041822811 / 312500000000000000000000000000000000000000000000000000000000 : ℝ) * (51231643 / 500000 : ℝ)) := by
    refine le_trans ?_ (add_le_add (wtw_exp_ge_pow32 _ (by norm_num)) (wtw_exp_ge_pow32 _ (by norm_num)))
    norm_num
  have hyb : ((127 / 125000 : ℝ)) * ((1 + ((127 / 125000 : ℝ)) * ((274 : ℝ)) / 128) ^ 128) ≤ ((127 / 125000 : ℝ)) * Real.exp (((127 / 125000 : ℝ)) * ((274 : ℝ))) := by
    exact mul_le_mul_of_nonneg_left (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)
  have hqb : ((-1032729946152237980910218456978155108210906186399041822811 / 312500000000000000000000000000000000000000000000000000000000 : ℝ)) * (((1 - ((-1032729946152237980910218456978155108210906186399041822811 / 312500000000000000000000000000000000000000000000000000000000 : ℝ)) * ((274 : ℝ)) / 128) ^ 128)⁻¹) ≤ ((-1032729946152237980910218456978155108210906186399041822811 / 312500000000000000000000000000000000000000000000000000000000 : ℝ)) * Real.exp (((-1032729946152237980910218456978155108210906186399041822811 / 312500000000000000000000000000000000000000000000000000000000 : ℝ)) * ((274 : ℝ))) := by
    exact mul_le_mul_of_nonpos_left (wtw_exp_le_inv_pow32 _ (by norm_num)) (by norm_num)
  have hGP1 : 0 ≤ (127 / 125000 : ℝ) * Real.exp ((127 / 125000 : ℝ) * (274 : ℝ)) + (-1032729946152237980910218456978155108210906186399041822811 / 312500000000000000000000000000000000000000000000000000000000 : ℝ) * Real.exp ((-1032729946152237980910218456978155108210906186399041822811 / 312500000000000000000000000000000000000000000000000000000000 : ℝ) * (274 : ℝ)) := by
    have hnum : (0:ℝ) ≤ ((127 / 125000 : ℝ)) * ((1 + ((127 / 125000 : ℝ)) * ((274 : ℝ)) / 128) ^ 128) + ((-1032729946152237980910218456978155108210906186399041822811 / 312500000000000000000000000000000000000000000000000000000000 : ℝ)) * (((1 - ((-1032729946152237980910218456978155108210906186399041822811 / 312500000000000000000000000000000000000000000000000000000000 : ℝ)) * ((274 : ℝ)) / 128) ^ 128)⁻¹) := by norm_num
    linarith [hyb, hqb, hnum]
  have htan0 : 1.3236 * (969833 / 781250 : ℝ) ≤ Real.exp ((127 / 125000 : ℝ) * (51231643 / 500000 : ℝ)) * (1 + (127 / 125000 : ℝ) * ((495621501 / 4000000 : ℝ) - (51231643 / 500000 : ℝ))) + Real.exp ((-1032729946152237980910218456978155108210906186399041822811 / 312500000000000000000000000000000000000000000000000000000000 : ℝ) * (51231643 / 500000 : ℝ)) * (1 + (-1032729946152237980910218456978155108210906186399041822811 / 312500000000000000000000000000000000000000000000000000000000 : ℝ) * ((495621501 / 4000000 : ℝ) - (51231643 / 500000 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  have htan1 : 1.3236 * (969833 / 781250 : ℝ) ≤ Real.exp ((127 / 125000 : ℝ) * (274 : ℝ)) * (1 + (127 / 125000 : ℝ) * ((495621501 / 4000000 : ℝ) - (274 : ℝ))) + Real.exp ((-1032729946152237980910218456978155108210906186399041822811 / 312500000000000000000000000000000000000000000000000000000000 : ℝ) * (274 : ℝ)) * (1 + (-1032729946152237980910218456978155108210906186399041822811 / 312500000000000000000000000000000000000000000000000000000000 : ℝ) * ((495621501 / 4000000 : ℝ) - (274 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  exact wtw_pair_cell (by linarith [hr]) hY hX ht0 ht2 ht21 hs0 hsq hG0 hGP1 htan0 htan1

/-- Cell `[1.5410, 1.6246]` of the pointwise pair bound. -/
theorem wtw_cell_23 {r t : ℝ} (hr : 0 < r) (hlo : (240787464535925999910376612474075845578454958621591745647 / 156250000000000000000000000000000000000000000000000000000 : ℝ) ≤ r) (hhi : r ≤ (162459787210556897217244542393906673317446599707236193858857 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))
    (ht100 : 100 ≤ t) (hz157 : (157.9 : ℝ) ≤ r * t) :
    1.3236 * √r ≤ Real.exp ((BookE.E r - 0.1598) * t) + Real.exp ((BookE.E r - 0.1065 * r) * t) := by
  have hb : (326309 / 2000000 : ℝ) ≤ BookE.E (240787464535925999910376612474075845578454958621591745647 / 156250000000000000000000000000000000000000000000000000000 : ℝ) :=
    wtw_E_ge_cert (r0 := (240787464535925999910376612474075845578454958621591745647 / 156250000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (229632981 / 125000000 : ℝ)) (sU := (1837063849 / 1000000000 : ℝ)) (x := (64694043 / 100000000 : ℝ)) (uU := (1191021379 / 1000000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (64694043 / 100000000 : ℝ)) / (1 + (64694043 / 100000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (64694043 / 100000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hc : (209001 / 2000000 : ℝ) ≤ BookE.E (162459787210556897217244542393906673317446599707236193858857 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) / (162459787210556897217244542393906673317446599707236193858857 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < (162459787210556897217244542393906673317446599707236193858857 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))]
    exact wtw_E_ge_cert (r0 := (162459787210556897217244542393906673317446599707236193858857 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (953849863 / 500000000 : ℝ)) (sU := (1907699727 / 1000000000 : ℝ)) (x := (3368419 / 5000000 : ℝ)) (uU := (150719621 / 125000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (3368419 / 5000000 : ℝ)) / (1 + (3368419 / 5000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (3368419 / 5000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hEb : (326309 / 2000000 : ℝ) ≤ BookE.E r :=
    le_trans hb (wtw_E_mono (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (240787464535925999910376612474075845578454958621591745647 / 156250000000000000000000000000000000000000000000000000000 : ℝ))) (Set.mem_Ioi.mpr hr) hlo)
  have hEc : (209001 / 2000000 : ℝ) ≤ BookE.E r / r :=
    le_trans hc (BookL1523.lemma_15_23 (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (162459787210556897217244542393906673317446599707236193858857 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))) hhi)
  have hy : (6709 / 2000000 : ℝ) = (326309 / 2000000 : ℝ) - 0.1598 := by norm_num
  have hY : (6709 / 2000000 : ℝ) * t ≤ (BookE.E r - 0.1598) * t := by
    rw [hy]
    exact mul_le_mul_of_nonneg_right (by linarith [hEb]) (by linarith [ht100])
  have hq : (-1973034675848619107273087529902121416616125737641309291936541 / 200000000000000000000000000000000000000000000000000000000000000 : ℝ) = (326309 / 2000000 : ℝ) - 0.1065 * (162459787210556897217244542393906673317446599707236193858857 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hX : (-1973034675848619107273087529902121416616125737641309291936541 / 200000000000000000000000000000000000000000000000000000000000000 : ℝ) * t ≤ (BookE.E r - 0.1065 * r) * t := by
    rw [hq]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith [ht100])
    nlinarith [hEb, hhi]
  have ht0 : (100 : ℝ) ≤ t := by
    have h1 : (157.9 : ℝ) / (162459787210556897217244542393906673317446599707236193858857 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ t := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (162459787210556897217244542393906673317446599707236193858857 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))]
      nlinarith [hz157, hhi, hr, ht100]
    have h2 : (100 : ℝ) ≤ max 100 ((157.9 : ℝ) / (162459787210556897217244542393906673317446599707236193858857 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) := by norm_num
    exact le_trans h2 (max_le ht100 h1)
  have hsq : r ≤ (25491943 / 20000000 : ℝ) ^ 2 := by
    have h : (162459787210556897217244542393906673317446599707236193858857 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (25491943 / 20000000 : ℝ) ^ 2 := by norm_num
    linarith [hhi, h]
  have hs0 : (0:ℝ) ≤ (25491943 / 20000000 : ℝ) := by norm_num
  have ht2 : (100 : ℝ) ≤ (100 : ℝ) := by norm_num
  have ht21 : (100 : ℝ) ≤ (100 : ℝ) := by norm_num
  have hG0 : 1.3236 * (25491943 / 20000000 : ℝ) ≤ Real.exp ((6709 / 2000000 : ℝ) * (100 : ℝ)) + Real.exp ((-1973034675848619107273087529902121416616125737641309291936541 / 200000000000000000000000000000000000000000000000000000000000000 : ℝ) * (100 : ℝ)) := by
    refine le_trans ?_ (add_le_add (wtw_exp_ge_pow32 _ (by norm_num)) (wtw_exp_ge_pow32 _ (by norm_num)))
    norm_num
  have hyb : ((6709 / 2000000 : ℝ)) * ((1 + ((6709 / 2000000 : ℝ)) * ((100 : ℝ)) / 128) ^ 128) ≤ ((6709 / 2000000 : ℝ)) * Real.exp (((6709 / 2000000 : ℝ)) * ((100 : ℝ))) := by
    exact mul_le_mul_of_nonneg_left (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)
  have hqb : ((-1973034675848619107273087529902121416616125737641309291936541 / 200000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (((1 - ((-1973034675848619107273087529902121416616125737641309291936541 / 200000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((100 : ℝ)) / 128) ^ 128)⁻¹) ≤ ((-1973034675848619107273087529902121416616125737641309291936541 / 200000000000000000000000000000000000000000000000000000000000000 : ℝ)) * Real.exp (((-1973034675848619107273087529902121416616125737641309291936541 / 200000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((100 : ℝ))) := by
    exact mul_le_mul_of_nonpos_left (wtw_exp_le_inv_pow32 _ (by norm_num)) (by norm_num)
  have hGP1 : 0 ≤ (6709 / 2000000 : ℝ) * Real.exp ((6709 / 2000000 : ℝ) * (100 : ℝ)) + (-1973034675848619107273087529902121416616125737641309291936541 / 200000000000000000000000000000000000000000000000000000000000000 : ℝ) * Real.exp ((-1973034675848619107273087529902121416616125737641309291936541 / 200000000000000000000000000000000000000000000000000000000000000 : ℝ) * (100 : ℝ)) := by
    have hnum : (0:ℝ) ≤ ((6709 / 2000000 : ℝ)) * ((1 + ((6709 / 2000000 : ℝ)) * ((100 : ℝ)) / 128) ^ 128) + ((-1973034675848619107273087529902121416616125737641309291936541 / 200000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (((1 - ((-1973034675848619107273087529902121416616125737641309291936541 / 200000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((100 : ℝ)) / 128) ^ 128)⁻¹) := by norm_num
    linarith [hyb, hqb, hnum]
  have htan0 : 1.3236 * (25491943 / 20000000 : ℝ) ≤ Real.exp ((6709 / 2000000 : ℝ) * (100 : ℝ)) * (1 + (6709 / 2000000 : ℝ) * ((100 : ℝ) - (100 : ℝ))) + Real.exp ((-1973034675848619107273087529902121416616125737641309291936541 / 200000000000000000000000000000000000000000000000000000000000000 : ℝ) * (100 : ℝ)) * (1 + (-1973034675848619107273087529902121416616125737641309291936541 / 200000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((100 : ℝ) - (100 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  have htan1 : 1.3236 * (25491943 / 20000000 : ℝ) ≤ Real.exp ((6709 / 2000000 : ℝ) * (100 : ℝ)) * (1 + (6709 / 2000000 : ℝ) * ((100 : ℝ) - (100 : ℝ))) + Real.exp ((-1973034675848619107273087529902121416616125737641309291936541 / 200000000000000000000000000000000000000000000000000000000000000 : ℝ) * (100 : ℝ)) * (1 + (-1973034675848619107273087529902121416616125737641309291936541 / 200000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((100 : ℝ) - (100 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  exact wtw_pair_cell (by linarith [hr]) hY hX ht0 ht2 ht21 hs0 hsq hG0 hGP1 htan0 htan1

/-- Cell `[1.6246, 3.8036]` of the pointwise pair bound. -/
theorem wtw_cell_24 {r t : ℝ} (hr : 0 < r) (hlo : (162459787210556897217244542393906673317446599707236193858857 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ r) (hhi : r ≤ (380362390074109528154991859301244071090902460080186068894591 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))
    (ht100 : 100 ≤ t) (hz157 : (157.9 : ℝ) ≤ r * t) :
    1.3236 * √r ≤ Real.exp ((BookE.E r - 0.1598) * t) + Real.exp ((BookE.E r - 0.1065 * r) * t) := by
  have hb : (848857 / 5000000 : ℝ) ≤ BookE.E (162459787210556897217244542393906673317446599707236193858857 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) :=
    wtw_E_ge_cert (r0 := (162459787210556897217244542393906673317446599707236193858857 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (953849863 / 500000000 : ℝ)) (sU := (1907699727 / 1000000000 : ℝ)) (x := (3368419 / 5000000 : ℝ)) (uU := (150719621 / 125000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4 - BookE.P17 ((1 - (3368419 / 5000000 : ℝ)) / (1 + (3368419 / 5000000 : ℝ)))))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by have h := BookE.arctan_ge_of_lt_one (X := (3368419 / 5000000 : ℝ)) (by norm_num) (by norm_num); linarith [h, BookE.pi_lo]) (by norm_num [BookE.P17])
  have hc : (638109 / 10000000 : ℝ) ≤ BookE.E (380362390074109528154991859301244071090902460080186068894591 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) / (380362390074109528154991859301244071090902460080186068894591 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < (380362390074109528154991859301244071090902460080186068894591 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))]
    exact wtw_E_ge_cert (r0 := (380362390074109528154991859301244071090902460080186068894591 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (3932881231 / 1000000000 : ℝ)) (sU := (245805077 / 62500000 : ℝ)) (x := (1 : ℝ)) (uU := (785245283 / 500000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by rw [show ((1 : ℝ) : ℝ) = 1 from by norm_num, Real.arctan_one]; linarith [BookE.pi_lo]) (by norm_num [BookE.P17])
  have hEb : (848857 / 5000000 : ℝ) ≤ BookE.E r :=
    le_trans hb (wtw_E_mono (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (162459787210556897217244542393906673317446599707236193858857 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))) (Set.mem_Ioi.mpr hr) hlo)
  have hEc : (638109 / 10000000 : ℝ) ≤ BookE.E r / r :=
    le_trans hc (BookL1523.lemma_15_23 (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (380362390074109528154991859301244071090902460080186068894591 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))) hhi)
  have hy : (49857 / 5000000 : ℝ) = (848857 / 5000000 : ℝ) - 0.1598 := by norm_num
  have hY : (49857 / 5000000 : ℝ) * t ≤ (BookE.E r - 0.1598) * t := by
    rw [hy]
    exact mul_le_mul_of_nonneg_right (by linarith [hEb]) (by linarith [ht100])
  have hq : (-47062909085785329497013266031164987142362223997079632674547883 / 200000000000000000000000000000000000000000000000000000000000000 : ℝ) = (848857 / 5000000 : ℝ) - 0.1065 * (380362390074109528154991859301244071090902460080186068894591 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hX : (-47062909085785329497013266031164987142362223997079632674547883 / 200000000000000000000000000000000000000000000000000000000000000 : ℝ) * t ≤ (BookE.E r - 0.1065 * r) * t := by
    rw [hq]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith [ht100])
    nlinarith [hEb, hhi]
  have ht0 : (100 : ℝ) ≤ t := by
    have h1 : (157.9 : ℝ) / (380362390074109528154991859301244071090902460080186068894591 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ t := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (380362390074109528154991859301244071090902460080186068894591 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))]
      nlinarith [hz157, hhi, hr, ht100]
    have h2 : (100 : ℝ) ≤ max 100 ((157.9 : ℝ) / (380362390074109528154991859301244071090902460080186068894591 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) := by norm_num
    exact le_trans h2 (max_le ht100 h1)
  have hsq : r ≤ (12189301 / 6250000 : ℝ) ^ 2 := by
    have h : (380362390074109528154991859301244071090902460080186068894591 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (12189301 / 6250000 : ℝ) ^ 2 := by norm_num
    linarith [hhi, h]
  have hs0 : (0:ℝ) ≤ (12189301 / 6250000 : ℝ) := by norm_num
  have ht2 : (100 : ℝ) ≤ (100 : ℝ) := by norm_num
  have ht21 : (100 : ℝ) ≤ (100 : ℝ) := by norm_num
  have hG0 : 1.3236 * (12189301 / 6250000 : ℝ) ≤ Real.exp ((49857 / 5000000 : ℝ) * (100 : ℝ)) + Real.exp ((-47062909085785329497013266031164987142362223997079632674547883 / 200000000000000000000000000000000000000000000000000000000000000 : ℝ) * (100 : ℝ)) := by
    refine le_trans ?_ (add_le_add (wtw_exp_ge_pow32 _ (by norm_num)) (wtw_exp_ge_pow32 _ (by norm_num)))
    norm_num
  have hyb : ((49857 / 5000000 : ℝ)) * ((1 + ((49857 / 5000000 : ℝ)) * ((100 : ℝ)) / 128) ^ 128) ≤ ((49857 / 5000000 : ℝ)) * Real.exp (((49857 / 5000000 : ℝ)) * ((100 : ℝ))) := by
    exact mul_le_mul_of_nonneg_left (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)
  have hqb : ((-47062909085785329497013266031164987142362223997079632674547883 / 200000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (((1 - ((-47062909085785329497013266031164987142362223997079632674547883 / 200000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((100 : ℝ)) / 128) ^ 128)⁻¹) ≤ ((-47062909085785329497013266031164987142362223997079632674547883 / 200000000000000000000000000000000000000000000000000000000000000 : ℝ)) * Real.exp (((-47062909085785329497013266031164987142362223997079632674547883 / 200000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((100 : ℝ))) := by
    exact mul_le_mul_of_nonpos_left (wtw_exp_le_inv_pow32 _ (by norm_num)) (by norm_num)
  have hGP1 : 0 ≤ (49857 / 5000000 : ℝ) * Real.exp ((49857 / 5000000 : ℝ) * (100 : ℝ)) + (-47062909085785329497013266031164987142362223997079632674547883 / 200000000000000000000000000000000000000000000000000000000000000 : ℝ) * Real.exp ((-47062909085785329497013266031164987142362223997079632674547883 / 200000000000000000000000000000000000000000000000000000000000000 : ℝ) * (100 : ℝ)) := by
    have hnum : (0:ℝ) ≤ ((49857 / 5000000 : ℝ)) * ((1 + ((49857 / 5000000 : ℝ)) * ((100 : ℝ)) / 128) ^ 128) + ((-47062909085785329497013266031164987142362223997079632674547883 / 200000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (((1 - ((-47062909085785329497013266031164987142362223997079632674547883 / 200000000000000000000000000000000000000000000000000000000000000 : ℝ)) * ((100 : ℝ)) / 128) ^ 128)⁻¹) := by norm_num
    linarith [hyb, hqb, hnum]
  have htan0 : 1.3236 * (12189301 / 6250000 : ℝ) ≤ Real.exp ((49857 / 5000000 : ℝ) * (100 : ℝ)) * (1 + (49857 / 5000000 : ℝ) * ((100 : ℝ) - (100 : ℝ))) + Real.exp ((-47062909085785329497013266031164987142362223997079632674547883 / 200000000000000000000000000000000000000000000000000000000000000 : ℝ) * (100 : ℝ)) * (1 + (-47062909085785329497013266031164987142362223997079632674547883 / 200000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((100 : ℝ) - (100 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  have htan1 : 1.3236 * (12189301 / 6250000 : ℝ) ≤ Real.exp ((49857 / 5000000 : ℝ) * (100 : ℝ)) * (1 + (49857 / 5000000 : ℝ) * ((100 : ℝ) - (100 : ℝ))) + Real.exp ((-47062909085785329497013266031164987142362223997079632674547883 / 200000000000000000000000000000000000000000000000000000000000000 : ℝ) * (100 : ℝ)) * (1 + (-47062909085785329497013266031164987142362223997079632674547883 / 200000000000000000000000000000000000000000000000000000000000000 : ℝ) * ((100 : ℝ) - (100 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  exact wtw_pair_cell (by linarith [hr]) hY hX ht0 ht2 ht21 hs0 hsq hG0 hGP1 htan0 htan1

/-- Cell `[3.8036, 4.0000]` of the pointwise pair bound. -/
theorem wtw_cell_25 {r t : ℝ} (hr : 0 < r) (hlo : (380362390074109528154991859301244071090902460080186068894591 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ r) (hhi : r ≤ (4 : ℝ))
    (ht100 : 100 ≤ t) (hz157 : (157.9 : ℝ) ≤ r * t) :
    1.3236 * √r ≤ Real.exp ((BookE.E r - 0.1598) * t) + Real.exp ((BookE.E r - 0.1065 * r) * t) := by
  have hb : (242713 / 1000000 : ℝ) ≤ BookE.E (380362390074109528154991859301244071090902460080186068894591 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) :=
    wtw_E_ge_cert (r0 := (380362390074109528154991859301244071090902460080186068894591 / 100000000000000000000000000000000000000000000000000000000000 : ℝ)) (sL := (3932881231 / 1000000000 : ℝ)) (sU := (245805077 / 62500000 : ℝ)) (x := (1 : ℝ)) (uU := (785245283 / 500000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by rw [show ((1 : ℝ) : ℝ) = 1 from by norm_num, Real.arctan_one]; linarith [BookE.pi_lo]) (by norm_num [BookE.P17])
  have hc : (151611 / 2500000 : ℝ) ≤ BookE.E (4 : ℝ) / (4 : ℝ) := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < (4 : ℝ))]
    exact wtw_E_ge_cert (r0 := (4 : ℝ)) (sL := (6596969 / 1600000 : ℝ)) (sU := (2061552813 / 500000000 : ℝ)) (x := (1 : ℝ)) (uU := (1600485181 / 1000000000 : ℝ)) (A := ((3.14159265358979 : ℝ) / 4))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by rw [show ((1 : ℝ) : ℝ) = 1 from by norm_num, Real.arctan_one]; linarith [BookE.pi_lo]) (by norm_num [BookE.P17])
  have hEb : (242713 / 1000000 : ℝ) ≤ BookE.E r :=
    le_trans hb (wtw_E_mono (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (380362390074109528154991859301244071090902460080186068894591 / 100000000000000000000000000000000000000000000000000000000000 : ℝ))) (Set.mem_Ioi.mpr hr) hlo)
  have hEc : (151611 / 2500000 : ℝ) ≤ BookE.E r / r :=
    le_trans hc (BookL1523.lemma_15_23 (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (4 : ℝ))) hhi)
  have hy : (82913 / 1000000 : ℝ) = (242713 / 1000000 : ℝ) - 0.1598 := by norm_num
  have hY : (82913 / 1000000 : ℝ) * t ≤ (BookE.E r - 0.1598) * t := by
    rw [hy]
    exact mul_le_mul_of_nonneg_right (by linarith [hEb]) (by linarith [ht100])
  have hq : (-183287 / 1000000 : ℝ) = (242713 / 1000000 : ℝ) - 0.1065 * (4 : ℝ) := by norm_num
  have hX : (-183287 / 1000000 : ℝ) * t ≤ (BookE.E r - 0.1065 * r) * t := by
    rw [hq]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith [ht100])
    nlinarith [hEb, hhi]
  have ht0 : (100 : ℝ) ≤ t := by
    have h1 : (157.9 : ℝ) / (4 : ℝ) ≤ t := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (4 : ℝ))]
      nlinarith [hz157, hhi, hr, ht100]
    have h2 : (100 : ℝ) ≤ max 100 ((157.9 : ℝ) / (4 : ℝ)) := by norm_num
    exact le_trans h2 (max_le ht100 h1)
  have hsq : r ≤ (200000001 / 100000000 : ℝ) ^ 2 := by
    have h : (4 : ℝ) ≤ (200000001 / 100000000 : ℝ) ^ 2 := by norm_num
    linarith [hhi, h]
  have hs0 : (0:ℝ) ≤ (200000001 / 100000000 : ℝ) := by norm_num
  have ht2 : (100 : ℝ) ≤ (100 : ℝ) := by norm_num
  have ht21 : (100 : ℝ) ≤ (100 : ℝ) := by norm_num
  have hG0 : 1.3236 * (200000001 / 100000000 : ℝ) ≤ Real.exp ((82913 / 1000000 : ℝ) * (100 : ℝ)) + Real.exp ((-183287 / 1000000 : ℝ) * (100 : ℝ)) := by
    refine le_trans ?_ (add_le_add (wtw_exp_ge_pow32 _ (by norm_num)) (wtw_exp_ge_pow32 _ (by norm_num)))
    norm_num
  have hyb : ((82913 / 1000000 : ℝ)) * ((1 + ((82913 / 1000000 : ℝ)) * ((100 : ℝ)) / 128) ^ 128) ≤ ((82913 / 1000000 : ℝ)) * Real.exp (((82913 / 1000000 : ℝ)) * ((100 : ℝ))) := by
    exact mul_le_mul_of_nonneg_left (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)
  have hqb : ((-183287 / 1000000 : ℝ)) * (((1 - ((-183287 / 1000000 : ℝ)) * ((100 : ℝ)) / 128) ^ 128)⁻¹) ≤ ((-183287 / 1000000 : ℝ)) * Real.exp (((-183287 / 1000000 : ℝ)) * ((100 : ℝ))) := by
    exact mul_le_mul_of_nonpos_left (wtw_exp_le_inv_pow32 _ (by norm_num)) (by norm_num)
  have hGP1 : 0 ≤ (82913 / 1000000 : ℝ) * Real.exp ((82913 / 1000000 : ℝ) * (100 : ℝ)) + (-183287 / 1000000 : ℝ) * Real.exp ((-183287 / 1000000 : ℝ) * (100 : ℝ)) := by
    have hnum : (0:ℝ) ≤ ((82913 / 1000000 : ℝ)) * ((1 + ((82913 / 1000000 : ℝ)) * ((100 : ℝ)) / 128) ^ 128) + ((-183287 / 1000000 : ℝ)) * (((1 - ((-183287 / 1000000 : ℝ)) * ((100 : ℝ)) / 128) ^ 128)⁻¹) := by norm_num
    linarith [hyb, hqb, hnum]
  have htan0 : 1.3236 * (200000001 / 100000000 : ℝ) ≤ Real.exp ((82913 / 1000000 : ℝ) * (100 : ℝ)) * (1 + (82913 / 1000000 : ℝ) * ((100 : ℝ) - (100 : ℝ))) + Real.exp ((-183287 / 1000000 : ℝ) * (100 : ℝ)) * (1 + (-183287 / 1000000 : ℝ) * ((100 : ℝ) - (100 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  have htan1 : 1.3236 * (200000001 / 100000000 : ℝ) ≤ Real.exp ((82913 / 1000000 : ℝ) * (100 : ℝ)) * (1 + (82913 / 1000000 : ℝ) * ((100 : ℝ) - (100 : ℝ))) + Real.exp ((-183287 / 1000000 : ℝ) * (100 : ℝ)) * (1 + (-183287 / 1000000 : ℝ) * ((100 : ℝ) - (100 : ℝ))) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_right (wtw_exp_ge_pow32 _ (by norm_num)) (by norm_num)))
    norm_num
  exact wtw_pair_cell (by linarith [hr]) hY hX ht0 ht2 ht21 hs0 hsq hG0 hGP1 htan0 htan1

/-- The pointwise pair bound on the cell range `0.5705 ≤ r ≤ 4`. -/
theorem wtw_cells {r t : ℝ} (hr : 0 < r) (hlo : (0.5705 : ℝ) ≤ r) (hhi : r ≤ 4)
    (ht100 : 100 ≤ t) (hz157 : (157.9 : ℝ) ≤ r * t) :
    1.3236 * √r ≤ Real.exp ((BookE.E r - 0.1598) * t) + Real.exp ((BookE.E r - 0.1065 * r) * t) := by
  rcases le_or_gt r (531387000685131471 / 450359962737049600 : ℝ) with h0 | h0
  · exact wtw_cell_0 hr (by linarith [hlo]) h0 ht100 hz157
  ·
    rcases le_or_gt r (131532939893856710689575041379846400854437047637833642136463 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) with h1 | h1
    · exact wtw_cell_1 hr (le_of_lt h0) h1 ht100 hz157
    ·
      rcases le_or_gt r (135596749644734467111362329277213820071726280278395134080181 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) with h2 | h2
      · exact wtw_cell_2 hr (le_of_lt h1) h2 ht100 hz157
      ·
        rcases le_or_gt r (137840652719700915234162947441760617857771069124459825421351 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) with h3 | h3
        · exact wtw_cell_3 hr (le_of_lt h2) h3 ht100 hz157
        ·
          rcases le_or_gt r (69750721861970085569771033566673481405937474009207358789697 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) with h4 | h4
          · exact wtw_cell_4 hr (le_of_lt h3) h4 ht100 hz157
          ·
            rcases le_or_gt r (70453415823642945423027542420890912183387725454617591267773 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) with h5 | h5
            · exact wtw_cell_5 hr (le_of_lt h4) h5 ht100 hz157
            ·
              rcases le_or_gt r (28422597996959919861298115242703288821291976809321567705781 / 20000000000000000000000000000000000000000000000000000000000 : ℝ) with h6 | h6
              · exact wtw_cell_6 hr (le_of_lt h5) h6 ht100 hz157
              ·
                rcases le_or_gt r (143160465515933435690727935542622154487782906725511969104467 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) with h7 | h7
                · exact wtw_cell_7 hr (le_of_lt h6) h7 ht100 hz157
                ·
                  rcases le_or_gt r (144079892544065822341496814296227117075353383549166215873047 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) with h8 | h8
                  · exact wtw_cell_8 hr (le_of_lt h7) h8 ht100 hz157
                  ·
                    rcases le_or_gt r (144894788261750364689370150449562317044613831664712892098651 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) with h9 | h9
                    · exact wtw_cell_9 hr (le_of_lt h8) h9 ht100 hz157
                    ·
                      rcases le_or_gt r (1456234700174546489490894507066893331800594149270122132059 / 1000000000000000000000000000000000000000000000000000000000 : ℝ) with h10 | h10
                      · exact wtw_cell_10 hr (le_of_lt h9) h10 ht100 hz157
                      ·
                        rcases le_or_gt r (29256079121934345454264749958387510409355394668879394234379 / 20000000000000000000000000000000000000000000000000000000000 : ℝ) with h11 | h11
                        · exact wtw_cell_11 hr (le_of_lt h10) h11 ht100 hz157
                        ·
                          rcases le_or_gt r (73438558359377547377489460945518160782295780157693994636493 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) with h12 | h12
                          · exact wtw_cell_12 hr (le_of_lt h11) h12 ht100 hz157
                          ·
                            rcases le_or_gt r (14742296808982159680257284423660240998910102036701616136479 / 10000000000000000000000000000000000000000000000000000000000 : ℝ) with h13 | h13
                            · exact wtw_cell_13 hr (le_of_lt h12) h13 ht100 hz157
                            ·
                              rcases le_or_gt r (147925573116939896038978415797320180900918459587582250310583 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) with h14 | h14
                              · exact wtw_cell_14 hr (le_of_lt h13) h14 ht100 hz157
                              ·
                                rcases le_or_gt r (148391219848681701385895272381237502333771174940314941137241 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) with h15 | h15
                                · exact wtw_cell_15 hr (le_of_lt h14) h15 ht100 hz157
                                ·
                                  rcases le_or_gt r (29765028842286818171716014711405064517620933703518637785441 / 20000000000000000000000000000000000000000000000000000000000 : ℝ) with h16 | h16
                                  · exact wtw_cell_16 hr (le_of_lt h15) h16 ht100 hz157
                                  ·
                                    rcases le_or_gt r (5969269836374413087271556805903902067791873328916497285981 / 4000000000000000000000000000000000000000000000000000000000 : ℝ) with h17 | h17
                                    · exact wtw_cell_17 hr (le_of_lt h16) h17 ht100 hz157
                                    ·
                                      rcases le_or_gt r (4675461089818547863405881879141375807643584806766497370743 / 3125000000000000000000000000000000000000000000000000000000 : ℝ) with h18 | h18
                                      · exact wtw_cell_18 hr (le_of_lt h17) h18 ht100 hz157
                                      ·
                                        rcases le_or_gt r (74988680492582222012703689907989342104592566288679047550053 / 50000000000000000000000000000000000000000000000000000000000 : ℝ) with h19 | h19
                                        · exact wtw_cell_19 hr (le_of_lt h18) h19 ht100 hz157
                                        ·
                                          rcases le_or_gt r (9394481663202875615074123419095190084640948789987606723431 / 6250000000000000000000000000000000000000000000000000000000 : ℝ) with h20 | h20
                                          · exact wtw_cell_20 hr (le_of_lt h19) h20 ht100 hz157
                                          ·
                                            rcases le_or_gt r (18901566540496904384365455996208866470373332264568393944603 / 12500000000000000000000000000000000000000000000000000000000 : ℝ) with h21 | h21
                                            · exact wtw_cell_21 hr (le_of_lt h20) h21 ht100 hz157
                                            ·
                                              rcases le_or_gt r (240787464535925999910376612474075845578454958621591745647 / 156250000000000000000000000000000000000000000000000000000 : ℝ) with h22 | h22
                                              · exact wtw_cell_22 hr (le_of_lt h21) h22 ht100 hz157
                                              ·
                                                rcases le_or_gt r (162459787210556897217244542393906673317446599707236193858857 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) with h23 | h23
                                                · exact wtw_cell_23 hr (le_of_lt h22) h23 ht100 hz157
                                                ·
                                                  rcases le_or_gt r (380362390074109528154991859301244071090902460080186068894591 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) with h24 | h24
                                                  · exact wtw_cell_24 hr (le_of_lt h23) h24 ht100 hz157
                                                  ·
                                                    exact wtw_cell_25 hr (le_of_lt h24) hhi ht100 hz157


/-- Pointwise pair bound: the book envelope is at most the sum of the two tail
profiles of display 4.34 at every height `t ≥ max (4 π² δ) 100`. -/
theorem wtw_pair_pointwise {δ t : ℝ} (hδ : 0 < δ) (ht100 : 100 ≤ t) (htδ : 4 * π ^ 2 * δ ≤ t) :
    windowBookEnv δ t ≤ Real.exp (-0.1598 * t) + Real.exp (-0.1065 * (t / (π * δ)) ^ 2) := by
  have hpd : 0 < (π * δ) ^ 2 := by positivity
  have ht0 : 0 < t := by linarith
  set r : ℝ := t / (π * δ) ^ 2 with hrdef
  have hr : 0 < r := div_pos ht0 hpd
  have hz : 16 * π ^ 2 ≤ r * t := by
    have h1 : (4 * π ^ 2 * δ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) htδ 2
    have h2 : (4 * π ^ 2 * δ) ^ 2 = 16 * π ^ 2 * (π * δ) ^ 2 := by ring
    rw [h2] at h1
    rw [hrdef]
    have h3 : t / (π * δ) ^ 2 * t = t ^ 2 / (π * δ) ^ 2 := by ring
    rw [h3, le_div_iff₀ hpd]
    exact h1
  have hz157 : (157.9 : ℝ) ≤ r * t := by
    have hpi2 : (3.141592 : ℝ) ^ 2 < π ^ 2 := by nlinarith [pi_gt_d6]
    nlinarith [hz, hpi2]
  have hsq : √t / (2 * π * δ) = √r / 2 := by
    have h4 : √r = √t / (π * δ) := by
      rw [hrdef, Real.sqrt_div ht0.le, sqrt_sq (by positivity : 0 ≤ π * δ)]
    rw [h4]
    ring
  have hrt : (t / (π * δ)) ^ 2 = r * t := by
    rw [hrdef]; ring
  suffices h : (1 + 5.6 / t) * (√(2 * π) * min 1 (√r / 2)) ≤
      Real.exp ((BookE.E r - 0.1598) * t) + Real.exp ((BookE.E r - 0.1065 * r) * t) by
    have e1 : Real.exp ((BookE.E r - 0.1598) * t) * Real.exp (-BookE.E r * t) = Real.exp (-0.1598 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp ((BookE.E r - 0.1065 * r) * t) * Real.exp (-BookE.E r * t) = Real.exp (-0.1065 * (r * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc windowBookEnv δ t
        = ((1 + 5.6 / t) * (√(2 * π) * min 1 (√r / 2))) * Real.exp (-BookE.E r * t) := by
          unfold windowBookEnv
          rw [abs_of_pos hδ, hsq, hrdef]
      _ ≤ (Real.exp ((BookE.E r - 0.1598) * t) + Real.exp ((BookE.E r - 0.1065 * r) * t)) *
          Real.exp (-BookE.E r * t) := mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
      _ = Real.exp (-0.1598 * t) + Real.exp (-0.1065 * (r * t)) := by rw [add_mul, e1, e2]
      _ = Real.exp (-0.1598 * t) + Real.exp (-0.1065 * (t / (π * δ)) ^ 2) := by rw [hrt]
  have hC : (1 + 5.6 / t) * √(2 * π) ≤ 2.64708 := by
    have h1 : 1 + 5.6 / t ≤ 1.056 := by
      have h : 5.6 / t ≤ 0.056 := by
        rw [div_le_iff₀ ht0]; nlinarith
      linarith
    have h2 : √(2 * π) ≤ 2.5067 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      have hpi : π ≤ 3.141593 := le_of_lt pi_lt_d6
      nlinarith
    have h0 : (0:ℝ) ≤ 1 + 5.6 / t := by positivity
    have hs0 : (0:ℝ) ≤ √(2 * π) := by positivity
    nlinarith [mul_nonneg h0 hs0, h1, h2]
  have hmn : 0 ≤ min 1 (√r / 2) := le_min (by norm_num) (by positivity)
  have hmin : (1 + 5.6 / t) * (√(2 * π) * min 1 (√r / 2)) ≤ 2.64708 * min 1 (√r / 2) := by
    have h0 : (0:ℝ) ≤ 1 + 5.6 / t := by positivity
    have hs0 : (0:ℝ) ≤ √(2 * π) := by positivity
    nlinarith [hC, mul_nonneg hs0 hmn]
  rcases le_or_gt r 0.5705 with h | h
  · -- small r
    have h2 : 2.64708 * min 1 (√r / 2) ≤
        Real.exp ((BookE.E r - 0.1598) * t) + Real.exp ((BookE.E r - 0.1065 * r) * t) := by
      have hmin2 : min 1 (√r / 2) = √r / 2 := by
        apply min_eq_right
        rw [div_le_one (by norm_num : (0:ℝ) < 2)]
        have hsq' : √r ≤ 0.7554 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [h]⟩
        linarith
      rw [hmin2]
      have hL : 2.64708 * (√r / 2) ≤ 1 := by
        have hsq' : √r ≤ 0.7554 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [h]⟩
        nlinarith
      have hrate := Decomp503a.saddle_rate_lower r hr
      rw [ite_eq_right (by linarith : ¬ (1.5 : ℝ) ≤ r)] at hrate
      have hX : 0 ≤ (BookE.E r - 0.1065 * r) * t := by nlinarith [hrate, ht100]
      have h1 : (1:ℝ) ≤ Real.exp ((BookE.E r - 0.1065 * r) * t) := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr hX
      have h0 : 0 ≤ Real.exp ((BookE.E r - 0.1598) * t) := Real.exp_nonneg _
      linarith [hL, h1, h0]
    linarith [hmin, h2]
  rcases le_or_gt 4 r with h4 | h4
  · -- big r
    have h2 : 2.64708 * min 1 (√r / 2) ≤
        Real.exp ((BookE.E r - 0.1598) * t) + Real.exp ((BookE.E r - 0.1065 * r) * t) := by
      have hmin2 : min 1 (√r / 2) = 1 := by
        apply min_eq_left
        have hsq' : (2:ℝ) ≤ √r := by
          have h5 := Real.sqrt_le_sqrt h4
          norm_num at h5
          exact h5
        linarith
      rw [hmin2, mul_one]
      have hb4 : (0.24 : ℝ) ≤ BookE.E 4 := by
        exact wtw_E_ge_cert (r0 := (4 : ℝ)) (sL := (6596969 / 1600000 : ℝ)) (sU := (2061552813 / 500000000 : ℝ)) (x := (1 : ℝ)) (uU := (1600485181 / 1000000000 : ℝ)) (A := (314159265358979 / 400000000000000 : ℝ))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by rw [Real.arctan_one]; linarith [BookE.pi_lo]) (by norm_num)
      have hE4 : BookE.E 4 ≤ BookE.E r :=
        wtw_E_mono (Set.mem_Ioi.mpr (by norm_num)) (Set.mem_Ioi.mpr hr) h4
      have hY : (8.02 : ℝ) ≤ (BookE.E r - 0.1598) * t := by nlinarith [hb4, hE4, ht100]
      have h1 : 2.64708 ≤ Real.exp ((BookE.E r - 0.1598) * t) := by
        have h3 : Real.exp (8.02 : ℝ) ≤ Real.exp ((BookE.E r - 0.1598) * t) := Real.exp_le_exp.mpr hY
        have h4 : 2.64708 ≤ Real.exp (8.02 : ℝ) := by
          refine le_trans ?_ (wtw_exp_ge_pow32 8.02 (by norm_num))
          norm_num
        linarith
      have h0 : 0 ≤ Real.exp ((BookE.E r - 0.1065 * r) * t) := Real.exp_nonneg _
      linarith [h1, h0]
    linarith [hmin, h2]
  · -- cells
    have hmin2 : min 1 (√r / 2) = √r / 2 := by
      apply min_eq_right
      rw [div_le_one (by norm_num : (0:ℝ) < 2)]
      have hsq' : √r ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [h4.le]⟩
      linarith
    rw [hmin2] at hmin ⊢
    have hcells := wtw_cells hr (by linarith) h4.le ht100 hz157
    have hcoef : 2.64708 * (√r / 2) ≤ 1.3236 * √r := by
      have h0 : (0:ℝ) ≤ √r := by positivity
      nlinarith
    linarith [hmin, hcoef, hcells]

/-- `exp (-c t) * countDensity q t` is integrable on `Ioi T` for `c > 0`, `T ≥ 100`. -/
theorem wtw_exp_c_mul_density_integrable (q : ℕ) [NeZero q] (c T : ℝ) (hc : 0 < c) (hT : 100 ≤ T) :
    IntegrableOn (fun t => Real.exp (-c * t) * TailIntegral123.countDensity q t) (Set.Ioi T) := by
  have hT0 : 0 < T := by linarith
  have hq : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq1 : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hmeas : Measurable (fun t => Real.exp (-c * t) * TailIntegral123.countDensity q t) := by
    unfold TailIntegral123.countDensity
    fun_prop
  have hg : IntegrableOn (fun t => (2 * (q:ℝ) / c + 1) * Real.exp (-(c / 2) * t)) (Set.Ioi T) :=
    (exp_neg_integrableOn_Ioi T (by positivity : 0 < c / 2)).const_mul _
  refine Integrable.mono' hg hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall ?_)
  intro t ht
  have htT : T < t := ht
  have ht0 : 0 < t := by linarith
  have hdnn : 0 ≤ TailIntegral123.countDensity q t := wtw_countDensity_nonneg q (by linarith)
  have hdle : TailIntegral123.countDensity q t ≤ (q : ℝ) * t + 1 := by
    unfold TailIntegral123.countDensity
    have hlog : Real.log ((q : ℝ) * t / (2 * π)) ≤ (q : ℝ) * t := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < (q : ℝ) * t / (2 * π))
      have h2 : (q : ℝ) * t / (2 * π) ≤ (q : ℝ) * t := by
        apply div_le_self (by positivity)
        linarith [pi_gt_three]
      linarith
    have hlog0 : 0 ≤ Real.log ((q : ℝ) * t / (2 * π)) :=
      Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; nlinarith [pi_lt_four, hq1, ht0])
    have hpi1 : 1 / (2 * π) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [pi_gt_three]
    have h2 : 1 / (4 * t) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have h3 := mul_le_mul_of_nonneg_right hpi1 hlog0
    linarith [h3]
  have hpoly : ((q : ℝ) * t + 1) * Real.exp (-c * t) ≤ (2 * (q : ℝ) / c + 1) * Real.exp (-(c / 2) * t) := by
    have hE0 : (0:ℝ) < Real.exp (-(c / 2) * t) := Real.exp_pos _
    have hct : c * t ≤ 2 * Real.exp (c / 2 * t) := by
      have h := Real.add_one_le_exp (c / 2 * t)
      have h3 : c / 2 * t ≤ Real.exp (c / 2 * t) := by linarith
      have h2 : c * t = 2 * (c / 2 * t) := by ring
      rw [h2]
      nlinarith [h3, Real.exp_nonneg (c / 2 * t)]
    have hkey : c * ((q : ℝ) * t + 1) ≤ (2 * (q : ℝ) + c) * Real.exp (c / 2 * t) := by
      have h1 : c * ((q : ℝ) * t) = (q : ℝ) * (c * t) := by ring
      have hone0 : (1:ℝ) ≤ Real.exp (c / 2 * t) := by
        have h0 : (0:ℝ) ≤ c / 2 * t := by positivity
        have h := Real.add_one_le_exp (c / 2 * t)
        linarith
      have h2 : c ≤ c * Real.exp (c / 2 * t) := by nlinarith [hone0, hc.le]
      nlinarith [hct, h1, h2, mul_nonneg (by positivity : (0:ℝ) ≤ (q:ℝ)) (Real.exp_nonneg (c/2*t))]
    have hprod : Real.exp (c / 2 * t) * Real.exp (-(c / 2) * t) = 1 := by
      rw [← Real.exp_add, show c / 2 * t + -(c / 2) * t = 0 by ring, Real.exp_zero]
    have hR : 2 * (q : ℝ) / c + 1 = (2 * (q : ℝ) + c) / c := by field_simp
    rw [hR, div_mul_eq_mul_div, le_div_iff₀ hc]
    have hsplit : Real.exp (-c * t) = Real.exp (-(c / 2) * t) * Real.exp (-(c / 2) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have hstep : c * ((q : ℝ) * t + 1) * Real.exp (-(c/2)*t) ≤ 2 * (q:ℝ) + c := by
      nlinarith [hkey, hprod, hE0.le]
    nlinarith [hstep, hE0.le]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hdnn)]
  calc Real.exp (-c * t) * TailIntegral123.countDensity q t
      ≤ Real.exp (-c * t) * ((q : ℝ) * t + 1) :=
        mul_le_mul_of_nonneg_left hdle (Real.exp_nonneg _)
    _ = ((q : ℝ) * t + 1) * Real.exp (-c * t) := by ring
    _ ≤ (2 * (q : ℝ) / c + 1) * Real.exp (-(c / 2) * t) := hpoly


/-! ## Helpers for the boundary budget leaf (added 2026-12-07 pass) -/
open Filter


theorem wtw_hasDerivAt_exp_shift {lam T : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    HasDerivAt (fun t : ℝ => -(Real.exp (-lam * (t - T)) / lam))
      (Real.exp (-lam * (t - T))) t := by
  have hid : HasDerivAt (fun t : ℝ => t - T) 1 t := (hasDerivAt_id t).sub_const T
  have h1 : HasDerivAt (fun t : ℝ => -lam * (t - T)) (-lam) t := by
    simpa using hid.const_mul (-lam)
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-lam * (t - T)))
      (Real.exp (-lam * (t - T)) * (-lam)) t := h1.exp
  have h3 : HasDerivAt (fun t : ℝ => Real.exp (-lam * (t - T)) / lam)
      (Real.exp (-lam * (t - T)) * (-lam) / lam) t := h2.div_const lam
  have h4 : HasDerivAt (fun t : ℝ => -(Real.exp (-lam * (t - T)) / lam))
      (-(Real.exp (-lam * (t - T)) * (-lam) / lam)) t := h3.neg
  have h5 : (-(Real.exp (-lam * (t - T)) * (-lam) / lam)) = Real.exp (-lam * (t - T)) := by
    field_simp
  rw [h5] at h4
  exact h4

theorem wtw_tendsto_exp_shift {lam T : ℝ} (hlam : 0 < lam) :
    Tendsto (fun t : ℝ => -(Real.exp (-lam * (t - T)) / lam)) atTop (nhds 0) := by
  have h0 : Tendsto (fun t : ℝ => Real.exp (-lam * t)) atTop (nhds 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 lam hlam
    simpa using h
  have heq : (fun t : ℝ => -(Real.exp (-lam * (t - T)) / lam))
      = fun t : ℝ => -(Real.exp (lam * T) / lam) * Real.exp (-lam * t) := by
    funext t
    rw [show -lam * (t - T) = -lam * t + lam * T by ring, Real.exp_add]
    ring
  rw [heq]
  simpa using h0.const_mul (-(Real.exp (lam * T) / lam))

/-- `∫_T^∞ exp (-lam (t-T)) dt = 1/lam` for `lam > 0`. -/
theorem wtw_integral_Ioi_exp_neg_mul_sub {lam T : ℝ} (hlam : 0 < lam) :
    ∫ t in Set.Ioi T, Real.exp (-lam * (t - T)) = 1 / lam := by
  have hcont : ContinuousWithinAt (fun t : ℝ => -(Real.exp (-lam * (t - T)) / lam))
      (Set.Ici T) T := by
    have : Continuous (fun t : ℝ => -(Real.exp (-lam * (t - T)) / lam)) := by fun_prop
    exact this.continuousWithinAt
  have hpos : ∀ t ∈ Set.Ioi T, (0 : ℝ) ≤ Real.exp (-lam * (t - T)) := fun t _ => (Real.exp_pos _).le
  have h := integral_Ioi_of_hasDerivAt_of_nonneg (a := T)
    (g := fun t : ℝ => -(Real.exp (-lam * (t - T)) / lam))
    (g' := fun t : ℝ => Real.exp (-lam * (t - T))) (l := 0) hcont
    (fun t _ => wtw_hasDerivAt_exp_shift hlam.ne' t) hpos (wtw_tendsto_exp_shift hlam)
  rw [h]
  simp

/-- `∫_T^∞ exp (-lam t) dt = exp (-lam T) / lam` for `lam > 0`. -/
theorem wtw_integral_Ioi_exp_neg_mul {lam T : ℝ} (hlam : 0 < lam) :
    ∫ t in Set.Ioi T, Real.exp (-lam * t) = Real.exp (-lam * T) / lam := by
  have h1 := wtw_integral_Ioi_exp_neg_mul_sub (lam := lam) (T := T) hlam
  have hEq : (fun t : ℝ => Real.exp (-lam * t))
      = fun t : ℝ => Real.exp (-lam * T) * Real.exp (-lam * (t - T)) := by
    funext t
    rw [show -lam * t = -lam * T + -lam * (t - T) by ring, Real.exp_add]
  rw [hEq, integral_const_mul, h1]
  ring

/-- The count density is nondecreasing past height 100. -/
theorem wtw_countDensity_mono {q : ℕ} [NeZero q] {T t : ℝ} (hT : 100 ≤ T) (hTt : T ≤ t) :
    TailIntegral123.countDensity q T ≤ TailIntegral123.countDensity q t := by
  have hT0 : 0 < T := by linarith
  have ht0 : 0 < t := by linarith
  have hq0 : (0:ℝ) < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hlog : Real.log ((q:ℝ) * T / (2*π)) ≤ Real.log ((q:ℝ) * t / (2*π)) :=
    Real.log_le_log (by positivity) (by gcongr)
  have hdiff : Real.log ((q:ℝ)*t/(2*π)) - Real.log ((q:ℝ)*T/(2*π)) = Real.log (t/T) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  have hdiff' : (1/(2*π)) * (Real.log ((q:ℝ)*t/(2*π)) - Real.log ((q:ℝ)*T/(2*π))) = (1/(2*π)) * Real.log (t/T) := by
    rw [hdiff]
  have hloglow : 1 - T / t ≤ Real.log (t / T) := by
    have h2 := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < T / t)
    rw [Real.log_div hT0.ne' ht0.ne'] at h2
    have h3 : Real.log (t / T) = Real.log t - Real.log T := Real.log_div ht0.ne' hT0.ne'
    linarith
  have hineq : (1/(4*T) - 1/(4*t)) ≤ (1/(2*π)) * (1 - T/t) := by
    have h1 : (1:ℝ)/(4*T) - 1/(4*t) = (t - T)/(4*t*T) := by
      rw [div_sub_div (1:ℝ) (1:ℝ) (by positivity : (4:ℝ)*T ≠ 0) (by positivity : (4:ℝ)*t ≠ 0)]
      rw [div_eq_div_iff (by positivity) (by positivity)]
      ring
    have h2 : (1/(2*π)) * (1 - T/t) = (t - T)/(2*π*t) := by
      rw [show (1:ℝ) - T/t = (t-T)/t by rw [sub_div' ht0.ne', one_mul]]
      ring
    rw [h1, h2, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsub : 0 ≤ t - T := sub_nonneg.mpr hTt
    have h3 : 2 * π * t ≤ 4 * t * T := by
      have h4 : (π:ℝ) ≤ 2 * T := by linarith [pi_lt_four, hT0]
      nlinarith [pi_pos, ht0, h4]
    nlinarith [hsub, h3, pi_pos, ht0]
  have h4 : (1/(2*π)) * (1 - T/t) ≤ (1/(2*π)) * Real.log (t/T) :=
    mul_le_mul_of_nonneg_left hloglow (by positivity)
  unfold TailIntegral123.countDensity
  linarith [hdiff', hineq, h4]

/-- The log lower bound of TailIntegral123 (transplanted; private there). -/
theorem wtw_log_qt_lower (q : ℕ) [NeZero q] (T : ℝ) (hT : 100 ≤ T) :
    (2.7672 : ℝ) ≤ log ((q : ℝ) * T / (2 * π)) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    have := NeZero.pos q
    exact_mod_cast this
  have hT0 : 0 < T := by linarith
  have hpos100 : (0 : ℝ) < 100 / (2 * π) := by positivity
  have hmono : 100 / (2 * π) ≤ (q : ℝ) * T / (2 * π) := by
    apply div_le_div_of_nonneg_right ?_ (by positivity : (0 : ℝ) ≤ 2 * π)
    nlinarith
  have hle := Real.log_le_log hpos100 hmono
  have e1 : (100 : ℝ) / (2 * π) = 16 * (25 / (8 * π)) := by
    ring
  have h16 : (0 : ℝ) < 16 := by norm_num
  have h25 : (0 : ℝ) < 25 / (8 * π) := by positivity
  have l1 : Real.log ((100 : ℝ) / (2 * π)) = Real.log 16 + Real.log (25 / (8 * π)) := by
    rw [e1, Real.log_mul h16.ne' h25.ne']
  have l16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have l25 : Real.log ((25 : ℝ) / (8 * π)) = -Real.log (8 * π / 25) := by
    rw [show (25 : ℝ) / (8 * π) = (8 * π / 25)⁻¹ by ring]
    exact Real.log_inv _
  have h8pi : (0 : ℝ) < 8 * π / 25 := by positivity
  have h8pile : Real.log (8 * π / 25) ≤ 8 * π / 25 - 1 := Real.log_le_sub_one_of_pos h8pi
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hpi : π ≤ (3.141593 : ℝ) := le_of_lt Real.pi_lt_d6
  have hconst : (2.7672 : ℝ) ≤ 4 * 0.6931471803 + 1 - 8 * (3.141593 : ℝ) / 25 := by
    norm_num
  linarith

/-- `log (2π) ≤ 1.838`. -/
theorem wtw_log_two_pi_le : Real.log (2 * π) ≤ 1.838 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 10)
  norm_num [Finset.sum_range_succ]
  linarith [Real.pi_lt_d6]

/-- The book error is at most `9.38` times the count density from height 100 on. -/
theorem wtw_bookError_le (q : ℕ) [NeZero q] (T : ℝ) (hT : 100 ≤ T) :
    ZeroCount1623.bookError q T ≤ 9.38 * TailIntegral123.countDensity q T := by
  have hT0 : 0 < T := by linarith
  have hq : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hL := wtw_log_qt_lower q T hT
  have hlp := wtw_log_two_pi_le
  have hpi : (2 * π : ℝ) ≤ 6.2832 := by linarith [Real.pi_lt_d6]
  unfold ZeroCount1623.bookError TailIntegral123.countDensity
  have hM : Real.log ((q:ℝ) * T) = Real.log ((q:ℝ) * T / (2*π)) + Real.log (2*π) := by
    rw [← Real.log_mul (by positivity) (by positivity),
      div_mul_cancel₀ _ (by positivity : (2*π:ℝ) ≠ 0)]
  rw [hM]
  have h12 : (1:ℝ)/6.2832 ≤ 1/(2*π) := one_div_le_one_div_of_le (by positivity) hpi
  have hL0 : (0:ℝ) ≤ Real.log ((q:ℝ) * T / (2*π)) := le_trans (by norm_num) hL
  have hstep : (1/6.2832) * Real.log ((q:ℝ)*T/(2*π)) ≤ (1/(2*π)) * Real.log ((q:ℝ)*T/(2*π)) :=
    mul_le_mul_of_nonneg_right h12 hL0
  have hTB : (0:ℝ) ≤ 1/(4*T) := by positivity
  have hA : 9.38 * ((1/6.2832) * Real.log ((q:ℝ)*T/(2*π)))
      ≤ 9.38 * ((1/(2*π)) * Real.log ((q:ℝ)*T/(2*π)) + 1/(4*T)) :=
    mul_le_mul_of_nonneg_left (by linarith [hstep, hTB]) (by norm_num)
  have hB : (0.15:ℝ) * (Real.log ((q:ℝ)*T/(2*π)) + Real.log (2*π)) + 3.389
      ≤ 9.38 * ((1/6.2832) * Real.log ((q:ℝ)*T/(2*π))) := by
    linarith [hL, hlp]
  linarith [hA, hB]

/-- `exp x ≤ (1-x)⁻¹` for `x < 1`. -/
theorem wtw_exp_le_inv (x : ℝ) (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  rcases le_or_gt 0 x with h | h
  · simpa only [one_div] using exp_bound_div_one_sub_of_interval h hx
  · have h1 : Real.exp x = (Real.exp (-x))⁻¹ := by rw [Real.exp_neg, inv_inv]
    rw [h1, show (1 - x : ℝ) = 1 + (-x) by ring]
    exact (inv_le_inv₀ (Real.exp_pos (-x)) (by linarith : (0:ℝ) < 1 + (-x))).mpr
      (by linarith [Real.add_one_le_exp (-x)])


/-- LEAF. Class MEDIUM. Design queue 20261205T0803Z, Q7 re-cut of `tail_window_pair_budget_le`.
P0014 page 41, display 4.34 with Helfgott Part IV, Lemma 16.14, display 16.34: for every height
t at least T the book envelope `windowBookEnv δ t` is at most exp of -0.1598 t plus exp of
-0.1065 times t over pi delta squared, the two profiles of display 4.34; integrating against the
nonnegative density of display 4.35 gives this bound. A float scan of the pointwise ratio over
delta from 10^-4 to 10^5 and t from T to 10^4 T found its largest value 0.914, at delta near 2.85
and t near 112.5, so the leaf is true with room. -/
theorem tail_window_pair_budget_integral_le (q : ℕ) [NeZero q] (δ T : ℝ)
    (hδ : 0 < δ) (hT : max (4 * π ^ 2 * δ) 100 ≤ T) :
    (∫ t in Set.Ioi T, windowBookEnv δ t * TailIntegral123.countDensity q t) ≤
      TailIntegral123.expTailIntegral q T + TailIntegral123.gaussianTailIntegral q δ T := by

  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hTδ : 4 * π ^ 2 * δ ≤ T := (le_max_left _ _).trans hT
  have hd : δ ≠ 0 := ne_of_gt hδ
  have hcond : max (4 * π * |δ|) 40 ≤ T := by
    rw [abs_of_pos hδ]
    refine max_le ?_ (by linarith)
    have hpi : (4:ℝ) * π ≤ 4 * π ^ 2 := by nlinarith [pi_gt_three]
    exact (mul_le_mul_of_nonneg_right hpi hδ.le).trans ((le_max_left _ _).trans hT)
  have hLHS : IntegrableOn (fun t => windowBookEnv δ t * TailIntegral123.countDensity q t)
      (Set.Ioi T) := windowBookEnv_integrable_S16 q δ T hd hcond
  have hpt : ∀ t ∈ Set.Ioi T, windowBookEnv δ t * TailIntegral123.countDensity q t ≤
      (Real.exp (-0.1598 * t) + Real.exp (-0.1065 * (t / (π * δ)) ^ 2)) *
        TailIntegral123.countDensity q t := by
    intro t ht
    have htT : T < t := ht
    exact mul_le_mul_of_nonneg_right
      (wtw_pair_pointwise hδ (by linarith) (by linarith)) (wtw_countDensity_nonneg q (by linarith))
  have he1 : IntegrableOn (fun t => Real.exp (-0.1598 * t) * TailIntegral123.countDensity q t)
      (Set.Ioi T) := wtw_exp_c_mul_density_integrable q 0.1598 T (by norm_num) hT100
  have he2 : IntegrableOn (fun t => Real.exp (-0.1065 * (t / (π * δ)) ^ 2) * TailIntegral123.countDensity q t)
      (Set.Ioi T) := by
    have hbound : ∀ᵐ t ∂(volume.restrict (Set.Ioi T)),
        ‖Real.exp (-0.1065 * (t / (π * δ)) ^ 2) * TailIntegral123.countDensity q t‖ ≤
        Real.exp (-(0.426 / δ) * t) * TailIntegral123.countDensity q t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htT : T < t := ht
      have ht0 : 0 < t := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (wtw_countDensity_nonneg q (by linarith [hT100])))]
      refine mul_le_mul_of_nonneg_right ?_ (wtw_countDensity_nonneg q (by linarith [hT100]))
      apply Real.exp_le_exp.mpr
      have h10 : 4 * π ^ 2 * δ ≤ t := le_trans hTδ (by linarith)
      have h8 : (0.426 : ℝ) / δ * t ≤ 0.1065 * (t / (π * δ)) ^ 2 := by
        have h9 : (0.426 : ℝ) = 4 * 0.1065 := by norm_num
        have hpd2 : 0 < (π * δ) ^ 2 := by positivity
        rw [h9, div_pow, ← mul_div_assoc, le_div_iff₀ hpd2]
        have h11 : (4 * 0.1065 / δ) * t * (π * δ) ^ 2 = 0.1065 * t * (4 * π ^ 2 * δ) := by
          field_simp
        rw [h11]
        nlinarith [h10, ht0.le, mul_nonneg (by norm_num : (0:ℝ) ≤ 0.1065) ht0.le]
      linarith [h8]
    have hmeas2 : AEStronglyMeasurable
        (fun t => Real.exp (-0.1065 * (t / (π * δ)) ^ 2) * TailIntegral123.countDensity q t)
        (volume.restrict (Set.Ioi T)) := by
      apply Measurable.aestronglyMeasurable
      unfold TailIntegral123.countDensity
      fun_prop
    exact Integrable.mono' (wtw_exp_c_mul_density_integrable q (0.426 / δ) T (by positivity) hT100)
      hmeas2 hbound
  have hRHS : IntegrableOn (fun t => (Real.exp (-0.1598 * t) + Real.exp (-0.1065 * (t / (π * δ)) ^ 2)) *
      TailIntegral123.countDensity q t) (Set.Ioi T) := by
    have hEq : (fun t => (Real.exp (-0.1598 * t) + Real.exp (-0.1065 * (t / (π * δ)) ^ 2)) *
        TailIntegral123.countDensity q t)
        = (fun t => Real.exp (-0.1598 * t) * TailIntegral123.countDensity q t +
          Real.exp (-0.1065 * (t / (π * δ)) ^ 2) * TailIntegral123.countDensity q t) := by
      funext t; ring
    rw [hEq]
    exact he1.add he2
  have hnn : ((0 : ℝ → ℝ)) ≤ᵐ[volume.restrict (Set.Ioi T)]
      (fun t => windowBookEnv δ t * TailIntegral123.countDensity q t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htT : T < t := ht
    exact mul_nonneg (wtw_windowBookEnv_nonneg δ t (by linarith)) (wtw_countDensity_nonneg q (by linarith))
  have hle := integral_mono_of_nonneg (μ := volume.restrict (Set.Ioi T)) hnn hRHS
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hpt t ht)
  calc (∫ t in Set.Ioi T, windowBookEnv δ t * TailIntegral123.countDensity q t)
      ≤ ∫ t in Set.Ioi T, (Real.exp (-0.1598 * t) + Real.exp (-0.1065 * (t / (π * δ)) ^ 2)) *
          TailIntegral123.countDensity q t := hle
    _ = (∫ t in Set.Ioi T, Real.exp (-0.1598 * t) * TailIntegral123.countDensity q t) +
        (∫ t in Set.Ioi T, Real.exp (-0.1065 * (t / (π * δ)) ^ 2) * TailIntegral123.countDensity q t) := by
        have hEq : (fun t => (Real.exp (-0.1598 * t) + Real.exp (-0.1065 * (t / (π * δ)) ^ 2)) *
            TailIntegral123.countDensity q t)
            = (fun t => Real.exp (-0.1598 * t) * TailIntegral123.countDensity q t +
              Real.exp (-0.1065 * (t / (π * δ)) ^ 2) * TailIntegral123.countDensity q t) := by
          funext t; ring
        rw [hEq, integral_add he1 he2]
    _ = TailIntegral123.expTailIntegral q T + TailIntegral123.gaussianTailIntegral q δ T := by
        simp only [TailIntegral123.expTailIntegral, TailIntegral123.gaussianTailIntegral]
        rw [if_neg hd, abs_of_pos hδ]


set_option maxHeartbeats 800000 in
/-- LEAF. Class MEDIUM. Design queue 20261205T0803Z, Q7 re-cut of `tail_window_pair_budget_le`.
The boundary term of the one sided partial summation of Helfgott Part IV, Lemma 16.9, page 431,
with the error g of display 16.21: twice the envelope at T times `bookError q T` is at most six
times the two tail integrals of displays 4.36 and 4.40. A float scan found the ratio at most
4.12, at q = 1, delta near 2.92 and T = 4 pi^2 delta; the worst case is q = 1, where the
constant 3.389 of g dominates. -/
theorem tail_window_pair_budget_boundary_le (q : ℕ) [NeZero q] (δ T : ℝ)
    (hδ : 0 < δ) (hT : max (4 * π ^ 2 * δ) 100 ≤ T) :
    2 * windowBookEnv δ T * ZeroCount1623.bookError q T ≤
      6 * (TailIntegral123.expTailIntegral q T +
        TailIntegral123.gaussianTailIntegral q δ T) := by

  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hTδ : 4 * π ^ 2 * δ ≤ T := (le_max_left _ _).trans hT
  have hd : δ ≠ 0 := ne_of_gt hδ
  have hT0 : 0 < T := by linarith
  have hpd : 0 < (π * δ) ^ 2 := by positivity
  set r : ℝ := T / (π * δ) ^ 2 with hrdef
  have hr : 0 < r := div_pos hT0 hpd
  have hz : 16 * π ^ 2 ≤ r * T := by
    have h1 : (4 * π ^ 2 * δ) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hTδ 2
    have h2 : (4 * π ^ 2 * δ) ^ 2 = 16 * π ^ 2 * (π * δ) ^ 2 := by ring
    rw [h2] at h1
    rw [hrdef]
    have h3 : T / (π * δ) ^ 2 * T = T ^ 2 / (π * δ) ^ 2 := by ring
    rw [h3, le_div_iff₀ hpd]
    exact h1
  have hrt : (T / (π * δ)) ^ 2 = r * T := by rw [hrdef]; ring
  set A : ℝ := Real.exp (-0.1598 * T) with hAdef
  set B : ℝ := Real.exp (-0.1065 * r * T) with hBdef
  have hA : 0 < A := Real.exp_pos _
  have hB : 0 < B := Real.exp_pos _
  have hP : windowBookEnv δ T ≤ A + B := by
    have h := wtw_pair_pointwise hδ hT100 hTδ
    rw [hrt, ← mul_assoc] at h
    rw [hAdef, hBdef]
    exact h
  set D : ℝ := TailIntegral123.countDensity q T with hDdef
  have hDn : 0 ≤ D := wtw_countDensity_nonneg q hT100
  set BE : ℝ := ZeroCount1623.bookError q T with hBEdef
  have hBEn : 0 ≤ BE := by
    show 0 ≤ ZeroCount1623.bookError q T
    unfold ZeroCount1623.bookError
    have hq : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    have hlog : 0 ≤ Real.log ((q : ℝ) * T) := Real.log_nonneg (by nlinarith [hq, hT0])
    linarith
  have hBEle : BE ≤ 9.38 * D := wtw_bookError_le q T hT100
  have hExp : D * (A / 0.1598) ≤ TailIntegral123.expTailIntegral q T := by
    have hI : ∫ t in Set.Ioi T, Real.exp (-0.1598 * t) = A / 0.1598 := by
      rw [hAdef]; exact wtw_integral_Ioi_exp_neg_mul (by norm_num)
    have hint : IntegrableOn (fun t => Real.exp (-0.1598 * t) * TailIntegral123.countDensity q t)
        (Set.Ioi T) := wtw_exp_c_mul_density_integrable q 0.1598 T (by norm_num) hT100
    have hnn : ((0 : ℝ → ℝ)) ≤ᵐ[volume.restrict (Set.Ioi T)]
        (fun t => D * Real.exp (-0.1598 * t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg hDn (Real.exp_nonneg _)
    have hle : (fun t => D * Real.exp (-0.1598 * t)) ≤ᵐ[volume.restrict (Set.Ioi T)]
        (fun t => Real.exp (-0.1598 * t) * TailIntegral123.countDensity q t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htT : T < t := ht
      have hDle : D ≤ TailIntegral123.countDensity q t := wtw_countDensity_mono hT100 (by linarith)
      show D * Real.exp (-0.1598 * t) ≤ Real.exp (-0.1598 * t) * TailIntegral123.countDensity q t
      rw [mul_comm D (Real.exp (-0.1598 * t))]
      exact mul_le_mul_of_nonneg_left hDle (Real.exp_nonneg _)
    have hmono := integral_mono_of_nonneg (μ := volume.restrict (Set.Ioi T)) hnn hint hle
    calc D * (A / 0.1598) = D * ∫ t in Set.Ioi T, Real.exp (-0.1598 * t) := by rw [hI]
      _ = ∫ t in Set.Ioi T, D * Real.exp (-0.1598 * t) := (integral_const_mul _ _).symm
      _ ≤ ∫ t in Set.Ioi T, Real.exp (-0.1598 * t) * TailIntegral123.countDensity q t := hmono
      _ = TailIntegral123.expTailIntegral q T := rfl
  have hGauss : D * ((53/54) * B / (0.213 * r + 2 / T)) ≤ TailIntegral123.gaussianTailIntegral q δ T := by
    rw [TailIntegral123.gaussianTailIntegral, if_neg hd, abs_of_pos hδ]
    set a : ℝ := 0.1065 / (π * δ) ^ 2 with hadef
    have hexp_eq : ∀ t : ℝ, Real.exp (-0.1065 * (t / (π * δ)) ^ 2) = Real.exp (-(a * t ^ 2)) := by
      intro t
      rw [hadef]
      ring
    rw [show (fun t : ℝ => Real.exp (-0.1065 * (t / (π * δ)) ^ 2) * TailIntegral123.countDensity q t)
        = (fun t : ℝ => Real.exp (-(a * t ^ 2)) * TailIntegral123.countDensity q t) from
      funext fun t => by rw [hexp_eq t]]
    have ha : 0 < a := by rw [hadef]; positivity
    have haT : a * T = 0.1065 * r := by rw [hadef, hrdef]; ring
    have haT2 : a * T ^ 2 = 0.1065 * r * T := by rw [pow_two, ← mul_assoc, haT]
    have hB2 : B = Real.exp (-(a * T ^ 2)) := by
      rw [hBdef, haT2, show -(0.1065 * r * T) = -0.1065 * r * T by ring]
    have haT2low : 16.8 ≤ a * T ^ 2 := by
      rw [haT2]
      have hpi2 : (3.141592 : ℝ) ^ 2 < π ^ 2 := by nlinarith [pi_gt_d6, pi_pos]
      have hc1 : (16.8 : ℝ) ≤ 0.1065 * 16 * (3.141592 : ℝ) ^ 2 := by norm_num
      have hc2 : 0.1065 * 16 * (3.141592 : ℝ) ^ 2 ≤ 0.1065 * 16 * π ^ 2 :=
        mul_le_mul_of_nonneg_left hpi2.le (by norm_num : (0:ℝ) ≤ 0.1065 * 16)
      have hc3 : 0.1065 * (16 * π ^ 2) ≤ 0.1065 * (r * T) := mul_le_mul_of_nonneg_left hz (by norm_num)
      linarith [hc1, hc2, hc3]
    set u : ℝ := 2 / (a * T) with hudef
    have hu : 0 < u := by rw [hudef]; exact div_pos (by norm_num) (mul_pos ha hT0)
    set c : ℝ := 2 * a * T + 2 / T with hcdef
    have hc : 0 < c := by
      rw [hcdef]
      exact add_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) ha) hT0) (div_pos (by norm_num) hT0)
    have hc_eq : c = 0.213 * r + 2 / T := by
      rw [hcdef]
      linarith [haT]
    have hexpcu : Real.exp (-(c * u)) ≤ 1 / 54 := by
      have h1 : (54 : ℝ) ≤ Real.exp 4 := by
        have h2 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        exact le_trans (by norm_num : (54:ℝ) ≤ (2.7182818283:ℝ) ^ 4)
          (pow_le_pow_left₀ (by norm_num) (le_of_lt exp_one_gt_d9) 4)
      have hAT : a * T ≠ 0 := mul_ne_zero ha.ne' hT0.ne'
      have hAT2 : a * T ^ 2 ≠ 0 := mul_ne_zero ha.ne' (pow_ne_zero 2 hT0.ne')
      have hcu1 : (2 * a * T + 2 / T) * (2 / (a * T)) = 4 + 4 / (a * T ^ 2) := by
        field_simp [hAT, hAT2, hT0.ne']
        ring
      have h4 : -(c * u) ≤ -4 := by
        rw [hcdef, hudef]
        have h4p : (0:ℝ) ≤ 4 / (a * T ^ 2) :=
          div_nonneg (by norm_num) (mul_pos ha (pow_pos hT0 2)).le
        linarith [hcu1, h4p]
      have h6 : Real.exp (-4) ≤ 1 / 54 := by
        rw [Real.exp_neg, one_div]
        exact (inv_le_inv₀ (Real.exp_pos 4) (by norm_num)).mpr h1
      exact (Real.exp_le_exp.mpr h4).trans h6
    have hpt : ∀ t ∈ Set.Ioc T (T + u), B * Real.exp (-c * (t - T)) ≤ Real.exp (-(a * t ^ 2)) := by
      intro t ht
      have hd1 : 0 < t - T := by linarith [ht.1]
      have hd2 : t - T ≤ u := by linarith [ht.2]
      have key : a * t ^ 2 - a * T ^ 2 ≤ c * (t - T) := by
        have h1 : a * t ^ 2 - a * T ^ 2 = a * (t - T) * (t + T) := by ring
        rw [h1, hcdef]
        have h2 : t + T ≤ 2 * T + u := by linarith [hd2]
        have hau : a * u = 2 / T := by
          rw [hudef, ← mul_div_assoc]
          exact mul_div_mul_left 2 T ha.ne'
        have h3 : a * (t - T) * (2 * T + u) = (2 * a * T + 2 / T) * (t - T) := by
          calc a * (t - T) * (2 * T + u) = (a * (2 * T + u)) * (t - T) := by ring
            _ = (2 * a * T + a * u) * (t - T) := by ring
            _ = (2 * a * T + 2 / T) * (t - T) := by rw [hau]
        have h4 : a * (t - T) * (t + T) ≤ a * (t - T) * (2 * T + u) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg ha.le hd1.le)
        rw [← h3]; exact h4
      calc B * Real.exp (-c * (t - T))
          = Real.exp (-(a * T ^ 2)) * Real.exp (-c * (t - T)) := by rw [hB2]
        _ = Real.exp (-(a * T ^ 2) - c * (t - T)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(a * t ^ 2)) := Real.exp_le_exp.mpr (by linarith [key])
    have hintg : IntegrableOn (fun t => Real.exp (-(a * t ^ 2))) (Set.Ioi T) := by
      have hbound : ∀ᵐ t ∂(volume.restrict (Set.Ioi T)),
          ‖Real.exp (-(a * t ^ 2))‖ ≤ Real.exp (-(0.426 / δ) * t) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have htT : T < t := ht
        have ht0 : 0 < t := by linarith
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        apply Real.exp_le_exp.mpr
        have h10 : 4 * π ^ 2 * δ ≤ t := le_trans hTδ (by linarith)
        have h8 : (0.426 : ℝ) / δ * t ≤ a * t ^ 2 := by
          rw [hadef]
          have h9 : (0.426 : ℝ) = 4 * 0.1065 := by norm_num
          rw [h9, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hδ hpd]
          have hstep : (4 * π ^ 2 * δ) * (0.1065 * δ * t) ≤ t * (0.1065 * δ * t) :=
            mul_le_mul_of_nonneg_right h10 (by positivity)
          linarith [hstep]
        linarith [h8]
      have hmeasg : AEStronglyMeasurable (fun t => Real.exp (-(a * t ^ 2))) (volume.restrict (Set.Ioi T)) := by
        apply Measurable.aestronglyMeasurable
        fun_prop
      exact Integrable.mono' (exp_neg_integrableOn_Ioi T (div_pos (by norm_num : (0:ℝ) < 0.426) hδ))
        hmeasg hbound
    have hnn_g : ((0 : ℝ → ℝ)) ≤ᵐ[volume.restrict (Set.Ioi T)] (fun t => Real.exp (-(a * t ^ 2))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact Real.exp_nonneg _
    have hsub : ∫ t in Set.Ioc T (T + u), Real.exp (-(a * t ^ 2)) ≤ ∫ t in Set.Ioi T, Real.exp (-(a * t ^ 2)) :=
      setIntegral_mono_set hintg hnn_g (Set.Ioc_subset_Ioi_self.eventuallyLE)
    have hleT : T ≤ T + u := by linarith [hu]
    have hintB : IntervalIntegrable (fun t => B * Real.exp (-c * (t - T))) volume T (T + u) := by
      apply ContinuousOn.intervalIntegrable; fun_prop
    have hintg2 : IntervalIntegrable (fun t => Real.exp (-(a * t ^ 2))) volume T (T + u) := by
      apply ContinuousOn.intervalIntegrable; fun_prop
    have hFTC : ∫ t in T..(T + u), B * Real.exp (-c * (t - T)) = B * (1 - Real.exp (-(c * u))) / c := by
      have hderiv : ∀ t ∈ Set.uIcc T (T + u),
          HasDerivAt (fun s : ℝ => -(B * Real.exp (-c * (s - T)) / c)) (B * Real.exp (-c * (t - T))) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ => -c * (s - T)) (-c) t := by
          simpa using ((hasDerivAt_id t).sub_const T).const_mul (-c)
        have h2 : HasDerivAt (fun s : ℝ => Real.exp (-c * (s - T)))
            (Real.exp (-c * (t - T)) * (-c)) t := h1.exp
        have h3 : HasDerivAt (fun s : ℝ => B * Real.exp (-c * (s - T)) / c)
            (B * (Real.exp (-c * (t - T)) * (-c)) / c) t := (h2.const_mul B).div_const c
        have h4 : HasDerivAt (fun s : ℝ => -(B * Real.exp (-c * (s - T)) / c))
            (-(B * (Real.exp (-c * (t - T)) * (-c)) / c)) t := h3.neg
        have h5 : -(B * (Real.exp (-c * (t - T)) * (-c)) / c) = B * Real.exp (-c * (t - T)) := by
          field_simp [hc.ne']
        rw [h5] at h4
        exact h4
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintB]
      have he1 : -c * (T + u - T) = -c * u := by ring
      have he0 : -c * (T - T) = 0 := by ring
      rw [he1, he0, Real.exp_zero, mul_one]
      ring
    have hwin : B * (1 - Real.exp (-(c * u))) / c ≤ ∫ t in T..(T + u), Real.exp (-(a * t ^ 2)) := by
      rw [← hFTC]
      refine intervalIntegral.integral_mono_on hleT hintB hintg2 (fun t ht => ?_)
      rcases ht with ⟨ht1, ht2⟩
      by_cases hTeq : t = T
      · rw [hTeq]
        have h0 : -c * (T - T) = 0 := by ring
        rw [h0, Real.exp_zero, mul_one, hB2]
      · exact hpt t ⟨lt_of_le_of_ne ht1 (Ne.symm hTeq), ht2⟩
    have hwin2 : B * (53/54) / c ≤ ∫ t in Set.Ioi T, Real.exp (-(a * t ^ 2)) := by
      have h53 : (53/54 : ℝ) ≤ 1 - Real.exp (-(c * u)) := by linarith [hexpcu]
      calc B * (53/54) / c ≤ B * (1 - Real.exp (-(c * u))) / c :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h53 hB.le) hc.le
        _ = ∫ t in T..(T + u), B * Real.exp (-c * (t - T)) := hFTC.symm
        _ ≤ ∫ t in T..(T + u), Real.exp (-(a * t ^ 2)) := by rw [hFTC]; exact hwin
        _ = ∫ t in Set.Ioc T (T + u), Real.exp (-(a * t ^ 2)) := intervalIntegral.integral_of_le hleT
        _ ≤ ∫ t in Set.Ioi T, Real.exp (-(a * t ^ 2)) := hsub
    have hintD : IntegrableOn (fun t => Real.exp (-(a * t ^ 2)) * TailIntegral123.countDensity q t) (Set.Ioi T) := by
      have hbound : ∀ᵐ t ∂(volume.restrict (Set.Ioi T)),
          ‖Real.exp (-(a * t ^ 2)) * TailIntegral123.countDensity q t‖
            ≤ Real.exp (-(0.426 / δ) * t) * TailIntegral123.countDensity q t := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have htT : T < t := ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _),
          abs_of_nonneg (wtw_countDensity_nonneg q (by linarith))]
        refine mul_le_mul_of_nonneg_right ?_ (wtw_countDensity_nonneg q (by linarith))
        apply Real.exp_le_exp.mpr
        have ht0 : 0 < t := by linarith
        have h10 : 4 * π ^ 2 * δ ≤ t := le_trans hTδ (by linarith)
        have h8 : (0.426 : ℝ) / δ * t ≤ a * t ^ 2 := by
          rw [hadef]
          have h9 : (0.426 : ℝ) = 4 * 0.1065 := by norm_num
          rw [h9, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hδ hpd]
          have hstep : (4 * π ^ 2 * δ) * (0.1065 * δ * t) ≤ t * (0.1065 * δ * t) :=
            mul_le_mul_of_nonneg_right h10 (by positivity)
          linarith [hstep]
        linarith [h8]
      have hmeasD : AEStronglyMeasurable
          (fun t => Real.exp (-(a * t ^ 2)) * TailIntegral123.countDensity q t) (volume.restrict (Set.Ioi T)) := by
        apply Measurable.aestronglyMeasurable
        unfold TailIntegral123.countDensity
        fun_prop
      exact Integrable.mono' (wtw_exp_c_mul_density_integrable q (0.426 / δ) T
        (div_pos (by norm_num : (0:ℝ) < 0.426) hδ) hT100) hmeasD hbound
    have hnnD : ((0 : ℝ → ℝ)) ≤ᵐ[volume.restrict (Set.Ioi T)]
        (fun t => D * Real.exp (-(a * t ^ 2))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg hDn (Real.exp_nonneg _)
    have hleD : (fun t => D * Real.exp (-(a * t ^ 2))) ≤ᵐ[volume.restrict (Set.Ioi T)]
        (fun t => Real.exp (-(a * t ^ 2)) * TailIntegral123.countDensity q t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htT : T < t := ht
      have hDle : D ≤ TailIntegral123.countDensity q t := wtw_countDensity_mono hT100 (by linarith)
      show D * Real.exp (-(a * t ^ 2)) ≤ Real.exp (-(a * t ^ 2)) * TailIntegral123.countDensity q t
      rw [mul_comm D (Real.exp (-(a * t ^ 2)))]
      exact mul_le_mul_of_nonneg_left hDle (Real.exp_nonneg _)
    have hmonoD := integral_mono_of_nonneg (μ := volume.restrict (Set.Ioi T)) hnnD hintD hleD
    calc D * ((53/54) * B / (0.213 * r + 2 / T)) = D * ((53/54) * B / c) := by rw [hc_eq]
      _ = D * (B * (53/54) / c) := by ring
      _ ≤ D * ∫ t in Set.Ioi T, Real.exp (-(a * t ^ 2)) :=
          mul_le_mul_of_nonneg_left hwin2 hDn
      _ = ∫ t in Set.Ioi T, D * Real.exp (-(a * t ^ 2)) := (integral_const_mul _ _).symm
      _ ≤ ∫ t in Set.Ioi T, Real.exp (-(a * t ^ 2)) * TailIntegral123.countDensity q t := hmonoD
      _ = ∫ t in Set.Ioi T, Real.exp (-(a * t ^ 2)) * TailIntegral123.countDensity q t := rfl
  -- numeric core
  have hcore : 2 * (A + B) * BE ≤
      6 * (D * (A / 0.1598) + D * ((53/54) * B / (0.213 * r + 2 / T))) := by
    have hden : (0:ℝ) < 0.213 * r + 2 / T :=
      add_pos (mul_pos (by norm_num) hr) (div_pos (by norm_num) hT0)
    rcases le_or_gt 1.5005 r with hbig | hsmall
    · -- r ≥ 1.5005: B ≤ A, and 4·9.38 ≤ 6/0.1598
      have hBA : B ≤ A := by
        rw [hBdef, hAdef]
        refine Real.exp_le_exp.mpr ?_
        have h1 : (0.1598 : ℝ) ≤ 0.1065 * r := by nlinarith [hbig]
        nlinarith [hT0]
      have h1 : 2 * (A + B) * BE ≤ 4 * BE * A := by nlinarith [hBA, hBEn, hA]
      have h2 : 4 * BE * A ≤ 6 * D * (A / 0.1598) := by
        rw [← mul_div_assoc, le_div_iff₀ (by norm_num : (0:ℝ) < 0.1598)]
        have hstep1 := mul_le_mul_of_nonneg_right hBEle hA.le
        have hDA : (0:ℝ) ≤ D * A := mul_nonneg hDn hA.le
        have h3 : (4:ℝ) * 9.38 * 0.1598 ≤ 6 := by norm_num
        have hstep2 : ((4 * 9.38) * 0.1598) * (D * A) ≤ 6 * (D * A) :=
          mul_le_mul_of_nonneg_right h3 hDA
        linarith [hstep1, hstep2]
      have h4 : 6 * D * (A / 0.1598) ≤ 6 * (D * (A / 0.1598) + D * ((53/54) * B / (0.213 * r + 2 / T))) := by
        have h5 : 0 ≤ D * ((53/54) * B / (0.213 * r + 2 / T)) :=
          mul_nonneg hDn (div_nonneg (mul_nonneg (by norm_num) hB.le) hden.le)
        linarith
      linarith
    · set M : ℝ := 0.213 * r + 2 / T with hMdef
      have hM : 0 < M := hden
      have hMle : M ≤ 0.3397 := by
        rw [hMdef]
        have h2 : 2 / T ≤ 0.02 := by rw [div_le_iff₀ hT0]; linarith [hT100]
        linarith [hsmall, h2]
      rcases le_or_gt (BE * M) (2.944 * D) with hcase | hcase
      · -- BE·M ≤ 2.944 D: both linear coefficients nonpositive
        have hA2 : 2 * BE ≤ 6 * D * (1 / 0.1598) := by
          have h3 : (2:ℝ) * 9.38 ≤ 6 / 0.1598 := by norm_num
          have hs : 2 * BE ≤ (2 * 9.38) * D := by linarith [hBEle]
          have hstep := mul_le_mul_of_nonneg_right h3 hDn
          linarith [hs, hstep]
        have hB2 : 2 * BE ≤ 6 * (53/54) * D / M := by
          rw [le_div_iff₀ hM]
          have h3 : (2:ℝ) * 2.944 ≤ 6 * (53/54) := by norm_num
          have hs : 2 * (BE * M) ≤ (2 * 2.944) * D := by linarith [hcase]
          have hstep := mul_le_mul_of_nonneg_right h3 hDn
          linarith [hs, hstep]
        have hA3 : 2 * BE * A ≤ 6 * D * (A / 0.1598) := by
          rw [← mul_div_assoc, le_div_iff₀ (by norm_num : (0:ℝ) < 0.1598)]
          have hstep1 := mul_le_mul_of_nonneg_right hBEle hA.le
          have hDA : (0:ℝ) ≤ D * A := mul_nonneg hDn hA.le
          have h3 : (2:ℝ) * 9.38 * 0.1598 ≤ 6 := by norm_num
          have hstep2 : ((2 * 9.38) * 0.1598) * (D * A) ≤ 6 * (D * A) :=
            mul_le_mul_of_nonneg_right h3 hDA
          linarith [hstep1, hstep2]
        have hB3 : 2 * BE * B ≤ 6 * D * ((53/54) * B / M) := by
          rw [← mul_div_assoc, le_div_iff₀ hM]
          have hstep1 : 2 * (BE * M) * B ≤ (2 * 2.944) * (D * B) := by
            have h := mul_le_mul_of_nonneg_right hcase hB.le
            linarith [h]
          have h3 : (2:ℝ) * 2.944 ≤ 6 * (53/54) := by norm_num
          have hDB : (0:ℝ) ≤ D * B := mul_nonneg hDn hB.le
          have hstep2 : (2 * 2.944) * (D * B) ≤ (6 * (53/54)) * (D * B) :=
            mul_le_mul_of_nonneg_right h3 hDB
          linarith [hstep1, hstep2]
        linarith [hA3, hB3]
      · -- tight case: BE·M > 2.944 D
        have hMgt : 0.3138 < M := by
          by_contra hcon
          rw [not_lt] at hcon
          have h1 : BE * M ≤ 9.38 * D * M := mul_le_mul_of_nonneg_right hBEle hM.le
          have h2 : 9.38 * D * M ≤ 9.38 * D * 0.3138 :=
            mul_le_mul_of_nonneg_left hcon (by linarith [hDn] : (0:ℝ) ≤ 9.38 * D)
          linarith [hcase, h1, h2]
        have hrgt : 1.379 < r := by
          rw [hMdef] at hMgt
          have h2 : 2 / T ≤ 0.02 := by rw [div_le_iff₀ hT0]; linarith [hT100]
          linarith [hMgt, h2]
        have hBEgt : 8.666 * D < BE := by
          have h1 : BE * M ≤ BE * 0.3397 := mul_le_mul_of_nonneg_left hMle hBEn
          have h2 : (2.944:ℝ) * D < 0.3397 * BE := by linarith [hcase, h1]
          have h3 : (8.666:ℝ) * 0.3397 ≤ 2.944 := by norm_num
          have h4 : (8.666:ℝ) ≤ 2.944 / 0.3397 :=
            (le_div_iff₀ (by norm_num : (0:ℝ) < 0.3397)).mpr h3
          have h5 : 8.666 * D ≤ (2.944 / 0.3397) * D := mul_le_mul_of_nonneg_right h4 hDn
          have h6 : (2.944:ℝ) * D / 0.3397 < BE :=
            (div_lt_iff₀ (by norm_num : (0:ℝ) < 0.3397)).mpr (by linarith [h2])
          linarith [h5, h6]
        have hM0le : Real.log ((q:ℝ) * T) ≤ 4.82 := by
          have hq0 : (0:ℝ) < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
          have hL := wtw_log_qt_lower q T hT100
          have hlp := wtw_log_two_pi_le
          have hpi : (2*π : ℝ) ≤ 6.2832 := by linarith [Real.pi_lt_d6]
          have hM2 : Real.log ((q:ℝ) * T) = Real.log ((q:ℝ) * T / (2*π)) + Real.log (2*π) := by
            rw [← Real.log_mul (by positivity) (by positivity),
              div_mul_cancel₀ _ (by positivity : (2*π:ℝ) ≠ 0)]
          rw [hDdef, hBEdef] at hBEgt
          unfold ZeroCount1623.bookError TailIntegral123.countDensity at hBEgt
          rw [hM2] at hBEgt
          rw [hM2]
          have h12 : (1:ℝ)/6.2832 ≤ 1/(2*π) := one_div_le_one_div_of_le (by positivity) hpi
          have hL0 : (0:ℝ) ≤ Real.log ((q:ℝ) * T / (2*π)) := le_trans (by norm_num) hL
          have hDlow : (1/6.2832) * Real.log ((q:ℝ)*T/(2*π)) + 1/(4*T)
              ≤ (1/(2*π)) * Real.log ((q:ℝ)*T/(2*π)) + 1/(4*T) := by
            linarith [mul_le_mul_of_nonneg_right h12 hL0]
          have hTY : (0:ℝ) ≤ 1/(4*T) := by positivity
          have hBE2 : 8.666 * ((1/6.2832) * Real.log ((q:ℝ)*T/(2*π)) + 1/(4*T))
              < 0.15 * (Real.log ((q:ℝ)*T/(2*π)) + Real.log (2*π)) + 3.389 := by
            linarith [hBEgt, hDlow]
          linarith [hlp, hBE2, hTY]
        have hTcap : T ≤ 124 := by
          have hq0 : (0:ℝ) < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
          have h1 : (q:ℝ) * T ≤ Real.exp 4.82 := by
            rw [← Real.log_le_iff_le_exp (mul_pos hq0 hT0)]
            exact hM0le
          have h2 : Real.exp 4.82 ≤ 124 := by
            have he4 : Real.exp 4 ≤ 54.5982 := by
              have h3 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
              rw [h3]
              exact le_trans (pow_le_pow_left₀ (Real.exp_pos 1).le (le_of_lt exp_one_lt_d9) 4)
                (by norm_num : (2.7182818286:ℝ) ^ 4 ≤ 54.5982)
            have he082 : Real.exp 0.82 ≤ 2.2708 := by
              have h := Real.exp_bound' (x := 0.82) (by norm_num) (by norm_num) (n := 8) (by norm_num)
              refine h.trans ?_
              norm_num [Finset.sum_range_succ]
            have h5 : Real.exp 4.82 = Real.exp 4 * Real.exp 0.82 := by
              rw [← Real.exp_add]; norm_num
            rw [h5]
            nlinarith [he4, he082, Real.exp_pos 4, Real.exp_pos 0.82]
          have hq : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
          have hstep : T ≤ (q:ℝ) * T := le_mul_of_one_le_left hT0.le hq
          linarith [hstep, h1, h2]
        have hE1 : (0.1598 - 0.1065 * r) * T ≤ 1.63 := by
          have h1 : 0.1598 - 0.1065 * r ≤ 0.01297 := by nlinarith [hrgt]
          have h2 := mul_le_mul_of_nonneg_right h1 hT0.le
          have h3 := mul_le_mul_of_nonneg_left hTcap (by norm_num : (0:ℝ) ≤ 0.01297)
          have h4 : (0.01297:ℝ) * 124 ≤ 1.63 := by norm_num
          linarith [h2, h3, h4]
        have hrho : B / A ≤ 5.11 := by
          have hE : B / A = Real.exp ((0.1598 - 0.1065 * r) * T) := by
            rw [hBdef, hAdef, ← Real.exp_sub]
            congr 1
            ring
          rw [hE]
          refine (Real.exp_le_exp.mpr hE1).trans ?_
          have he163 : Real.exp 1.63 = Real.exp 1 * Real.exp 0.63 := by rw [← Real.exp_add]; norm_num
          rw [he163]
          have he63 : Real.exp 0.63 ≤ 1.8777 := by
            have h := Real.exp_bound' (x := 0.63) (by norm_num) (by norm_num) (n := 8) (by norm_num)
            refine h.trans ?_
            norm_num [Finset.sum_range_succ]
          have he1b : Real.exp 1 ≤ 2.7182818286 := le_of_lt exp_one_lt_d9
          nlinarith [he63, he1b, Real.exp_pos 0.63, Real.exp_pos 1]
        have hP : 0 ≤ 6 * D / 0.1598 - 2 * BE := by
          have h2 : 2 * BE ≤ 6 * D / 0.1598 := by
            rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.1598)]
            have hs : 2 * BE ≤ (2 * 9.38) * D := by linarith [hBEle]
            have h3 : (2:ℝ) * 9.38 * 0.1598 ≤ 6 := by norm_num
            have hstep := mul_le_mul_of_nonneg_right h3 hDn
            linarith [hs, hstep]
          linarith [h2]
        have hkey : 5.11 * (2 * BE * M - 6 * (53/54) * D) * 0.1598 ≤ (6 * D - 0.1598 * (2 * BE)) * M := by
          have hu1 : BE * M ≤ 9.38 * 0.3397 * D := by
            have h := mul_le_mul hBEle hMle hM.le (by linarith [hDn] : (0:ℝ) ≤ 9.38 * D)
            linarith [h]
          have hu2 : (0.3138:ℝ) * D ≤ M * D := mul_le_mul_of_nonneg_right hMgt.le hDn
          linarith [hu1, hu2, hDn]
        have hPQ : 5.11 * (2 * BE - 6 * (53/54) * D / M) ≤ 6 * D / 0.1598 - 2 * BE := by
          rw [sub_div' hM.ne', div_sub' (by norm_num : (0.1598:ℝ) ≠ 0), ← mul_div_assoc,
            div_le_div_iff₀ hM (by norm_num : (0:ℝ) < 0.1598)]
          exact hkey
        have hBA : B ≤ 5.11 * A := (div_le_iff₀ hA).mp hrho
        have h4 : B * (2 * BE - 6 * (53/54) * D / M) ≤ A * (6 * D / 0.1598 - 2 * BE) := by
          rcases le_or_gt 0 (2 * BE - 6 * (53/54) * D / M) with hQnonneg | hQneg
          · have h1 : B * (2 * BE - 6 * (53/54) * D / M)
                ≤ (5.11 * A) * (2 * BE - 6 * (53/54) * D / M) :=
              mul_le_mul_of_nonneg_right hBA hQnonneg
            have h2 : (5.11 * A) * (2 * BE - 6 * (53/54) * D / M)
                = A * (5.11 * (2 * BE - 6 * (53/54) * D / M)) := by ring
            have h3 : A * (5.11 * (2 * BE - 6 * (53/54) * D / M)) ≤ A * (6 * D / 0.1598 - 2 * BE) :=
              mul_le_mul_of_nonneg_left hPQ hA.le
            linarith [h1, h2, h3]
          · have h1 := mul_nonpos_of_nonpos_of_nonneg hQneg.le hB.le
            have h2 : (0:ℝ) ≤ A * (6 * D / 0.1598 - 2 * BE) := mul_nonneg hA.le hP
            linarith [h1, h2]
        have hfinal : 2 * (A + B) * BE ≤ 6 * D * (A / 0.1598) + 6 * D * ((53/54) * B / M) := by
          have hsplit : 2 * (A + B) * BE = 2 * BE * A + 2 * BE * B := by ring
          have hRHS : 6 * D * (A / 0.1598) + 6 * D * ((53/54) * B / M)
              = A * (6 * D / 0.1598) + B * (6 * (53/54) * D / M) := by ring
          rw [hsplit, hRHS]
          linarith [h4]
        linarith [hfinal]
  calc 2 * windowBookEnv δ T * BE
      ≤ 2 * (A + B) * BE := by
        have h := mul_le_mul_of_nonneg_right hP hBEn
        linarith
    _ ≤ 6 * (TailIntegral123.expTailIntegral q T + TailIntegral123.gaussianTailIntegral q δ T) := by
        have h2 : 6 * (D * (A / 0.1598) + D * ((53/54) * B / (0.213 * r + 2 / T)))
            ≤ 6 * (TailIntegral123.expTailIntegral q T + TailIntegral123.gaussianTailIntegral q δ T) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [hExp, hGauss]
        linarith [hcore, h2]


/-- PROVED. The exponential tail integral of display 4.36 is nonnegative from height 100 on. -/
theorem tail_window_pair_budget_exp_nonneg (q : ℕ) [NeZero q] (T : ℝ)
    (hT : 100 ≤ T) : 0 ≤ TailIntegral123.expTailIntegral q T := by
  unfold TailIntegral123.expTailIntegral
  exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (exp_pos _).le (wtw_countDensity_nonneg q (hT.trans (Set.mem_Ioi.mp ht).le))

/-- PROVED. The Gaussian tail integral of display 4.40 is nonnegative from height 100 on. -/
theorem tail_window_pair_budget_gauss_nonneg (q : ℕ) [NeZero q] (δ T : ℝ)
    (hT : 100 ≤ T) : 0 ≤ TailIntegral123.gaussianTailIntegral q δ T := by
  unfold TailIntegral123.gaussianTailIntegral
  split_ifs
  · exact le_rfl
  · exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (exp_pos _).le (wtw_countDensity_nonneg q (hT.trans (Set.mem_Ioi.mp ht).le))

/-- PROVED from the two LEAFs above, design queue 20261205T0803Z. Helfgott Part IV, pages 437 to 439, Lemma 16.14.
Seven twelfths of the one-sided book envelope integral and its boundary error term,
plus the 10 to the minus 6 same-sign allowance, fit in the sealed tail budget. -/
theorem tail_window_pair_budget_le (q : ℕ) [NeZero q] (δ T : ℝ)
    (hδ : 0 < δ) (hT : max (4 * π ^ 2 * δ) 100 ≤ T) :
    (7 / 12) * ((∫ t in Set.Ioi T, windowBookEnv δ t * TailIntegral123.countDensity q t) +
        2 * windowBookEnv δ T * ZeroCount1623.bookError q T) +
      (1 / 10 ^ 6 : ℝ) * TailIntegral123.expTailIntegral q T ≤
    4.226 * (TailIntegral123.expTailIntegral q T +
      TailIntegral123.gaussianTailIntegral q δ T) := by
  have hT100 : (100 : ℝ) ≤ T := (le_max_right _ _).trans hT
  have h1 := tail_window_pair_budget_integral_le q δ T hδ hT
  have h2 := tail_window_pair_budget_boundary_le q δ T hδ hT
  have h3 := tail_window_pair_budget_exp_nonneg q T hT100
  have h4 := tail_window_pair_budget_gauss_nonneg q δ T hT100
  linarith only [h1, h2, h3, h4]

end LeanLab.HelfgottMajor.SplitGaussian123