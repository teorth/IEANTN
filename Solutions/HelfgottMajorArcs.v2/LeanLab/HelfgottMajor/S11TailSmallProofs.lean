module

public import LeanLab.HelfgottMajor.S11TailSmallLayer

/-!
S11 fifth pass on the tail unit, built on S11TailSmallLayer, branch tail-layer-p2.
Proofs of the calculus LEAFs `S11TailSmallLayer.smallEnv_eq_integral` and
`S11TailSmallLayer.small_density_le`, P0014 Lemma 4.3, page 38, for the majorant of display 3.3,
as exact restatements with rfl type checks. The majorant is compared with
`Prep1121TailRepair.tailEnv`, the majorant of display 4.34, so the proved integrability lemmas
of that file apply.

AI wrote this Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor.S11TailSmallProofs
open Real MeasureTheory Filter Topology LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.SplitGaussian123 LeanLab.HelfgottMajor.S11TailSplit
open LeanLab.HelfgottMajor.S11TailSmallLayer

/-- PROVED. For t above 0 the majorant of display 3.3 is
e^(π/2)/2 (sqrt t + 2 π^(3/2) |δ|) e^(- π t / 4). -/
theorem smallEnv_eq (δ : ℝ) {t : ℝ} (ht : 0 < t) :
    smallEnv δ t = exp (π / 2) / 2 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) *
      exp (-(π / 4) * t) := by
  have hs : 0 < sqrt t := sqrt_pos.mpr ht
  unfold smallEnv
  field_simp

/-- PROVED. P0014 page 38: the derivative of - f is the weight - f' of displays 4.27 and
4.28, for f the majorant of display 3.3, at t above 0. -/
theorem hasDerivAt_neg_smallEnv (δ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => -smallEnv δ t) (smallEnvDeriv δ x) x := by
  set c := 2 * π ^ ((3 : ℝ) / 2) * |δ|
  have hs : HasDerivAt sqrt (1 / (2 * sqrt x)) x := hasDerivAt_sqrt hx.ne'
  have he : HasDerivAt (fun t : ℝ => exp (-(π / 4) * t)) (exp (-(π / 4) * x) * (-(π / 4))) x := by
    simpa using ((hasDerivAt_id x).const_mul (-(π / 4))).exp
  have hg : HasDerivAt (fun t => -(exp (π / 2) / 2 * (sqrt t + c) * exp (-(π / 4) * t)))
      (smallEnvDeriv δ x) x := by
    have h := (((hs.add_const c).const_mul (exp (π / 2) / 2)).mul he).neg
    convert h using 1 <;> try with_reducible_and_instances rfl
    unfold smallEnvDeriv
    ring
  apply hg.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with t ht
  rw [smallEnv_eq δ ht]

/-- PROVED. f of display 3.3 tends to 0 at infinity, as used on page 38. -/
theorem tendsto_neg_smallEnv (δ : ℝ) : Tendsto (fun t => -smallEnv δ t) atTop (𝓝 0) := by
  set c := 2 * π ^ ((3 : ℝ) / 2) * |δ|
  have hb : (0 : ℝ) < π / 4 := by positivity
  have h1 : Tendsto (fun t : ℝ => t ^ ((1 : ℝ) / 2) * exp (-(π / 4) * t)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ hb
  have h2 : Tendsto (fun t : ℝ => exp (-(π / 4) * t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  have h3 : Tendsto (fun t : ℝ => -(exp (π / 2) / 2 *
      (t ^ ((1 : ℝ) / 2) * exp (-(π / 4) * t) + c * exp (-(π / 4) * t)))) atTop (𝓝 0) := by
    simpa using ((h1.add (h2.const_mul c)).const_mul (exp (π / 2) / 2)).neg
  apply h3.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [smallEnv_eq δ ht, sqrt_eq_rpow]
  ring

/-- PROVED. The exact statement of the LEAF `S11TailSmallLayer.smallEnv_eq_integral`,
P0014 page 38, the first display of the proof of Lemma 4.3, for the majorant of display 3.3. -/
theorem smallEnv_eq_integral (δ : ℝ) {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (smallEnvDeriv δ) (Set.Ioi a) ∧
      smallEnv δ a = ∫ t in Set.Ioi a, smallEnvDeriv δ t := by
  have ha0 : 0 < a := by linarith
  have hc : ContinuousWithinAt (fun t => -smallEnv δ t) (Set.Ici a) a :=
    (hasDerivAt_neg_smallEnv δ ha0).continuousAt.continuousWithinAt
  have hd : ∀ x ∈ Set.Ioi a, HasDerivAt (fun t => -smallEnv δ t) (smallEnvDeriv δ x) x :=
    fun x hx => hasDerivAt_neg_smallEnv δ (ha0.trans hx)
  have hp : ∀ x ∈ Set.Ioi a, 0 ≤ smallEnvDeriv δ x :=
    fun x hx => smallEnvDeriv_nonneg δ (ha.trans (le_of_lt hx))
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hp (tendsto_neg_smallEnv δ), ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc hd hp (tendsto_neg_smallEnv δ)]
  ring

/-- PROVED. sqrt t is at most e^(0.6 t), since 1 + 0.6 t is at least sqrt t. -/
theorem sqrt_le_exp (t : ℝ) (ht : 0 ≤ t) : sqrt t ≤ exp (0.6 * t) := by
  have h1 : sqrt t ≤ 1 + 0.6 * t := by
    have hs := sq_sqrt ht
    nlinarith [sqrt_nonneg t, sq_nonneg (sqrt t - 1)]
  have h2 := add_one_le_exp (0.6 * t)
  linarith

/-- PROVED. The majorant of display 3.3 is at most a constant times the majorant of display
4.34, `Prep1121TailRepair.tailEnv`, for t at least 1: π/4 - 0.1598 is above 0.6. -/
theorem smallEnv_le_tailEnv (δ : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    smallEnv δ t ≤ exp (π / 2) / 2 * (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ|) *
      Prep1121TailRepair.tailEnv δ t := by
  set c := 2 * π ^ ((3 : ℝ) / 2) * |δ|
  have hc : 0 ≤ c := by positivity
  have ht0 : 0 < t := by linarith
  rw [smallEnv_eq δ ht0]
  have hsplit : exp (-(π / 4) * t) ≤ exp (-0.6 * t) * exp (-0.1598 * t) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    have := pi_gt_d2
    nlinarith
  have hT : exp (-0.1598 * t) ≤ Prep1121TailRepair.tailEnv δ t := by
    unfold Prep1121TailRepair.tailEnv
    have : (0 : ℝ) ≤ if δ = 0 then 0 else exp (-0.1065 * (t / (π * |δ|)) ^ 2) := by
      split_ifs <;> positivity
    linarith
  have hsq : sqrt t * exp (-0.6 * t) ≤ 1 := by
    have h := sqrt_le_exp t ht0.le
    have he : exp (-0.6 * t) * exp (0.6 * t) = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos (-0.6 * t)]
  have he1 : exp (-0.6 * t) ≤ 1 := by
    apply exp_le_one_iff.mpr; linarith
  have hK : 0 ≤ exp (π / 2) / 2 := by positivity
  have hE := exp_pos (-0.1598 * t)
  have hE6 := exp_pos (-0.6 * t)
  calc exp (π / 2) / 2 * (sqrt t + c) * exp (-(π / 4) * t)
      ≤ exp (π / 2) / 2 * (sqrt t + c) * (exp (-0.6 * t) * exp (-0.1598 * t)) := by
        gcongr
    _ = exp (π / 2) / 2 * (sqrt t * exp (-0.6 * t) + c * exp (-0.6 * t)) *
          exp (-0.1598 * t) := by ring
    _ ≤ exp (π / 2) / 2 * (1 + c) * exp (-0.1598 * t) := by
        gcongr
        nlinarith
    _ ≤ _ := by gcongr

/-- PROVED. Continuity of the majorant of display 3.3 on t above 0. -/
theorem continuousOn_smallEnv (δ : ℝ) : ContinuousOn (smallEnv δ) (Set.Ioi 0) := by
  intro t ht
  exact (hasDerivAt_neg_smallEnv δ ht).continuousAt.neg.continuousWithinAt.congr
    (fun s _ => by simp) (by simp)

/-- PROVED. Integrability of f times a continuous function of at most quadratic growth on the
tail, for f the majorant of display 3.3, from `Prep1121TailRepair.integrable_env_mul`. -/
theorem integrable_smallEnv_mul (δ : ℝ) {T C : ℝ} (hT : 1 ≤ T) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Ici T)) (hb : ∀ t, T ≤ t → |f t| ≤ C * t ^ 2) :
    IntegrableOn (fun t => smallEnv δ t * f t) (Set.Ioi T) := by
  set K := exp (π / 2) / 2 * (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ|)
  have hK : 0 ≤ K := by positivity
  have h := (Prep1121TailRepair.integrable_env_mul δ hT f hf hb).1
  have hm : AEStronglyMeasurable (fun t => smallEnv δ t * f t) (volume.restrict (Set.Ioi T)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply ContinuousOn.mul
    · exact (continuousOn_smallEnv δ).mono (Set.Ioi_subset_Ioi (by linarith))
    · exact hf.mono Set.Ioi_subset_Ici_self
  refine Integrable.mono' (h.norm.const_mul K) hm ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => ?_)
  have ht1 : (1 : ℝ) ≤ t := hT.trans (le_of_lt ht)
  have hs0 : 0 ≤ smallEnv δ t := smallEnv_nonneg δ (by linarith)
  have hle := smallEnv_le_tailEnv δ ht1
  have hT0 : 0 ≤ Prep1121TailRepair.tailEnv δ t := Prep1121TailRepair.tailEnv_nonneg δ t
  rw [norm_mul, Real.norm_of_nonneg hs0, norm_mul, Real.norm_of_nonneg hT0]
  calc smallEnv δ t * ‖f t‖ ≤ (K * Prep1121TailRepair.tailEnv δ t) * ‖f t‖ :=
        mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    _ = _ := by ring

/-- PROVED. The exact statement of the LEAF `S11TailSmallLayer.small_density_le`, P0014 page 38,
the step after display 4.28, for the majorant of display 3.3. -/
theorem small_density_le (q : ℕ) [NeZero q] (δ : ℝ) {T : ℝ} (hT : 1 ≤ T) :
    (∫ t in Set.Ioi T, smallEnv δ t * Prep1121TailRepair.mainDensity q t) +
        (∫ t in Set.Ioi T, smallEnv δ t * (0.15 / t)) ≤
      ∫ t in Set.Ioi T, smallEnv δ t * TailIntegral123.countDensity q t := by
  have h1 := integrable_smallEnv_mul δ hT _ (C := (q : ℝ) + 7) (by
    unfold Prep1121TailRepair.mainDensity
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.log (by fun_prop)
    intro t ht
    have : (1:ℝ) ≤ t := hT.trans ht
    have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    positivity) (fun t ht => Prep1121TailRepair.mainDensity_bound q (hT.trans ht))
  have h2 := integrable_smallEnv_mul δ hT (fun t => 0.15 / t) (C := 1) (by
    apply ContinuousOn.div continuousOn_const continuousOn_id
    intro t ht; have : (1:ℝ) ≤ t := hT.trans ht; simp only [id]; positivity) (by
    intro t ht
    have : (1:ℝ) ≤ t := hT.trans ht
    rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]; nlinarith)
  have h3 := integrable_smallEnv_mul δ hT _ (Prep1121TailRepair.continuousOn_countDensity q hT)
    (fun t ht => Prep1121TailRepair.countDensity_bound q (hT.trans ht))
  rw [← integral_add h1 h2]
  apply setIntegral_mono_on (h1.add h2) h3 measurableSet_Ioi
  intro t ht
  have ht1 : (1:ℝ) ≤ t := hT.trans (le_of_lt ht)
  have hG : 0 ≤ smallEnv δ t := smallEnv_nonneg δ (by linarith)
  have e : TailIntegral123.countDensity q t =
      Prep1121TailRepair.mainDensity q t + 1 / (4 * t) := rfl
  rw [e]
  have : 0.15 / t ≤ 1 / (4 * t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  simp only [Pi.add_apply]
  nlinarith [mul_le_mul_of_nonneg_left this hG]

/-- PROVED. The weight - f' is at most π/4 times f for t at least 1, for f of display 3.3. -/
theorem smallEnvDeriv_le (δ : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    smallEnvDeriv δ t ≤ π / 4 * smallEnv δ t := by
  have ht0 : 0 < t := by linarith
  rw [smallEnv_eq δ ht0]
  unfold smallEnvDeriv
  have hs : 0 < sqrt t := sqrt_pos.mpr ht0
  have hK : 0 ≤ exp (π / 2) / 2 := by positivity
  have he := exp_pos (-(π / 4) * t)
  have hi : 0 ≤ 1 / (2 * sqrt t) := by positivity
  have h : π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t) ≤
      π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) := by linarith
  calc exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) *
        exp (-(π / 4) * t)
      ≤ exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|)) *
        exp (-(π / 4) * t) := by gcongr
    _ = _ := by ring

/-- PROVED. Continuity of the weight - f' on t above 0. -/
theorem continuousOn_smallEnvDeriv (δ : ℝ) : ContinuousOn (smallEnvDeriv δ) (Set.Ioi 0) := by
  unfold smallEnvDeriv
  apply ContinuousOn.mul _ (by fun_prop)
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.sub (by fun_prop)
  apply ContinuousOn.div continuousOn_const (by fun_prop)
  intro t ht
  have : 0 < sqrt t := sqrt_pos.mpr ht
  positivity

/-- PROVED. Integrability of - f' times a continuous function of at most quadratic growth on
the tail, for f of display 3.3. -/
theorem integrable_smallEnvDeriv_mul (δ : ℝ) {T C : ℝ} (hT : 1 ≤ T) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Ici T)) (hb : ∀ t, T ≤ t → |f t| ≤ C * t ^ 2) :
    IntegrableOn (fun t => smallEnvDeriv δ t * f t) (Set.Ioi T) := by
  have h := integrable_smallEnv_mul δ hT f hf hb
  have hm : AEStronglyMeasurable (fun t => smallEnvDeriv δ t * f t)
      (volume.restrict (Set.Ioi T)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply ContinuousOn.mul
    · exact (continuousOn_smallEnvDeriv δ).mono (Set.Ioi_subset_Ioi (by linarith))
    · exact hf.mono Set.Ioi_subset_Ici_self
  refine Integrable.mono' (h.norm.const_mul (π / 4)) hm ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => ?_)
  have ht1 : (1 : ℝ) ≤ t := hT.trans (le_of_lt ht)
  have hd0 := smallEnvDeriv_nonneg δ ht1
  have hs0 : 0 ≤ smallEnv δ t := smallEnv_nonneg δ (by linarith)
  have hle := smallEnvDeriv_le δ ht1
  rw [norm_mul, Real.norm_of_nonneg hd0, norm_mul, Real.norm_of_nonneg hs0]
  calc smallEnvDeriv δ t * ‖f t‖ ≤ (π / 4 * smallEnv δ t) * ‖f t‖ :=
        mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    _ = _ := by ring

/-- PROVED. f of display 3.3 times a function of quadratic growth tends to 0, the vanishing
boundary term at infinity of the partial summation on page 38. -/
theorem tendsto_smallEnv_mul (δ : ℝ) {T C : ℝ} (f : ℝ → ℝ)
    (hb : ∀ t, T ≤ t → |f t| ≤ C * t ^ 2) :
    Tendsto (fun t => smallEnv δ t * f t) atTop (𝓝 0) := by
  set K := exp (π / 2) / 2 * (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ|)
  have h := (Prep1121TailRepair.tendsto_tailEnv_mul δ f hb).norm.const_mul K
  rw [norm_zero, mul_zero] at h
  apply squeeze_zero_norm' _ h
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hs0 : 0 ≤ smallEnv δ t := smallEnv_nonneg δ (by linarith)
  have hT0 : 0 ≤ Prep1121TailRepair.tailEnv δ t := Prep1121TailRepair.tailEnv_nonneg δ t
  rw [norm_mul, Real.norm_of_nonneg hs0, norm_mul, Real.norm_of_nonneg hT0]
  calc smallEnv δ t * ‖f t‖ ≤ (K * Prep1121TailRepair.tailEnv δ t) * ‖f t‖ :=
        mul_le_mul_of_nonneg_right (smallEnv_le_tailEnv δ ht) (norm_nonneg _)
    _ = _ := by ring

/-- PROVED. P0014 page 38, display 4.28: integration by parts of - f' against the main term
increment M(t) - M(T), for f of display 3.3. -/
theorem small_ibp_main (q : ℕ) [NeZero q] (δ : ℝ) {T : ℝ} (hT : 1 ≤ T) :
    IntegrableOn (fun t => smallEnvDeriv δ t *
        (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T)) (Set.Ioi T) ∧
    ∫ t in Set.Ioi T, smallEnvDeriv δ t *
        (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) =
      ∫ t in Set.Ioi T, smallEnv δ t * Prep1121TailRepair.mainDensity q t := by
  have hT0 : 0 < T := by linarith
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hbM : ∀ t, T ≤ t → |ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T| ≤
      ((q : ℝ) + 18 + |ZeroCount1623.bookMain q T|) * t ^ 2 := by
    intro t ht
    have h1 := Prep1121TailRepair.bookMain_bound q (hT.trans ht)
    have ht2 : (1:ℝ) ≤ t ^ 2 := by nlinarith [hT.trans ht]
    calc |ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T|
        ≤ |ZeroCount1623.bookMain q t| + |ZeroCount1623.bookMain q T| := abs_sub _ _
      _ ≤ _ := by nlinarith [abs_nonneg (ZeroCount1623.bookMain q T)]
  have hI := integrable_smallEnvDeriv_mul δ hT _
    ((Prep1121TailRepair.continuousOn_bookMain q hT).sub continuousOn_const) hbM
  refine ⟨hI, ?_⟩
  have hu : ∀ x ∈ Set.Ioi T, HasDerivAt (fun t => -smallEnv δ t) (smallEnvDeriv δ x) x :=
    fun x hx => hasDerivAt_neg_smallEnv δ (hT0.trans hx)
  have hv : ∀ x ∈ Set.Ioi T, HasDerivAt
      (fun t => ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T)
      (Prep1121TailRepair.mainDensity q x) x :=
    fun x hx => (Prep1121TailRepair.hasDerivAt_bookMain q (hT0.trans hx)).sub_const _
  have hcm : ContinuousOn (fun t => Prep1121TailRepair.mainDensity q t) (Set.Ici T) := by
    unfold Prep1121TailRepair.mainDensity
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.log (by fun_prop)
    intro t ht
    have : (1:ℝ) ≤ t := hT.trans ht
    positivity
  have huv' : IntegrableOn ((fun t => -smallEnv δ t) *
      fun t => Prep1121TailRepair.mainDensity q t) (Set.Ioi T) := by
    have := (integrable_smallEnv_mul δ hT _ hcm
      (fun t ht => Prep1121TailRepair.mainDensity_bound q (hT.trans ht))).neg
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp
  have hcont : ContinuousAt (fun t => -smallEnv δ t *
      (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T)) T :=
    (hasDerivAt_neg_smallEnv δ hT0).continuousAt.mul
      ((Prep1121TailRepair.hasDerivAt_bookMain q hT0).continuousAt.sub continuousAt_const)
  have h_zero : Tendsto ((fun t => -smallEnv δ t) * fun t =>
      ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) (𝓝[>] T) (𝓝 0) := by
    have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi T))
    simpa [Pi.mul_def] using this
  have h_infty : Tendsto ((fun t => -smallEnv δ t) * fun t =>
      ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) atTop (𝓝 0) := by
    have := (tendsto_smallEnv_mul δ _ hbM).neg
    simpa [Pi.mul_def, neg_mul] using this
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hI h_zero h_infty
  simp only [neg_mul, integral_neg] at h
  linarith

/-- PROVED. P0014 page 38, the display after 4.28, with the boundary term f(T) E(T) KEPT:
integration by parts of - f' against E = bookError, for f of display 3.3. -/
theorem small_ibp_error (q : ℕ) [NeZero q] (δ : ℝ) {T : ℝ} (hT : 1 ≤ T) :
    IntegrableOn (fun t => smallEnvDeriv δ t * ZeroCount1623.bookError q t) (Set.Ioi T) ∧
    ∫ t in Set.Ioi T, smallEnvDeriv δ t * ZeroCount1623.bookError q t =
      smallEnv δ T * ZeroCount1623.bookError q T +
        ∫ t in Set.Ioi T, smallEnv δ t * (0.15 / t) := by
  have hT0 : 0 < T := by linarith
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hI := integrable_smallEnvDeriv_mul δ hT _ (Prep1121TailRepair.continuousOn_bookError q hT)
    (fun t ht => Prep1121TailRepair.bookError_bound q (hT.trans ht))
  refine ⟨hI, ?_⟩
  have hu : ∀ x ∈ Set.Ioi T, HasDerivAt (fun t => -smallEnv δ t) (smallEnvDeriv δ x) x :=
    fun x hx => hasDerivAt_neg_smallEnv δ (hT0.trans hx)
  have hv : ∀ x ∈ Set.Ioi T, HasDerivAt (fun t => ZeroCount1623.bookError q t) (0.15 / x) x :=
    fun x hx => Prep1121TailRepair.hasDerivAt_bookError q (hT0.trans hx)
  have hb15 : ∀ t, T ≤ t → |0.15 / t| ≤ 1 * t ^ 2 := by
    intro t ht
    have : (1:ℝ) ≤ t := hT.trans ht
    rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]; nlinarith
  have hc15 : ContinuousOn (fun t : ℝ => 0.15 / t) (Set.Ici T) := by
    apply ContinuousOn.div continuousOn_const continuousOn_id
    intro t ht; have : (1:ℝ) ≤ t := hT.trans ht; simp only [id]; positivity
  have huv' : IntegrableOn ((fun t => -smallEnv δ t) * fun t => 0.15 / t) (Set.Ioi T) := by
    have := (integrable_smallEnv_mul δ hT _ hc15 hb15).neg
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp
  have hcont : ContinuousAt (fun t => -smallEnv δ t * ZeroCount1623.bookError q t) T :=
    (hasDerivAt_neg_smallEnv δ hT0).continuousAt.mul
      (Prep1121TailRepair.hasDerivAt_bookError q hT0).continuousAt
  have h_zero : Tendsto ((fun t => -smallEnv δ t) * fun t => ZeroCount1623.bookError q t)
      (𝓝[>] T) (𝓝 (-smallEnv δ T * ZeroCount1623.bookError q T)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h_infty : Tendsto ((fun t => -smallEnv δ t) * fun t => ZeroCount1623.bookError q t)
      atTop (𝓝 0) := by
    have := (tendsto_smallEnv_mul δ _
      (fun t ht => Prep1121TailRepair.bookError_bound q (hT.trans ht))).neg
    simpa [Pi.mul_def, neg_mul] using this
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hI h_zero h_infty
  simp only [neg_mul, integral_neg] at h
  linarith

/-- PROVED. The exact statement of the LEAF `S11TailSmallLayer.small_ibp`, P0014 page 38,
displays 4.27 and 4.28 with the boundary term kept, for the majorant of display 3.3. -/
theorem small_ibp (q : ℕ) [NeZero q] (δ : ℝ) {T : ℝ} (hT : 1 ≤ T) :
    IntegrableOn (fun t => smallEnvDeriv δ t *
      (2 * (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
        2 * (ZeroCount1623.bookError q t + ZeroCount1623.bookError q T))) (Set.Ioi T) ∧
    (∫ t in Set.Ioi T, smallEnvDeriv δ t *
      (2 * (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
        2 * (ZeroCount1623.bookError q t + ZeroCount1623.bookError q T))) =
      2 * (∫ t in Set.Ioi T, smallEnv δ t * Prep1121TailRepair.mainDensity q t) +
        2 * (∫ t in Set.Ioi T, smallEnv δ t * (0.15 / t)) +
          4 * (smallEnv δ T * ZeroCount1623.bookError q T) := by
  obtain ⟨hgint, hGT⟩ := smallEnv_eq_integral δ hT
  obtain ⟨hI1, hE1⟩ := small_ibp_main q δ hT
  obtain ⟨hI2, hE2⟩ := small_ibp_error q δ hT
  have e : (fun t => smallEnvDeriv δ t *
      (2 * (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
        2 * (ZeroCount1623.bookError q t + ZeroCount1623.bookError q T))) =
      fun t => (2 * (smallEnvDeriv δ t *
        (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T)) +
        2 * (smallEnvDeriv δ t * ZeroCount1623.bookError q t)) +
        (2 * ZeroCount1623.bookError q T) * smallEnvDeriv δ t := by
    funext t; ring
  have hA : IntegrableOn (fun t => 2 * (smallEnvDeriv δ t *
      (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T))) (Set.Ioi T) :=
    hI1.const_mul 2
  have hB : IntegrableOn (fun t => 2 * (smallEnvDeriv δ t * ZeroCount1623.bookError q t))
      (Set.Ioi T) := hI2.const_mul 2
  have hC : IntegrableOn (fun t => 2 * ZeroCount1623.bookError q T * smallEnvDeriv δ t)
      (Set.Ioi T) := hgint.const_mul _
  have hAB : IntegrableOn (fun t => 2 * (smallEnvDeriv δ t *
      (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T)) +
        2 * (smallEnvDeriv δ t * ZeroCount1623.bookError q t)) (Set.Ioi T) := hA.add hB
  rw [e]
  refine ⟨hAB.add hC, ?_⟩
  rw [integral_add hAB hC, integral_add hA hB, integral_const_mul, integral_const_mul,
    integral_const_mul, ← hGT, hE1, hE2]
  ring

end LeanLab.HelfgottMajor.S11TailSmallProofs

