module

public import LeanLab.HelfgottMajor.S16LargeSide

/-!
S16 large side unit, second pass, built on S16LargeSide, branch large-side-p5. Split of the
MEDIUM LEAF `S16LargeSide.lemma_16_9_large_side`, book Part IV draft of 2020-04-01, Lemma 16.9,
page 431, on the large half plane, for the function phi = `S16LargeSide.bookEnv` of display
16.34, boundary term kept.

* PROVED `large_hasSum_of_neg`, `large_hasSum_of_pos`: for delta below 0 the large side of the
  tail is the upper half plane, for delta above 0 the lower one, and the lower half plane sum
  for chi is the upper half plane sum for chi inverse, `S11TailLemma43.lower_to_upper`.
* LEAF `lemma_16_9_one_sided`, MEDIUM: Lemma 16.9 on ONE half plane for ANY nonnegative
  antitone f, with the boundary term 2 f(T) g(T) kept, against the book count.
* LEAF `bookEnv_antitone`, MEDIUM: phi decreases, the last claim of book Lemma 16.14.
* LEAF `bookEnv_integrable`, MEDIUM: phi times the zero density is integrable on the tail.
* PROVED `bookEnv_nonneg`.
* PROVED `lemma_16_9_large_side_S16`, the exact statement of the LEAF, rfl check.

AI wrote this Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor.S16LargeCount
open Real MeasureTheory LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.SplitGaussian123 LeanLab.HelfgottMajor.S11TailSplit
open LeanLab.HelfgottMajor.S11TailLemma43 LeanLab.HelfgottMajor.S16LargeSide
open LeanLab.HelfgottMajor.ZeroCount1623

/-! ### Private helpers, transplanted into this file

The proofs below are the proofs of the same statements in the later files of this branch, which
cannot be imported here because they build on this file: `S16AbelProof.abel_antitone_le_S16`,
`S16UpCount` (`filter_sum_le_bookCount_sub`, `le_of_forall_gt_of_continuousAt`,
`continuousAt_bookMain`, `up_count_le_S16`), `S16OneSided.one_sided_of_count`,
`S16EnvLow` (`H_hasDeriv`, `H_mono`, `ang`, `rE_tangent`, `arccos_ups_lower`,
`sqrt_exp_antitone_low`), `S16EnvRE.rE_mono_S16` (here one line from `rE_tangent`, so that no
`def` is introduced), `S16EnvMono.exp_E_antitone`, `S16EnvProof` (`ups_gt_one`, `ups_mono`,
`E_ge`). Only `private theorem`s, no new definition. -/

/-- PROVED. The partial summation in the proof of book Part IV, Lemma 16.9, page 431, on finite
weighted sums: strong induction on the finite set, removing the least height. -/
private theorem abel_antitone_le_hc {ι : Type*} (S : Finset ι) (h w : ι → ℝ) {T c : ℝ}
    (f U u : ℝ → ℝ)
    (hc : 0 ≤ c) (hh : ∀ i ∈ S, T < h i) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hanti : AntitoneOn f (Set.Ici T)) (hnn : ∀ t, T ≤ t → 0 ≤ f t)
    (hderiv : ∀ x, T ≤ x → HasDerivAt U (u x) x) (hucont : ContinuousOn u (Set.Ici T))
    (hu : ∀ t, T ≤ t → 0 ≤ u t)
    (hfu : IntegrableOn (fun t => f t * u t) (Set.Ioi T))
    (hcount : ∀ t, T < t → (∑ i ∈ S.filter (fun i => h i ≤ t), w i) ≤ c + (U t - U T)) :
    ∑ i ∈ S, w i * f (h i) ≤ c * f T + ∫ t in Set.Ioi T, f t * u t := by
  classical
  induction S using Finset.strongInduction generalizing T c with
  | H S ih =>
  have hint0 : ∀ {a : ℝ}, T ≤ a → 0 ≤ ∫ t in Set.Ioi a, f t * u t := by
    intro a ha
    refine setIntegral_nonneg measurableSet_Ioi (fun t ht => ?_)
    have hTt : T ≤ t := ha.trans (le_of_lt ht)
    exact mul_nonneg (hnn t hTt) (hu t hTt)
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.sum_empty]
    have := hint0 (le_refl T)
    have := mul_nonneg hc (hnn T le_rfl)
    linarith
  obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image S h hne
  set m : ℝ := h i0 with hm
  have hTm : T < m := hh i0 hi0
  set W : ℝ := ∑ i ∈ S.filter (fun i => h i ≤ m), w i with hW
  set S' : Finset ι := S.filter (fun i => ¬ h i ≤ m) with hS'
  have hWle : W ≤ c + (U m - U T) := hcount m hTm
  have hss : S' ⊂ S := Finset.filter_ssubset.mpr ⟨i0, hi0, by simp [hm]⟩
  have hsplit : ∑ i ∈ S, w i * f (h i) = W * f m + ∑ i ∈ S', w i * f (h i) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun i => h i ≤ m), hW, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_filter] at hi
    rw [le_antisymm hi.2 (hmin i hi.1)]
  have hIH := ih S' hss (T := m) (c := c + (U m - U T) - W) (by linarith)
    (fun i hi => by
      rw [hS', Finset.mem_filter] at hi
      exact lt_of_not_ge hi.2)
    (fun i hi => hw i (Finset.mem_of_subset hss.1 hi))
    (hanti.mono (Set.Ici_subset_Ici.mpr hTm.le))
    (fun t ht => hnn t (hTm.le.trans ht))
    (fun x hx => hderiv x (hTm.le.trans hx))
    (hucont.mono (Set.Ici_subset_Ici.mpr hTm.le))
    (fun t ht => hu t (hTm.le.trans ht))
    (hfu.mono_set (Set.Ioi_subset_Ioi hTm.le))
    (fun t ht => by
      have h1 := hcount t (hTm.trans ht)
      have h2 : ∑ i ∈ S.filter (fun i => h i ≤ t), w i =
          W + ∑ i ∈ S'.filter (fun i => h i ≤ t), w i := by
        rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun i => h i ≤ t))
          (fun i => h i ≤ m), hW]
        congr 1
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext i
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨⟨a, _⟩, b⟩
            exact ⟨a, b⟩
          · rintro ⟨a, b⟩
            exact ⟨⟨a, b.trans ht.le⟩, b⟩
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext i
          simp only [hS', Finset.mem_filter]
          tauto
      linarith)
  have hfuI : IntervalIntegrable (fun t => f t * u t) volume T m :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hTm.le).mpr
      (hfu.mono_set Set.Ioc_subset_Ioi_self)
  have huI : IntervalIntegrable u volume T m :=
    (hucont.mono (by
      rw [Set.uIcc_of_le hTm.le]
      exact Set.Icc_subset_Ici_self)).intervalIntegrable
  have hadd : (∫ t in T..m, f t * u t) + ∫ t in Set.Ioi m, f t * u t =
      ∫ t in Set.Ioi T, f t * u t :=
    intervalIntegral.integral_interval_add_Ioi hfu (hfu.mono_set (Set.Ioi_subset_Ioi hTm.le))
  have hU : ∫ t in T..m, u t = U m - U T :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => by
        rw [Set.uIcc_of_le hTm.le] at hx
        exact hderiv x hx.1) huI
  have hmono : ∫ t in T..m, f m * u t ≤ ∫ t in T..m, f t * u t :=
    intervalIntegral.integral_mono_on hTm.le (huI.const_mul (f m)) hfuI
      (fun x hx => mul_le_mul_of_nonneg_right
        (hanti (Set.mem_Ici.mpr hx.1) (Set.mem_Ici.mpr hTm.le) hx.2) (hu x hx.1))
  rw [intervalIntegral.integral_const_mul, hU] at hmono
  have hfm : f m ≤ f T := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hTm.le) hTm.le
  have hcf : c * f m ≤ c * f T := mul_le_mul_of_nonneg_left hfm hc
  rw [hsplit]
  nlinarith [hIH, hmono, hcf, hadd]

/-- PROVED. With N(t) the book count, half weight at the end heights, the zeros with ordinate in
(T, t] number at most N(t') - N(T) for every t' above t, for T >= 0. -/
private theorem filter_sum_le_bookCount_sub_hc {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {T t t' : ℝ} (hT : 0 ≤ T) (ht : T < t) (ht' : t < t')
    (S : Finset (UpIdx χ T)) :
    (∑ ρ ∈ S.filter (fun ρ => ρ.val.im ≤ t), (mult χ ρ.val : ℝ)) ≤
      bookCount χ t' - bookCount χ T := by
  classical
  set A := (stripZeros_finite χ T).toFinset.filter (fun ρ : ℂ => 0 ≤ ρ.im) with hA
  set A' := (stripZeros_finite χ t').toFinset.filter (fun ρ : ℂ => 0 ≤ ρ.im) with hA'
  set I := (S.filter (fun ρ => ρ.val.im ≤ t)).image (fun ρ : UpIdx χ T => ρ.val) with hI
  have hmemA : ∀ ρ ∈ A, ρ.im ≤ T ∧ 0 ≤ ρ.im ∧ ρ ∈ A' := by
    intro ρ hρ
    rw [hA, Finset.mem_filter, Set.Finite.mem_toFinset] at hρ
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hρ
    have h6 : ρ.im ≤ T := (le_abs_self _).trans h4
    refine ⟨h6, h5, ?_⟩
    rw [hA', Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨⟨h1, h2, h3, by rw [abs_of_nonneg h5]; linarith⟩, h5⟩
  have hmemI : ∀ ρ ∈ I, T < ρ.im ∧ ρ.im ≤ t ∧ ρ ∈ A' := by
    intro ρ hρ
    rw [hI, Finset.mem_image] at hρ
    obtain ⟨σ, hσ, rfl⟩ := hρ
    rw [Finset.mem_filter] at hσ
    have h5 : 0 ≤ σ.val.im := by linarith [σ.property.2.2.2]
    refine ⟨σ.property.2.2.2, hσ.2, ?_⟩
    rw [hA', Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨⟨σ.property.1, σ.property.2.1, σ.property.2.2.1,
      by rw [abs_of_nonneg h5]; linarith [hσ.2]⟩, h5⟩
  have hdisj : Disjoint A I := by
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    linarith [(hmemA ρ h1).1, (hmemI ρ h2).1]
  have hsub : A ∪ I ⊆ A' := by
    intro ρ hρ
    rcases Finset.mem_union.mp hρ with h | h
    · exact (hmemA ρ h).2.2
    · exact (hmemI ρ h).2.2
  have hw0 : ∀ ρ : ℂ, 0 ≤ halfWeight t' ρ.im * (mult χ ρ : ℝ) := by
    intro ρ
    refine mul_nonneg ?_ (Nat.cast_nonneg _)
    unfold halfWeight
    split_ifs <;> norm_num
  have h1 : ∑ ρ ∈ A ∪ I, halfWeight t' ρ.im * (mult χ ρ : ℝ) ≤ bookCount χ t' :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ρ _ _ => hw0 ρ)
  rw [Finset.sum_union hdisj] at h1
  have h2 : bookCount χ T ≤ ∑ ρ ∈ A, halfWeight t' ρ.im * (mult χ ρ : ℝ) := by
    unfold bookCount
    refine Finset.sum_le_sum (fun ρ hρ => ?_)
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    obtain ⟨h6, h5, -⟩ := hmemA ρ hρ
    unfold halfWeight
    have hne : ρ.im ≠ t' := by intro h; linarith
    by_cases h0 : ρ.im = 0
    · rw [if_pos (Or.inl h0 : ρ.im = 0 ∨ ρ.im = T),
        if_pos (Or.inl h0 : ρ.im = 0 ∨ ρ.im = t')]
    · rw [if_neg (not_or.mpr ⟨h0, hne⟩ : ¬(ρ.im = 0 ∨ ρ.im = t'))]
      split_ifs <;> norm_num
  have h3 : ∑ ρ ∈ I, halfWeight t' ρ.im * (mult χ ρ : ℝ) =
      ∑ ρ ∈ S.filter (fun ρ => ρ.val.im ≤ t), (mult χ ρ.val : ℝ) := by
    have e : ∀ ρ ∈ I, halfWeight t' ρ.im * (mult χ ρ : ℝ) = (mult χ ρ : ℝ) := by
      intro ρ hρ
      obtain ⟨h6, h7, -⟩ := hmemI ρ hρ
      have hne0 : ρ.im ≠ 0 := by intro h; linarith
      have hne : ρ.im ≠ t' := by intro h; linarith
      unfold halfWeight
      rw [if_neg (not_or.mpr ⟨hne0, hne⟩ : ¬(ρ.im = 0 ∨ ρ.im = t')), one_mul]
    rw [Finset.sum_congr rfl e, hI,
      Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
  linarith

/-- PROVED. The right limit: a bound for every t' above t passes to t when the bounding
function is continuous at t. -/
private theorem le_of_forall_gt_of_continuousAt_hc {a t : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousAt g t) (h : ∀ t', t < t' → a ≤ g t') : a ≤ g t := by
  have h1 : Filter.Tendsto g (nhdsWithin t (Set.Ioi t)) (nhds (g t)) :=
    hg.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto h1 (eventually_nhdsWithin_of_forall (fun x hx => h x hx))

/-- PROVED. bookMain is continuous at every positive height. -/
private theorem continuousAt_bookMain_hc (q : ℕ) [NeZero q] {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun x => bookMain q x) t := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  unfold bookMain
  refine ContinuousAt.mul (by fun_prop) (ContinuousAt.log (by fun_prop) ?_)
  have := Real.pi_pos
  have := Real.exp_pos 1
  positivity

/-- PROVED. The derivative of M(t) + (log t)/4, M = bookMain, is the density of P0014 display
4.35, page 41, `TailIntegral123.countDensity`, for t above 0. -/
private theorem hasDerivAt_main_add_log_hc (q : ℕ) [NeZero q] {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => bookMain q t + 0.25 * log t)
      (TailIntegral123.countDensity q x) x := by
  have h1 := Prep1121TailRepair.hasDerivAt_bookMain q hx
  have h2 := (hasDerivAt_log hx.ne').const_mul (0.25 : ℝ)
  refine HasDerivAt.congr_deriv (h1.add h2) ?_
  have e : TailIntegral123.countDensity q x =
      Prep1121TailRepair.mainDensity q x + 1 / (4 * x) := rfl
  have e3 : (0.25 : ℝ) * x⁻¹ = 1 / (4 * x) := by
    rw [one_div, mul_inv]
    ring
  rw [e, e3]

/-- PROVED. The density of display 4.35 is nonnegative for q >= 1 and t >= 100. -/
private theorem countDensity_nonneg_hc (q : ℕ) [NeZero q] {t : ℝ} (ht : 100 ≤ t) :
    0 ≤ TailIntegral123.countDensity q t := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have ht0 : 0 < t := by linarith
  have hpi := pi_le_four
  have hpi0 := pi_pos
  have hqt : t ≤ q * t := by nlinarith
  have h1 : (1 : ℝ) ≤ q * t / (2 * π) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h2 : 0 ≤ log (q * t / (2 * π)) := log_nonneg h1
  unfold TailIntegral123.countDensity
  have h3 : 0 ≤ 1 / (2 * π) * log (q * t / (2 * π)) := mul_nonneg (by positivity) h2
  have h4 : 0 ≤ 1 / (4 * t) := by positivity
  linarith

/-- PROVED from the partial summation: book Lemma 16.9, page 431, on one half plane for any
nonnegative antitone f, from any bound of the count increment of the shape
c + M(t) - M(T) + (log t - log T)/4, with the boundary term c f(T) kept. -/
private theorem one_sided_of_count_hc {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T c : ℝ} (hT : 100 ≤ T) (hc : 0 ≤ c) (f : ℝ → ℝ)
    (hanti : AntitoneOn f (Set.Ici T)) (hnn : ∀ t, T ≤ t → 0 ≤ f t)
    (hint : IntegrableOn (fun t => f t * TailIntegral123.countDensity q t) (Set.Ioi T))
    (hcount : ∀ (S : Finset (UpIdx χ T)) (t : ℝ), T < t →
      (∑ ρ ∈ S.filter (fun ρ => ρ.val.im ≤ t), (mult χ ρ.val : ℝ)) ≤
        c + ((bookMain q t + 0.25 * log t) - (bookMain q T + 0.25 * log T))) :
    Summable (fun ρ : UpIdx χ T => (mult χ ρ.val : ℝ) * f ρ.val.im) ∧
    (∑' ρ : UpIdx χ T, (mult χ ρ.val : ℝ) * f ρ.val.im) ≤
      (∫ t in Set.Ioi T, f t * TailIntegral123.countDensity q t) + c * f T := by
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hfin : ∀ S : Finset (UpIdx χ T),
      ∑ ρ ∈ S, (mult χ ρ.val : ℝ) * f ρ.val.im ≤
        (∫ t in Set.Ioi T, f t * TailIntegral123.countDensity q t) + c * f T := by
    intro S
    have h := abel_antitone_le_hc S (fun ρ : UpIdx χ T => ρ.val.im)
      (fun ρ : UpIdx χ T => (mult χ ρ.val : ℝ))
      (T := T) (c := c) f (fun t => bookMain q t + 0.25 * log t)
      (fun t => TailIntegral123.countDensity q t) hc
      (fun ρ _ => ρ.property.2.2.2) (fun ρ _ => Nat.cast_nonneg _) hanti hnn
      (fun x hx => hasDerivAt_main_add_log_hc q (by linarith))
      (Prep1121TailRepair.continuousOn_countDensity q hT1)
      (fun t ht => countDensity_nonneg_hc q (hT.trans ht)) hint
      (fun t ht => hcount S t ht)
    exact h.trans (le_of_eq (add_comm _ _))
  have hnn' : 0 ≤ fun ρ : UpIdx χ T => (mult χ ρ.val : ℝ) * f ρ.val.im := by
    intro ρ
    exact mul_nonneg (Nat.cast_nonneg _) (hnn _ ρ.property.2.2.2.le)
  exact ⟨summable_of_sum_le hnn' hfin, Real.tsum_le_of_sum_le hnn' hfin⟩

/-! ### The decreasing majorant of display 16.34 -/

/-- PROVED. Derivative of H_c(x) = ((x - c) sin x - cos x) / cos^2 x. -/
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

/-- LEAF: book Part IV, Lemma 16.14, page 437, last claim, proof on pages 438 and 439: the
function phi of display 16.34 is decreasing for t >= T when T >= max(4 pi abs delta, 40). MEDIUM.
Route in the book: for t >= (2 pi delta)^2 the min is 1 and E is increasing; below that,
(log(sqrt t e^(- E(r) t)))' = 1/(2t) - g'(t) with g'(t) t >= 0.11198 t^2 / (pi delta)^2 > 1/2,
`BookL1614.decreasing_step`; 1 + 5.6/t decreases. Numerics: the slope of log phi is negative on
201 values of delta from 10^(-4) to 10^6 and 400 heights each. -/
theorem bookEnv_antitone (δ T : ℝ) (hδ : δ ≠ 0) (hT : max (4 * π * |δ|) 40 ≤ T) :
    AntitoneOn (bookEnv δ) (Set.Ici T) := by
  exact bookEnv_antitone_hc δ T hδ hT

/-- LEAF: book Part IV, Lemma 16.14, page 437, displays 16.35 and 16.36 at c = 0, finiteness
only: phi of display 16.34 times the zero density log(q t / 2 pi) / 2 pi + 1/(4t) is integrable
on (T, oo), T >= max(4 pi abs delta, 40). MEDIUM. Route: phi is measurable, and by
`bookEnv_antitone` and E(r) t >= E(r(T)) t for t >= T it is at most a constant times
e^(- c t) with c = E(T / (pi delta)^2) > 0, while the density is at most q t. -/
theorem bookEnv_integrable (q : ℕ) [NeZero q] (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π * |δ|) 40 ≤ T) :
    IntegrableOn (fun t => bookEnv δ t * TailIntegral123.countDensity q t) (Set.Ioi T) := by
  exact bookEnv_integrable_hc q δ T hδ hT

/-- PROVED. The function phi of display 16.34 is nonnegative for t above 0. -/
theorem bookEnv_nonneg (δ : ℝ) {t : ℝ} (ht : 0 < t) : 0 ≤ bookEnv δ t := by
  unfold bookEnv
  have h1 : 0 ≤ 1 + 5.6 / t := by positivity
  have h2 : 0 ≤ min 1 (sqrt t / (2 * π * |δ|)) := le_min zero_le_one (by positivity)
  have h3 : 0 ≤ sqrt (2 * π) := sqrt_nonneg _
  exact mul_nonneg (mul_nonneg h1 (mul_nonneg h3 h2)) (exp_pos _).le

/-- PROVED. For delta below 0 the large side of the tail is its upper half plane: a sum over
the zeros of chi above T is the indicator sum over the large side. P0014 page 41. -/
theorem large_hasSum_of_neg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {δ T : ℝ}
    (hδ : δ < 0) (hT0 : 0 ≤ T) (f : ℝ → ℝ) (a : ℝ)
    (h : HasSum (fun ρ : UpIdx χ T => (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im) a) :
    HasSum (fun ρ : TailIdx χ T => Set.indicator (largeSide χ δ T)
      (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) * f |ρ.val.im|) ρ) a := by
  rw [← hasSum_subtype_iff_indicator]
  let e : ↥(largeSide χ δ T) ≃ UpIdx χ T :=
    { toFun := fun x => ⟨x.val.val, x.val.property.1, x.val.property.2.1, x.val.property.2.2.1, by
        have h1 : δ * x.val.val.im < 0 := x.property.2
        have h2 : T < |x.val.val.im| := x.val.property.2.2.2
        have h3 : 0 < x.val.val.im := by
          by_contra hc
          push_neg at hc
          have := mul_nonneg_of_nonpos_of_nonpos hδ.le hc
          linarith
        rwa [abs_of_pos h3] at h2⟩
      invFun := fun y => ⟨⟨y.val, y.property.1, y.property.2.1, y.property.2.2.1,
        lt_abs.mpr (Or.inl y.property.2.2.2)⟩, show δ ≠ 0 ∧ δ * y.val.im < 0 from ⟨hδ.ne,
          mul_neg_of_neg_of_pos hδ (lt_of_le_of_lt hT0 y.property.2.2.2)⟩⟩
      left_inv := fun x => by rfl
      right_inv := fun y => by rfl }
  rw [← e.hasSum_iff] at h
  convert h using 1 <;> try with_reducible_and_instances rfl
  funext x
  have h1 : δ * x.val.val.im < 0 := x.property.2
  have h3 : 0 < x.val.val.im := by
    by_contra hc
    push_neg at hc
    have := mul_nonneg_of_nonpos_of_nonpos hδ.le hc
    linarith
  change (ZeroCount1623.mult χ x.val.val : ℝ) * f |x.val.val.im| =
    (ZeroCount1623.mult χ x.val.val : ℝ) * f x.val.val.im
  rw [abs_of_pos h3]

/-- PROVED. For delta above 0 the large side of the tail is its lower half plane, and by
conjugation, `S11TailLemma43.lower_to_upper`, a sum over the zeros of chi inverse above T is the
indicator sum over the large side for chi. P0014 page 41, the reflection behind display 4.33. -/
theorem large_hasSum_of_pos {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {δ T : ℝ}
    (hδ : 0 < δ) (hT0 : 0 ≤ T) (f : ℝ → ℝ) (a : ℝ)
    (h : HasSum (fun ρ : UpIdx χ⁻¹ T => (ZeroCount1623.mult χ⁻¹ ρ.val : ℝ) * f ρ.val.im) a) :
    HasSum (fun ρ : TailIdx χ T => Set.indicator (largeSide χ δ T)
      (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) * f |ρ.val.im|) ρ) a := by
  have hd := lower_to_upper χ hT0 f a h
  rw [← hasSum_subtype_iff_indicator]
  let e : ↥(largeSide χ δ T) ≃ ↥(downSet χ T) :=
    { toFun := fun x => ⟨x.val.val, x.val.property.1, x.val.property.2.1, x.val.property.2.2.1, by
        have h1 : δ * x.val.val.im < 0 := x.property.2
        have h2 : T < |x.val.val.im| := x.val.property.2.2.2
        have h3 : x.val.val.im < 0 := by
          by_contra hc
          push_neg at hc
          have := mul_nonneg hδ.le hc
          linarith
        rw [abs_of_neg h3] at h2
        show x.val.val.im < -T
        linarith⟩
      invFun := fun y => ⟨⟨y.val, y.property.1, y.property.2.1, y.property.2.2.1,
        lt_abs.mpr (Or.inr (by
          have h5 : y.val.im < -T := y.property.2.2.2
          linarith))⟩, show δ ≠ 0 ∧ δ * y.val.im < 0 from ⟨hδ.ne', by
          have h5 : y.val.im < -T := y.property.2.2.2
          exact mul_neg_of_pos_of_neg hδ (by linarith)⟩⟩
      left_inv := fun x => by rfl
      right_inv := fun y => by rfl }
  rw [← e.hasSum_iff] at hd
  exact hd

end LeanLab.HelfgottMajor.S16LargeCount

