module

public import LeanLab.HelfgottMajor.S11TailFinal
public import LeanLab.HelfgottMajor.SPLIT_S16LargeSide_820

/-!
S16 large side unit, the large half plane of P0014, Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897v4, Lemma 4.5,
page 41, displays 4.33 to 4.35.

WHY A NEW ROUTE. The printed proof sums the envelope 4.226 f of display 4.34 by Lemma 4.3,
page 38, whose decreasing clause drops the boundary term 2 f(y) g(y) of the partial summation.
The book, Part IV draft of 2020-04-01, Lemma 16.9 page 431, has the same slip. With the boundary
term kept, the envelope of Corollary 3.2 overshoots the sealed budget by a factor up to 3.5, and
display 3.1 of Theorem 3.1 by up to 1.67, see notes/fable-20261129/HelfgottMajor-S16-large-side.md.
The route here uses the sharp pointwise bound of the book, Theorem 15.1, display 15.1, page 380,
whose constant is sqrt(2 pi) min(1, sqrt t / (2 pi abs delta)) in place of 4.226, and it keeps
the boundary term. Then the sealed budget holds with margin for every primitive character:
the left side is at most 0.946 of the right side for q at least 3 with the book count, and at
most 0.875 for q = 1 with the count of Trudgian 2012; there is no primitive character mod 2.
For q = 1 the book count alone is NOT enough: ratio 1.18 at delta 2.93, T 115.8.

Contents, with phi = `bookEnv` the function of the book, display 16.34 at c0 = 5.6:
* LEAF `book_theorem_15_1`, HARD: Theorem 15.1, display 15.1, sigma in [0, 1], verbatim.
* LEAF `lemma_16_9_large_side`, MEDIUM: Lemma 16.9 on one half plane for phi, boundary term
  kept, against the book count ZeroCount1623.book_zero_count.
* LEAF `lemma_16_9_large_side_zeta`, MEDIUM: the same for q = 1 against the count of the book,
  display 3.62 with the first line of 3.63, Trudgian 2012.
* LEAF `small_bound_zero_shift`, EASY: at delta = 0 the small side allowance fits the budget.
* PROVED `bookEnv_ge`, `large_side_pointwise`, `large_mass_le_env_sum`, `not_primitive_mod_two`.

AI wrote this Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor.S16LargeSide
open Real MeasureTheory LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.SplitGaussian123 LeanLab.HelfgottMajor.S11TailSplit
open LeanLab.HelfgottMajor.S11TailLemma43 LeanLab.HelfgottMajor.ZeroCount1623

/-- The decreasing majorant of the book, Part IV, Lemma 16.14, display 16.34, page 437, at
c0 = 5.6, the constant c_sigma of Theorem 15.1 for sigma in [0, 1]:
phi(t) = (1 + 5.6/t) sqrt(2 pi) min(1, sqrt t / (2 pi abs delta)) e^(- E(r) t),
r = t / (pi delta)^2, with E the function of display 15.2, `BookE.E`. -/
noncomputable def bookEnv (δ t : ℝ) : ℝ :=
  (1 + 5.6 / t) * (sqrt (2 * π) * min 1 (sqrt t / (2 * π * |δ|))) *
    exp (-BookE.E (t / (π * δ) ^ 2) * t)

/-- LEAF: book Part IV, Theorem 15.1, display 15.1, page 380, for sigma in [0, 1]. HARD.
If delta is nonzero, sgn delta differs from sgn t and abs t >= max(4 pi abs delta, 40), then
abs F_delta(sigma + i t) <= (1 + 5.6/abs t) sqrt(2 pi) abs t^(sigma - 1/2) /
max(sqrt abs t, 2 pi abs delta)^sigma times e^(- E(r) abs t), r = abs t / (pi delta)^2.
Proof in the book: chapter 15, the saddle point method for the parabolic cylinder function.
Numerics: true norm over bound between 0.51 and 0.95 on 16 pairs, delta 0.01 to 6. -/
theorem book_theorem_15_1 (δ : ℝ) (s : ℂ) (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1)
    (hδ : δ ≠ 0) (hsgn : δ * s.im < 0) (ht : max (4 * π * |δ|) 40 ≤ |s.im|) :
    ‖gaussianMellin δ s‖ ≤
      (1 + 5.6 / |s.im|) *
        (sqrt (2 * π) * |s.im| ^ (s.re - 1 / 2) / (max (sqrt |s.im|) (2 * π * |δ|)) ^ s.re) *
        exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) := by
  rcases lt_or_gt_of_ne hδ with hneg | hpos
  · have hi : 0 < s.im := by
      by_contra! h
      exact hsgn.not_ge (mul_nonneg_of_nonpos_of_nonpos hneg.le h)
    rw [abs_of_pos hi] at ht ⊢
    exact S16Split820.opposite_mellin_positive δ s hσ0 hσ1 hneg ht
  · have hi : s.im < 0 := by
      by_contra! h
      exact hsgn.not_ge (mul_nonneg hpos.le h)
    have hc : max (4 * π * |-δ|) 40 ≤ (starRingEnd ℂ s).im := by
      simpa only [abs_neg, Complex.conj_im, abs_of_neg hi] using ht
    have h := S16Split820.opposite_mellin_positive (-δ) (starRingEnd ℂ s) (by simpa using hσ0) (by simpa using hσ1)
      (neg_neg_of_pos hpos) hc
    have hn := congrArg norm (Decomp511b.twisted_mellin_conjugate δ s)
    rw [Complex.norm_conj] at hn
    simpa only [← hn, Complex.conj_re, Complex.conj_im, abs_neg, abs_of_neg hi,
      mul_neg, neg_sq] using h

/-! ### Private helpers for `lemma_16_9_large_side`, transplanted into this file

The theorems below are the proofs of `S16LargeCount.lean` (on main), copied here verbatim with
the suffix `_s16` on the four public names and the leaf `lemma_16_9_one_sided` renamed
`lemma_16_9_one_sided_s16`. They cannot be imported: `S16LargeCount` imports this file, and
`S16LargeCount` itself records them as transplanted from `S16AbelProof`, `S16UpCount`,
`S16OneSided`, `S16EnvLow`, `S16EnvRE`, `S16EnvMono` and `S16EnvProof` on the same branch. The
only unproved input in the chain is the cited count `ZeroCount1623.book_zero_count`. -/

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
theorem bookEnv_antitone_s16 (δ T : ℝ) (hδ : δ ≠ 0) (hT : max (4 * π * |δ|) 40 ≤ T) :
    AntitoneOn (bookEnv δ) (Set.Ici T) := by
  exact bookEnv_antitone_hc δ T hδ hT


/-- LEAF: book Part IV, Lemma 16.14, page 437, displays 16.35 and 16.36 at c = 0, finiteness
only: phi of display 16.34 times the zero density log(q t / 2 pi) / 2 pi + 1/(4t) is integrable
on (T, oo), T >= max(4 pi abs delta, 40). MEDIUM. Route: phi is measurable, and by
`bookEnv_antitone_s16` and E(r) t >= E(r(T)) t for t >= T it is at most a constant times
e^(- c t) with c = E(T / (pi delta)^2) > 0, while the density is at most q t. -/
theorem bookEnv_integrable_s16 (q : ℕ) [NeZero q] (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π * |δ|) 40 ≤ T) :
    IntegrableOn (fun t => bookEnv δ t * TailIntegral123.countDensity q t) (Set.Ioi T) := by
  exact bookEnv_integrable_hc q δ T hδ hT


/-- PROVED. The function phi of display 16.34 is nonnegative for t above 0. -/
theorem bookEnv_nonneg_s16 (δ : ℝ) {t : ℝ} (ht : 0 < t) : 0 ≤ bookEnv δ t := by
  unfold bookEnv
  have h1 : 0 ≤ 1 + 5.6 / t := by positivity
  have h2 : 0 ≤ min 1 (sqrt t / (2 * π * |δ|)) := le_min zero_le_one (by positivity)
  have h3 : 0 ≤ sqrt (2 * π) := sqrt_nonneg _
  exact mul_nonneg (mul_nonneg h1 (mul_nonneg h3 h2)) (exp_pos _).le

/-- PROVED. For delta below 0 the large side of the tail is its upper half plane: a sum over
the zeros of chi above T is the indicator sum over the large side. P0014 page 41. -/
theorem large_hasSum_of_neg_s16 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {δ T : ℝ}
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
theorem large_hasSum_of_pos_s16 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {δ T : ℝ}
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


/-! ### Tail integrals of shifted exponentials

Book Part IV, pages 437 to 439: the pieces of Lemma 16.12 that are integrations only. -/

private theorem integral_exp_shift (c T : ℝ) (hc : 0 < c) :
    (∫ t in Set.Ioi T, exp (-c * (t - T))) = 1 / c := by
  have h : (fun t : ℝ => exp (-c * (t - T))) =
      fun t => exp (c * T) * exp ((-c) * t) := by
    funext t
    rw [← exp_add]
    congr 1
    ring
  rw [h, integral_const_mul, integral_exp_mul_Ioi (by linarith) T]
  have h1 : -Real.exp ((-c) * T) / (-c) = Real.exp ((-c) * T) / c := by
    rw [neg_div_neg_eq]
  rw [h1, ← mul_div_assoc, ← exp_add, show c * T + -c * T = 0 by ring, exp_zero]

private theorem integrableOn_exp_shift (c T : ℝ) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => exp (-c * (t - T))) (Set.Ioi T) := by
  have h : IntegrableOn (fun t : ℝ => exp ((-c) * t)) (Set.Ioi T) :=
    integrableOn_exp_mul_Ioi (by linarith) T
  refine (h.const_mul (exp (c * T))).congr ?_
  filter_upwards with t
  rw [← exp_add]
  congr 1
  ring

private theorem mul_exp_neg_le (c s : ℝ) (hc : 0 < c) :
    s * exp (-c * s) ≤ 2 / (exp 1 * c) * exp (-c * s / 2) := by
  have h := Real.mul_exp_neg_le_exp_neg_one (c * s / 2)
  have h2 : s * exp (-c * s / 2) ≤ 2 * exp (-1) / c := by
    have hm := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2 / c by positivity)
    calc s * exp (-c * s / 2) = (2 / c) * ((c * s / 2) * exp (-(c * s / 2))) := by
          field_simp
      _ ≤ (2 / c) * exp (-1) := hm
      _ = 2 * exp (-1) / c := by ring
  have hd : (0 : ℝ) < exp (-c * s / 2) := exp_pos _
  have h3 : s * exp (-c * s) = (s * exp (-c * s / 2)) * exp (-c * s / 2) := by
    rw [mul_assoc, ← exp_add]
    congr 2
    ring
  have h4 : 2 / (exp 1 * c) = 2 * exp (-1) / c := by
    rw [exp_neg, inv_eq_one_div]
    field_simp
  rw [h3, h4]
  exact mul_le_mul_of_nonneg_right h2 hd.le

/-- PROVED. `√(t/T) ≤ e^((t-T)/(2T))` for `0 < T ≤ t`, from `log x ≤ x - 1`. -/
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

/-- PROVED. Book Part IV, Lemma 16.12 as applied on pages 437 to 439: the integral of the
majorant `phi = bookEnv δ` of display 16.34 against the zero density of display 4.35 is at most
`phi T (log(qT/2π)/R + (4/e)/(T R²)) / (2π) + phi T/(4 T R)`, with the rate `R = rateInv` of
Lemma 16.12. The book's `1` in place of `4/e` needs the exact `∫ s e^(-Rs) = 1/R²` over `(T, oo)`;
`mul_exp_neg_le` gives `4/e` from `s e^(-Rs) ≤ (2/(eR)) e^(-Rs/2)` instead, which needs no
substitution lemma over `Ioi T` and costs below `10^(-3)` of the budget of Lemma 4.5. -/
private theorem bookEnv_tail_le_s16 (q : ℕ) [NeZero q] (δ T R : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) (hR0 : 0 < R)
    (hR : R = arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2 -
      (if T < (2 * π * δ) ^ 2 then 1 / (2 * T) else 0)) :
    (∫ t in Set.Ioi T, bookEnv δ t * TailIntegral123.countDensity q t) ≤
      bookEnv δ T * ((log (q * T / (2 * π)) / R + 4 / exp 1 / (T * R ^ 2)) / (2 * π) +
        1 / (4 * T * R)) := by
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hT4 : 4 * π ^ 2 * |δ| ≤ T := (le_max_left _ _).trans hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hpi1 : (1 : ℝ) ≤ π := le_of_lt (by linarith [pi_gt_three])
  have h4 : 4 * π * |δ| ≤ T := by
    have : 4 * π * |δ| ≤ 4 * π ^ 2 * |δ| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg δ)
      nlinarith
    linarith
  have i1 : IntegrableOn (fun t : ℝ => exp (-R * (t - T))) (Set.Ioi T) :=
    integrableOn_exp_shift R T hR0
  have i2 : IntegrableOn (fun t : ℝ => exp (-R * (t - T) / 2)) (Set.Ioi T) := by
    refine (integrableOn_exp_shift (R / 2) T (by linarith)).congr ?_
    filter_upwards with t
    congr 1
    ring
  have int2 : (∫ t in Set.Ioi T, exp (-R * (t - T) / 2)) = 2 / R := by
    have e : (∫ t in Set.Ioi T, exp (-R * (t - T) / 2)) =
        ∫ t in Set.Ioi T, exp (-(R / 2) * (t - T)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      congr 1
      ring
    rw [e, integral_exp_shift (R / 2) T (by linarith)]
    field_simp
  set H : ℝ → ℝ := fun t => (1 / (2 * π)) * log (q * T / (2 * π)) * exp (-R * (t - T)) +
      (1 / (2 * π)) * (1 / T) * (2 / (exp 1 * R)) * exp (-R * (t - T) / 2) +
      (1 / (4 * T)) * exp (-R * (t - T)) with hH
  have iA : IntegrableOn (fun t : ℝ => (1 / (2 * π)) * log (q * T / (2 * π)) *
      exp (-R * (t - T))) (Set.Ioi T) := i1.const_mul _
  have iB : IntegrableOn (fun t : ℝ => (1 / (2 * π)) * (1 / T) * (2 / (exp 1 * R)) *
      exp (-R * (t - T) / 2)) (Set.Ioi T) := i2.const_mul _
  have iC : IntegrableOn (fun t : ℝ => (1 / (4 * T)) * exp (-R * (t - T))) (Set.Ioi T) :=
    i1.const_mul _
  have iH : IntegrableOn H (Set.Ioi T) := by
    rw [hH]
    exact (iA.add iB).add iC
  have intA : (∫ t in Set.Ioi T, (1 / (2 * π)) * log (q * T / (2 * π)) * exp (-R * (t - T))) =
      (1 / (2 * π)) * log (q * T / (2 * π)) * (1 / R) := by
    rw [integral_const_mul, integral_exp_shift R T hR0]
  have intB : (∫ t in Set.Ioi T, (1 / (2 * π)) * (1 / T) * (2 / (exp 1 * R)) *
      exp (-R * (t - T) / 2)) = (1 / (2 * π)) * (1 / T) * (2 / (exp 1 * R)) * (2 / R) := by
    rw [integral_const_mul, int2]
  have intC : (∫ t in Set.Ioi T, (1 / (4 * T)) * exp (-R * (t - T))) =
      (1 / (4 * T)) * (1 / R) := by
    rw [integral_const_mul, integral_exp_shift R T hR0]
  have intH : (∫ t in Set.Ioi T, H t) =
      (1 / (2 * π)) * log (q * T / (2 * π)) * (1 / R) +
        (1 / (2 * π)) * (1 / T) * (2 / (exp 1 * R)) * (2 / R) +
        (1 / (4 * T)) * (1 / R) := by
    have e : H = (fun t : ℝ => (1 / (2 * π)) * log (q * T / (2 * π)) * exp (-R * (t - T))) +
        (fun t : ℝ => (1 / (2 * π)) * (1 / T) * (2 / (exp 1 * R)) * exp (-R * (t - T) / 2)) +
        (fun t : ℝ => (1 / (4 * T)) * exp (-R * (t - T))) := by
      rw [hH]
      rfl
    rw [e, integral_add' (iA.add iB) iC, integral_add' iA iB, intA, intB, intC]
  have hmaj : ∀ t ∈ Set.Ioi T,
      bookEnv δ t * TailIntegral123.countDensity q t ≤ bookEnv δ T * H t := by
    intro t ht
    have htT : T ≤ t := le_of_lt ht
    have hm := bookEnv_le_majorant δ T R hδ hT0 hR htT
    have hd := countDensity_le_majorant (q := q) hT0 htT
    have hd0 : (0 : ℝ) ≤ TailIntegral123.countDensity q t :=
      countDensity_nonneg_hc q (hT100.trans htT)
    have hm0 : (0 : ℝ) ≤ bookEnv δ T * exp (-R * (t - T)) := by
      have := bookEnv_nonneg_s16 δ hT0
      positivity
    have hsplit := mul_exp_neg_le R (t - T) hR0
    have hstep : bookEnv δ t * TailIntegral123.countDensity q t ≤
        (bookEnv δ T * exp (-R * (t - T))) *
          ((1 / (2 * π)) * (log (q * T / (2 * π)) + (t - T) / T) + 1 / (4 * T)) :=
      mul_le_mul hm hd hd0 hm0
    have hkey : (bookEnv δ T * exp (-R * (t - T))) *
          ((1 / (2 * π)) * (log (q * T / (2 * π)) + (t - T) / T) + 1 / (4 * T)) ≤
        bookEnv δ T * ((1 / (2 * π)) * log (q * T / (2 * π)) * exp (-R * (t - T)) +
          (1 / (2 * π)) * (1 / T) * (2 / (exp 1 * R)) * exp (-R * (t - T) / 2) +
          (1 / (4 * T)) * exp (-R * (t - T))) := by
      have h1 : (0 : ℝ) < bookEnv δ T := bookEnv_pos_s16 δ hδ hT0
      have hb : (1 / (2 * π)) * (1 / T) * ((t - T) * exp (-R * (t - T))) ≤
          (1 / (2 * π)) * (1 / T) * (2 / (exp 1 * R)) * exp (-R * (t - T) / 2) := by
        have h := mul_exp_neg_le R (t - T) hR0
        calc (1 / (2 * π)) * (1 / T) * ((t - T) * exp (-R * (t - T)))
            ≤ (1 / (2 * π)) * (1 / T) * ((2 / (exp 1 * R)) * exp (-R * (t - T) / 2)) :=
              mul_le_mul_of_nonneg_left h (by positivity)
          _ = (1 / (2 * π)) * (1 / T) * (2 / (exp 1 * R)) * exp (-R * (t - T) / 2) := by ring
      have hb' := mul_le_mul_of_nonneg_left hb h1.le
      have hEq : (bookEnv δ T * exp (-R * (t - T))) *
            ((1 / (2 * π)) * (log (q * T / (2 * π)) + (t - T) / T) + 1 / (4 * T)) =
          bookEnv δ T * ((1 / (2 * π)) * log (q * T / (2 * π)) * exp (-R * (t - T)) +
            (1 / (2 * π)) * (1 / T) * ((t - T) * exp (-R * (t - T))) +
            (1 / (4 * T)) * exp (-R * (t - T))) := by ring
      rw [hEq]
      linarith [hb']
    rw [hH]
    exact le_trans hstep hkey
  have hI : IntegrableOn (fun t : ℝ => bookEnv δ t * TailIntegral123.countDensity q t)
      (Set.Ioi T) :=
    bookEnv_integrable_s16 q δ T hδ (max_le h4 (by linarith))
  have hmono := setIntegral_mono_on hI (iH.const_mul (bookEnv δ T)) measurableSet_Ioi hmaj
  have harith : (1 / (2 * π)) * log (q * T / (2 * π)) * (1 / R) +
      (1 / (2 * π)) * (1 / T) * (2 / (exp 1 * R)) * (2 / R) +
      (1 / (4 * T)) * (1 / R) =
      (log (q * T / (2 * π)) / R + 4 / exp 1 / (T * R ^ 2)) / (2 * π) + 1 / (4 * T * R) := by
    have hp : (0 : ℝ) < exp 1 := exp_pos _
    have hT1 : (0 : ℝ) < T := hT0
    field_simp
    ring
  calc (∫ t in Set.Ioi T, bookEnv δ t * TailIntegral123.countDensity q t)
      ≤ ∫ t in Set.Ioi T, bookEnv δ T * H t := hmono
    _ = bookEnv δ T * ∫ t in Set.Ioi T, H t := by rw [integral_const_mul]
    _ = bookEnv δ T * ((log (q * T / (2 * π)) / R + 4 / exp 1 / (T * R ^ 2)) / (2 * π) +
          1 / (4 * T * R)) := by rw [intH, harith]

/-- PROVED. P0014 page 41, display 4.36, from below: the exponential tail integral of display
4.35 is at least e^(-0.1598 T) log(q T / 2 pi) / (2 pi 0.1598), for T >= 100. Transplanted from
`S16LargeNumeric.expTail_lower` (that file imports this one). The density is at
least log(q T / 2 pi) / 2 pi on (T, oo), and the integral of e^(-0.1598 t) over (T, oo) is
e^(-0.1598 T) / 0.1598, Mathlib `integral_exp_mul_Ioi`. -/
theorem expTail_lower_s16 (q : ℕ) [NeZero q] (T : ℝ) (hT : 100 ≤ T) :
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

/-- PROVED. Transplanted from `S16LargeNumeric` (which imports this file), originally
`S16GaussTail.hasDerivAt_K` (a later pass in the same folder, which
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
theorem gaussTail_lower_s16 (q : ℕ) [NeZero q] (δ T : ℝ) (hδ : δ ≠ 0)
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

/-! ### Private helpers for `small_bound_zero_shift`, transplanted into this file

The theorems below are the proofs of `S16SmallBound.lean` (on main, fully proved), copied here
verbatim with the suffix `_s16` on the five public names. They cannot be imported:
`S16SmallBound` imports this file. Three extra `open`s above (`MeasureTheory`,
`S11TailLemma43`, `ZeroCount1623`) were needed for the two transplanted blocks. -/

/-- PROVED. e^(-50) is at most 2^(-50), since e is at least 2. -/
theorem exp_neg_50_le_s16 : exp (-50) ≤ 1 / 2 ^ 50 := by
  have h2 : (2 : ℝ) ≤ exp 1 := by
    have := add_one_le_exp (1 : ℝ)
    linarith
  have h : (2 : ℝ) ^ 50 ≤ exp 50 := by
    have e : exp 50 = exp 1 ^ 50 := by
      rw [← exp_nat_mul]
      norm_num
    rw [e]
    exact pow_le_pow_left₀ (by norm_num) h2 50
  rw [exp_neg, one_div]
  exact inv_anti₀ (by positivity) h

/-- PROVED. P0014 display 3.3, page 10, against display 4.34, page 41: the majorant
e^(pi/2) (sqrt t + 2 pi^(3/2) abs delta) e^(- pi t / 4) / 2 is at most 10^(-9) e^(-0.1598 t)
for t at least max(4 pi^2 abs delta, 100). -/
theorem smallEnv_le_exp_s16 (δ : ℝ) {t : ℝ} (ht : 100 ≤ t) (h4 : 4 * π ^ 2 * |δ| ≤ t) :
    smallEnv δ t ≤ 1 / 10 ^ 9 * exp (-0.1598 * t) := by
  have ht0 : 0 < t := by linarith
  rw [S11TailSmallProofs.smallEnv_eq δ ht0]
  have hs : sqrt t ≤ 4 * exp (0.06 * t) := by
    have h := S11TailSmallProofs.sqrt_le_exp (t / 10) (by positivity)
    have e : sqrt t = sqrt 10 * sqrt (t / 10) := by
      rw [← sqrt_mul (by norm_num)]
      congr 1
      ring
    have h10 : sqrt 10 ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have e2 : exp (0.6 * (t / 10)) = exp (0.06 * t) := by
      congr 1
      ring
    rw [e, ← e2]
    exact mul_le_mul h10 h (sqrt_nonneg _) (by norm_num)
  have he12 : exp (0.06 * t) * exp (0.06 * t) = exp (0.12 * t) := by
    rw [← exp_add]
    congr 1
    ring
  have he6 : exp (0.06 * t) ≤ exp (0.12 * t) := exp_le_exp.mpr (by linarith)
  have hp6 := exp_pos (0.06 * t)
  have hs0 := sqrt_nonneg t
  have ht16 : t ≤ 16 * exp (0.12 * t) := by
    have hsq : sqrt t * sqrt t = t := mul_self_sqrt ht0.le
    have hmul : sqrt t * sqrt t ≤ (4 * exp (0.06 * t)) * (4 * exp (0.06 * t)) :=
      mul_le_mul hs hs hs0 (by positivity)
    calc t = sqrt t * sqrt t := hsq.symm
      _ ≤ (4 * exp (0.06 * t)) * (4 * exp (0.06 * t)) := hmul
      _ = 16 * (exp (0.06 * t) * exp (0.06 * t)) := by ring
      _ = _ := by rw [he12]
  have hpi1 : (1 : ℝ) ≤ π := by
    have := pi_gt_three
    linarith
  have hpow : π ^ ((3 : ℝ) / 2) ≤ π ^ 2 := by
    have h := rpow_le_rpow_of_exponent_le hpi1 (by norm_num : (3 : ℝ) / 2 ≤ 2)
    rwa [rpow_two] at h
  have hd0 : 0 ≤ |δ| := abs_nonneg δ
  have hδt : 2 * π ^ ((3 : ℝ) / 2) * |δ| ≤ t := by
    have h1 : 2 * π ^ ((3 : ℝ) / 2) * |δ| ≤ 2 * π ^ 2 * |δ| := by
      apply mul_le_mul_of_nonneg_right _ hd0
      linarith
    have h2 : 0 ≤ π ^ 2 * |δ| := by positivity
    linarith
  have hsum : sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ| ≤ 20 * exp (0.12 * t) := by linarith
  have hpi : exp (π / 2) ≤ 8 := by
    have h1 : π / 2 ≤ 2 := by
      have := pi_le_four
      linarith
    have h2 : exp 2 ≤ 8 := by
      have e : exp 2 = exp 1 ^ 2 := by
        rw [← exp_nat_mul]
        norm_num
      rw [e]
      have h9 := exp_one_lt_d9
      have hp := exp_pos 1
      nlinarith
    exact (exp_le_exp.mpr h1).trans h2
  have hsplit : exp (-(π / 4) * t) ≤ exp (-0.12 * t) * (exp (-50) * exp (-0.1598 * t)) := by
    rw [← exp_add, ← exp_add]
    apply exp_le_exp.mpr
    have hp := pi_gt_d2
    have h3 : 3.14 / 4 * t ≤ π / 4 * t := by
      apply mul_le_mul_of_nonneg_right _ ht0.le
      linarith
    linarith
  have h50 := exp_neg_50_le_s16
  have he : exp (0.12 * t) * exp (-0.12 * t) = 1 := by
    rw [← exp_add, show 0.12 * t + -0.12 * t = 0 by ring, exp_zero]
  have hE := exp_pos (-0.1598 * t)
  have hp2 := exp_pos (π / 2)
  have hc0 : 0 ≤ 2 * π ^ ((3 : ℝ) / 2) * |δ| := by positivity
  calc exp (π / 2) / 2 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) * exp (-(π / 4) * t)
      ≤ 8 / 2 * (20 * exp (0.12 * t)) *
          (exp (-0.12 * t) * (exp (-50) * exp (-0.1598 * t))) := by
        gcongr
    _ = 80 * (exp (0.12 * t) * exp (-0.12 * t)) * exp (-50) * exp (-0.1598 * t) := by ring
    _ = 80 * exp (-50) * exp (-0.1598 * t) := by rw [he]; ring
    _ ≤ 80 * (1 / 2 ^ 50) * exp (-0.1598 * t) := by gcongr
    _ ≤ 1 / 10 ^ 9 * exp (-0.1598 * t) := by
        apply mul_le_mul_of_nonneg_right _ hE.le
        norm_num

/-- PROVED. P0014 display 4.26, page 38, against display 4.35, page 41: for q at least 1 and
T at least 100 the error 0.15 log(q T) + 3.389 of the book count is at most 20 times the main
density log(q T / 2 pi) / 2 pi, which is nonnegative. -/
theorem bookError_le_mainDensity_s16 (q : ℕ) [NeZero q] {T : ℝ} (hT : 100 ≤ T) :
    ZeroCount1623.bookError q T ≤ 20 * Prep1121TailRepair.mainDensity q T ∧
      0 ≤ Prep1121TailRepair.mainDensity q T := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hT0 : 0 < T := by linarith
  have hqT : (64 : ℝ) ≤ q * T := by nlinarith
  have hL : 6 * log 2 ≤ log (q * T) := by
    have h64 : (2 : ℝ) ^ 6 = 64 := by norm_num
    have h : log ((2 : ℝ) ^ 6) ≤ log (q * T) := log_le_log (by norm_num) (by linarith)
    rw [log_pow] at h
    norm_num at h
    linarith
  have h2pi : log (2 * π) ≤ 3 * log 2 := by
    have h8 : (2 : ℝ) ^ 3 = 8 := by norm_num
    have hp4 := pi_le_four
    have h : log (2 * π) ≤ log ((2 : ℝ) ^ 3) := log_le_log (by positivity) (by linarith)
    rw [log_pow] at h
    norm_num at h
    linarith
  have e : log (q * T / (2 * π)) = log (q * T) - log (2 * π) :=
    log_div (by positivity) (by positivity)
  have hl2 := log_two_gt_d9
  have hl2' := log_two_lt_d9
  have hpi := pi_lt_d2
  have hpi0 := pi_pos
  have hA : 2 ≤ log (q * T) - log (2 * π) := by linarith
  have hc : (10 : ℝ) / 63 ≤ 1 / (2 * π) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have h1 : (10 : ℝ) / 63 * (log (q * T) - log (2 * π)) ≤
      1 / (2 * π) * (log (q * T) - log (2 * π)) :=
    mul_le_mul_of_nonneg_right hc (by linarith)
  have key : 0.15 * log (q * T) + 3.389 ≤
      20 * ((10 : ℝ) / 63 * (log (q * T) - log (2 * π))) := by
    linarith only [hL, h2pi, hl2]
  have hP : (0 : ℝ) ≤ (10 : ℝ) / 63 * (log (q * T) - log (2 * π)) :=
    mul_nonneg (by norm_num) (by linarith)
  unfold ZeroCount1623.bookError Prep1121TailRepair.mainDensity
  rw [e]
  constructor
  · exact key.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
  · exact hP.trans h1

/-- PROVED. P0014 display 4.35, page 41: the exponential tail integral is at least
0.8 e^(-0.1598 T) times the main density at T, from its piece over (T, T + 1]. Also it is
nonnegative. -/
theorem expTail_ge_s16 (q : ℕ) [NeZero q] {T : ℝ} (hT : 100 ≤ T) :
    0.8 * (exp (-0.1598 * T) * Prep1121TailRepair.mainDensity q T) ≤
      TailIntegral123.expTailIntegral q T := by
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  obtain ⟨-, hm0⟩ := bookError_le_mainDensity_s16 q hT
  have hb : ∀ t, T ≤ t → |TailIntegral123.countDensity q t| ≤ ((q : ℝ) + 8) * t ^ 2 :=
    fun t ht => Prep1121TailRepair.countDensity_bound q (hT1.trans ht)
  have h0 := (Prep1121TailRepair.integrable_env_mul 0 hT1 _
    (Prep1121TailRepair.continuousOn_countDensity q hT1) hb).1
  have e0 : (fun t => Prep1121TailRepair.tailEnv 0 t * TailIntegral123.countDensity q t) =
      fun t => exp (-0.1598 * t) * TailIntegral123.countDensity q t := by
    funext t
    simp [Prep1121TailRepair.tailEnv]
  rw [e0] at h0
  -- the density dominates the main density at T on the tail
  have hD : ∀ t, T ≤ t → Prep1121TailRepair.mainDensity q T ≤ TailIntegral123.countDensity q t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have e : TailIntegral123.countDensity q t =
        Prep1121TailRepair.mainDensity q t + 1 / (4 * t) := rfl
    have hmono : Prep1121TailRepair.mainDensity q T ≤ Prep1121TailRepair.mainDensity q t := by
      unfold Prep1121TailRepair.mainDensity
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply log_le_log (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h4 : 0 ≤ 1 / (4 * t) := by positivity
    rw [e]
    linarith
  have hnn : ∀ t, T < t → 0 ≤ exp (-0.1598 * t) * TailIntegral123.countDensity q t :=
    fun t ht => mul_nonneg (exp_pos _).le (hm0.trans (hD t ht.le))
  have hsub : Set.Ioc T (T + 1) ⊆ Set.Ioi T := fun t ht => ht.1
  have hmono : (∫ t in Set.Ioc T (T + 1), exp (-0.1598 * t) * TailIntegral123.countDensity q t) ≤
      ∫ t in Set.Ioi T, exp (-0.1598 * t) * TailIntegral123.countDensity q t := by
    apply setIntegral_mono_set h0
    · exact (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => hnn t ht)
    · exact Filter.Eventually.of_forall hsub
  have hconst : ∀ t ∈ Set.Ioc T (T + 1),
      exp (-0.1598 * (T + 1)) * Prep1121TailRepair.mainDensity q T ≤
        exp (-0.1598 * t) * TailIntegral123.countDensity q t := by
    intro t ht
    apply mul_le_mul _ (hD t ht.1.le) hm0 (exp_pos _).le
    apply exp_le_exp.mpr
    nlinarith [ht.2]
  have hlow := setIntegral_ge_of_const_le_real (μ := volume) measurableSet_Ioc
    (by simp) hconst (h0.mono_set hsub)
  have hvol : volume.real (Set.Ioc T (T + 1)) = 1 := by
    rw [Real.volume_real_Ioc_of_le (by linarith)]
    ring
  rw [hvol, mul_one] at hlow
  have hexp : 0.8 * exp (-0.1598 * T) ≤ exp (-0.1598 * (T + 1)) := by
    have e : exp (-0.1598 * (T + 1)) = exp (-0.1598 * T) * exp (-0.1598) := by
      rw [← exp_add]
      congr 1
      ring
    have h1 := add_one_le_exp (-0.1598 : ℝ)
    have hp := exp_pos (-0.1598 * T)
    rw [e]
    nlinarith
  unfold TailIntegral123.expTailIntegral
  calc 0.8 * (exp (-0.1598 * T) * Prep1121TailRepair.mainDensity q T)
      = 0.8 * exp (-0.1598 * T) * Prep1121TailRepair.mainDensity q T := by ring
    _ ≤ exp (-0.1598 * (T + 1)) * Prep1121TailRepair.mainDensity q T :=
        mul_le_mul_of_nonneg_right hexp hm0
    _ ≤ _ := hlow
    _ ≤ _ := hmono

/-- PROVED. P0014 Theorem 3.1, display 3.3, page 10, against display 4.35, page 41: for every
delta and T at least max(4 pi^2 abs delta, 100) the small side allowance
`S11TailSplit.smallBound` is at most 10^(-6) times the exponential tail integral. -/
theorem smallBound_le_expTail_s16 (q : ℕ) [NeZero q] (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    smallBound q δ T ≤ 1 / 10 ^ 6 * TailIntegral123.expTailIntegral q T := by
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hTδ : 4 * π ^ 2 * |δ| ≤ T := (le_max_left _ _).trans hT
  have hT1 : (1 : ℝ) ≤ T := by linarith
  obtain ⟨hbe, hm0⟩ := bookError_le_mainDensity_s16 q hT100
  have hX := expTail_ge_s16 q hT100
  have hb : ∀ t, T ≤ t → |TailIntegral123.countDensity q t| ≤ ((q : ℝ) + 8) * t ^ 2 :=
    fun t ht => Prep1121TailRepair.countDensity_bound q (hT1.trans ht)
  have h0 := (Prep1121TailRepair.integrable_env_mul 0 hT1 _
    (Prep1121TailRepair.continuousOn_countDensity q hT1) hb).1
  have e0 : (fun t => Prep1121TailRepair.tailEnv 0 t * TailIntegral123.countDensity q t) =
      fun t => exp (-0.1598 * t) * TailIntegral123.countDensity q t := by
    funext t
    simp [Prep1121TailRepair.tailEnv]
  rw [e0] at h0
  have h3 := S11TailSmallProofs.integrable_smallEnv_mul δ hT1 _
    (Prep1121TailRepair.continuousOn_countDensity q hT1) hb
  have hDnn : ∀ t, T < t → 0 ≤ TailIntegral123.countDensity q t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have e : TailIntegral123.countDensity q t =
        Prep1121TailRepair.mainDensity q t + 1 / (4 * t) := rfl
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
    have hmono : Prep1121TailRepair.mainDensity q T ≤ Prep1121TailRepair.mainDensity q t := by
      unfold Prep1121TailRepair.mainDensity
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply log_le_log (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h4 : 0 ≤ 1 / (4 * t) := by positivity
    rw [e]
    linarith
  have hI : (∫ t in Set.Ioi T, smallEnv δ t * TailIntegral123.countDensity q t) ≤
      1 / 10 ^ 9 * TailIntegral123.expTailIntegral q T := by
    unfold TailIntegral123.expTailIntegral
    rw [← integral_const_mul]
    apply setIntegral_mono_on h3 (h0.const_mul _) measurableSet_Ioi
    intro t ht
    have h := smallEnv_le_exp_s16 δ (hT100.trans ht.le) (hTδ.trans ht.le)
    have := mul_le_mul_of_nonneg_right h (hDnn t ht)
    linarith
  have hE0 : 0 ≤ ZeroCount1623.bookError q T := by
    unfold ZeroCount1623.bookError
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
    have : 0 ≤ log ((q : ℝ) * T) := log_nonneg (by nlinarith)
    linarith
  have hsT := smallEnv_le_exp_s16 δ hT100 hTδ
  have hexp := exp_pos (-0.1598 * T)
  have hB : smallEnv δ T * ZeroCount1623.bookError q T ≤
      1 / 10 ^ 7 * TailIntegral123.expTailIntegral q T := by
    have hmm := mul_nonneg hexp.le hm0
    calc smallEnv δ T * ZeroCount1623.bookError q T
        ≤ (1 / 10 ^ 9 * exp (-0.1598 * T)) * (20 * Prep1121TailRepair.mainDensity q T) :=
          mul_le_mul hsT hbe hE0 (by positivity)
      _ = 1 / 40000000 * (0.8 * (exp (-0.1598 * T) * Prep1121TailRepair.mainDensity q T)) := by
          ring
      _ ≤ _ := by linarith
  have hXnn : 0 ≤ TailIntegral123.expTailIntegral q T :=
    le_trans (by have := mul_nonneg hexp.le hm0; linarith) hX
  unfold smallBound
  linarith

/-- LEAF: at delta = 0 the small side allowance of display 3.3, `S11TailSplit.smallBound`, fits
the budget 4.226 expTail of P0014 display 4.35, page 41, for T >= 100. EASY. No zeros.
Route: smallEnv 0 t = e^(pi/2) sqrt t e^(- pi t / 4) / 2 is below 10^(-20) e^(-0.1598 t) for
t >= 100, and expTail is at least e^(-0.1598 (T + 1)) countDensity q T, while bookError is at
most 10 countDensity. Numerics: left over right below 10^(-25) at T = 100. -/
theorem small_bound_zero_shift (q : ℕ) [NeZero q] (T : ℝ) (hT : 100 ≤ T) :
    smallBound q 0 T ≤ 4.226 * TailIntegral123.expTailIntegral q T := by
  have h := smallBound_le_expTail_s16 q 0 T (by
    rw [abs_zero, mul_zero]
    exact max_le (by linarith) hT)
  have hX := expTail_ge_s16 q hT
  obtain ⟨-, hm0⟩ := bookError_le_mainDensity_s16 q hT
  have hmm := mul_nonneg (exp_pos (-0.1598 * T)).le hm0
  linarith

/-- PROVED. The bound of display 15.1 of the book at any sigma <= 1 is at most `bookEnv`, its
value at sigma = 1, for t >= 100 and t >= 4 pi abs delta: with m = max(sqrt t, 2 pi abs delta)
one has m <= t, so (t/m)^sigma <= t/m, and sqrt t / m = min(1, sqrt t / (2 pi abs delta)).
This is the step from Theorem 15.1 to display 16.34 in the book, page 437. -/
theorem bookEnv_ge {δ t σ : ℝ} (hδ : δ ≠ 0) (ht : 100 ≤ t) (h4 : 4 * π * |δ| ≤ t)
    (hσ1 : σ ≤ 1) :
    (1 + 5.6 / t) * (sqrt (2 * π) * t ^ (σ - 1 / 2) / (max (sqrt t) (2 * π * |δ|)) ^ σ) *
        exp (-BookE.E (t / (π * δ) ^ 2) * t) ≤ bookEnv δ t := by
  have ht0 : 0 < t := by linarith
  have hd0 : 0 < |δ| := abs_pos.mpr hδ
  have hs : 0 < sqrt t := sqrt_pos.mpr ht0
  have h2 : 0 < 2 * π * |δ| := by positivity
  have hm0 : 0 < max (sqrt t) (2 * π * |δ|) := lt_max_of_lt_left hs
  have hmt : max (sqrt t) (2 * π * |δ|) ≤ t := by
    apply max_le
    · exact Real.sqrt_le_iff.mpr ⟨ht0.le, by nlinarith⟩
    · linarith
  have hA : 1 ≤ t / max (sqrt t) (2 * π * |δ|) := (one_le_div hm0).mpr hmt
  have e1 : t ^ (σ - 1 / 2) = t ^ σ / sqrt t := by
    rw [rpow_sub ht0, ← sqrt_eq_rpow]
  have e2 : t ^ σ / (max (sqrt t) (2 * π * |δ|)) ^ σ = (t / max (sqrt t) (2 * π * |δ|)) ^ σ :=
    (div_rpow ht0.le hm0.le σ).symm
  have e3 : (t / max (sqrt t) (2 * π * |δ|)) ^ σ ≤ t / max (sqrt t) (2 * π * |δ|) := by
    calc (t / max (sqrt t) (2 * π * |δ|)) ^ σ
        ≤ (t / max (sqrt t) (2 * π * |δ|)) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hA hσ1
      _ = _ := rpow_one _
  have e4 : sqrt t / max (sqrt t) (2 * π * |δ|) ≤ min 1 (sqrt t / (2 * π * |δ|)) := by
    apply le_min
    · rw [div_le_one hm0]; exact le_max_left _ _
    · exact div_le_div_of_nonneg_left hs.le h2 (le_max_right _ _)
  have e5 : t ^ (σ - 1 / 2) / (max (sqrt t) (2 * π * |δ|)) ^ σ ≤
      sqrt t / max (sqrt t) (2 * π * |δ|) := by
    have e6 : t ^ (σ - 1 / 2) / (max (sqrt t) (2 * π * |δ|)) ^ σ =
        (t / max (sqrt t) (2 * π * |δ|)) ^ σ / sqrt t := by
      rw [e1, ← e2]; ring
    have e7 : t / max (sqrt t) (2 * π * |δ|) / sqrt t = sqrt t / max (sqrt t) (2 * π * |δ|) := by
      rw [div_div, div_eq_div_iff (mul_pos hm0 hs).ne' hm0.ne']
      linear_combination (-(max (sqrt t) (2 * π * |δ|))) * mul_self_sqrt ht0.le
    rw [e6, ← e7]
    exact div_le_div_of_nonneg_right e3 hs.le
  have hc : 0 ≤ sqrt (2 * π) := sqrt_nonneg _
  have key : sqrt (2 * π) * t ^ (σ - 1 / 2) / (max (sqrt t) (2 * π * |δ|)) ^ σ ≤
      sqrt (2 * π) * min 1 (sqrt t / (2 * π * |δ|)) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (e5.trans e4) hc
  have h1 : 0 ≤ 1 + 5.6 / t := by positivity
  unfold bookEnv
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left key h1) (exp_pos _).le

/-- PROVED from the LEAF `book_theorem_15_1`: on the large side, the multiplicity weighted
Mellin norm of a zero above height T is at most its multiplicity times `bookEnv` at its
height. P0014 page 41, display 4.33, with Theorem 15.1 of the book in place of Corollary 3.2. -/
theorem large_side_pointwise {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) (ρ : TailIdx χ T)
    (hρ : ρ ∈ largeSide χ δ T) :
    mellinMassTerm χ δ ρ.val ≤ (ZeroCount1623.mult χ ρ.val : ℝ) * bookEnv δ |ρ.val.im| := by
  obtain ⟨hδ, hneg⟩ := hρ
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hTδ : 4 * π ^ 2 * |δ| ≤ T := (le_max_left _ _).trans hT
  have him : T < |ρ.val.im| := ρ.property.2.2.2
  have hd0 : 0 < |δ| := abs_pos.mpr hδ
  have hpi3 : 3 < π := pi_gt_three
  have hpd : 0 < π * |δ| := mul_pos pi_pos hd0
  have h4 : 4 * π * |δ| ≤ |ρ.val.im| := by
    nlinarith [mul_pos hpd (by linarith : (0 : ℝ) < π - 1)]
  have hcond : max (4 * π * |δ|) 40 ≤ |ρ.val.im| := max_le h4 (by linarith)
  have hF := book_theorem_15_1 δ ρ.val ρ.property.2.1.le ρ.property.2.2.1.le hδ hneg hcond
  have hE := bookEnv_ge (σ := ρ.val.re) hδ (by linarith : (100 : ℝ) ≤ |ρ.val.im|) h4
    ρ.property.2.2.1.le
  unfold mellinMassTerm
  exact mul_le_mul_of_nonneg_left (hF.trans hE) (Nat.cast_nonneg _)

/-- PROVED from `large_side_pointwise`: the large side Mellin mass is at most the large side
sum of `bookEnv`, once that sum converges. P0014 page 41, display 4.33, one sided. -/
theorem large_mass_le_env_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hs : Summable (fun ρ : TailIdx χ T => Set.indicator (largeSide χ δ T)
      (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) * bookEnv δ |ρ.val.im|) ρ)) :
    (∑' ρ : TailIdx χ T,
      Set.indicator (largeSide χ δ T) (fun ρ => mellinMassTerm χ δ ρ.val) ρ) ≤
    ∑' ρ : TailIdx χ T, Set.indicator (largeSide χ δ T)
      (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) * bookEnv δ |ρ.val.im|) ρ := by
  have hle : ∀ ρ : TailIdx χ T,
      Set.indicator (largeSide χ δ T) (fun ρ => mellinMassTerm χ δ ρ.val) ρ ≤
        Set.indicator (largeSide χ δ T)
          (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) * bookEnv δ |ρ.val.im|) ρ := by
    intro ρ
    by_cases hρ : ρ ∈ largeSide χ δ T
    · rw [Set.indicator_of_mem hρ, Set.indicator_of_mem hρ]
      exact large_side_pointwise χ δ T hT ρ hρ
    · rw [Set.indicator_of_notMem hρ, Set.indicator_of_notMem hρ]
  have hnn : ∀ ρ : TailIdx χ T,
      0 ≤ Set.indicator (largeSide χ δ T) (fun ρ => mellinMassTerm χ δ ρ.val) ρ := by
    intro ρ
    apply Set.indicator_nonneg
    intro ρ _
    unfold mellinMassTerm
    positivity
  have hsi := Summable.of_nonneg_of_le hnn hle hs
  exact hsi.tsum_le_tsum hle hs

/-- PROVED. There is no primitive Dirichlet character mod 2: the unit group of Z/2 is trivial,
so the only character is the trivial one, of conductor 1. So q = 2 never occurs in P0014
Lemma 4.5, whose characters are primitive. -/
theorem not_primitive_mod_two (χ : DirichletCharacter ℂ 2) : ¬ χ.IsPrimitive := by
  intro h
  have h1 : χ = 1 := by
    ext a
    have ha : a = 1 := Subsingleton.elim a 1
    rw [ha]
    simp
  rw [h1] at h
  have h2 := (DirichletCharacter.isPrimitive_def _).mp h
  rw [DirichletCharacter.conductor_one] at h2
  norm_num at h2

end LeanLab.HelfgottMajor.S16LargeSide

