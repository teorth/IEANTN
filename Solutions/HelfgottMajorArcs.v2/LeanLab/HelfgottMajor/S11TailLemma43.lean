module

public import LeanLab.HelfgottMajor.S11TailSplit

/-!
S11 second pass on the tail unit, built on S11TailSplit, branch tail-split. Split of the MEDIUM
LEAF `S11TailSplit.lemma_4_3_small_env`, P0014 Lemma 4.3, page 38, displays 4.26 to 4.28,
for the decreasing majorant of display 3.3, both half planes, boundary term kept.

* PROVED `lower_to_upper`: the zeros of L of s and chi with ordinate below -T are, by complex
  conjugation, the zeros of L of s and chi inverse with ordinate above T, with the same
  multiplicity, ZeroCount1623.LFunction_inv_conj and ZeroCount1623.mult_inv_conj.
* LEAF `one_sided_small_env`: Lemma 4.3 on ONE half plane, against the one sided book count of
  ZeroCount1623, with the boundary term 2 f(T) E(T) kept.
* PROVED `lemma_4_3_small_env_S11`, the exact statement of `lemma_4_3_small_env`, from the leaf
  applied to chi and to chi inverse, which is primitive by Mathlib `conductor_inv`.

AI wrote this Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor.S11TailLemma43
open Real LeanLab.HelfgottArcs ComplexConjugate
open LeanLab.HelfgottMajor.SplitGaussian123 LeanLab.HelfgottMajor.S11TailSplit

/-- Zeros of L of s and chi in the open strip with ordinate above T, one half plane of the left
side of display 4.24, P0014 page 37. -/
abbrev UpIdx {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : Type :=
  {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im}

/-! ### Private helpers for `one_sided_small_env`

The partial summation of the proof of book Part IV, Lemma 16.9, page 431, transplanted from
`HelfgottMajor.S16OneSided` (those proofs are that file's; they cannot be imported here because
that file imports this one), specialized to the decreasing majorant `smallEnv` of display 3.3.
-/

open MeasureTheory

/-- PROVED. The majorant of display 3.3 in the closed form of displays 4.27 and 4.28, at positive
height. -/
private theorem smallEnv_eq (δ : ℝ) {t : ℝ} (ht : 0 < t) :
    smallEnv δ t = exp (π / 2) / 2 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) *
      exp (-(π / 4) * t) := by
  have hs : 0 < sqrt t := sqrt_pos.mpr ht
  unfold smallEnv
  field_simp

/-- PROVED. The derivative of the majorant of display 3.3, in the shape of the weight `- f'` of
displays 4.27 and 4.28, at positive height. -/
private theorem hasDerivAt_smallEnv (δ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (smallEnv δ)
      (exp (π / 2) / 2 * exp (-(π / 4) * x) *
        (1 / (2 * sqrt x) - (π / 4) * (sqrt x + 2 * π ^ ((3 : ℝ) / 2) * |δ|))) x := by
  set c := 2 * π ^ ((3 : ℝ) / 2) * |δ| with hc
  have hs : HasDerivAt sqrt (1 / (2 * sqrt x)) x := hasDerivAt_sqrt hx.ne'
  have he : HasDerivAt (fun t : ℝ => exp (-(π / 4) * t))
      (exp (-(π / 4) * x) * (-(π / 4))) x := by
    simpa using ((hasDerivAt_id x).const_mul (-(π / 4))).exp
  have hg : HasDerivAt (fun t : ℝ => exp (π / 2) / 2 * (sqrt t + c) * exp (-(π / 4) * t))
      (exp (π / 2) / 2 * exp (-(π / 4) * x) *
        (1 / (2 * sqrt x) - (π / 4) * (sqrt x + c))) x := by
    have h := (((hs.add_const c).const_mul (exp (π / 2) / 2)).mul he)
    convert h using 1 <;> try with_reducible_and_instances rfl
    ring
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with t ht
  rw [smallEnv_eq δ ht, hc]

/-- PROVED. The derivative of the majorant of display 3.3 is nonpositive at every height at
least 1, so the majorant is decreasing there: pi t over 2 is at least 1. -/
private theorem smallEnv_deriv_nonpos (δ : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    exp (π / 2) / 2 * exp (-(π / 4) * x) *
        (1 / (2 * sqrt x) - (π / 4) * (sqrt x + 2 * π ^ ((3 : ℝ) / 2) * |δ|)) ≤ 0 := by
  have hx0 : 0 < x := by linarith
  have hs : 0 < sqrt x := sqrt_pos.mpr hx0
  have hd0 : 0 ≤ |δ| := abs_nonneg δ
  have hpi : 0 < π := pi_pos
  have h1 : 1 / (2 * sqrt x) ≤ (π / 4) * sqrt x := by
    rw [div_le_iff₀ (by positivity)]
    have e : (π / 4) * sqrt x * (2 * sqrt x) = π / 2 * x := by
      have h2 : sqrt x * sqrt x = x := by rw [← sq, sq_sqrt hx0.le]
      linear_combination (π / 2) * h2
    rw [e]
    nlinarith [pi_gt_three]
  have h2 : (π / 4) * sqrt x ≤ (π / 4) * (sqrt x + 2 * π ^ ((3 : ℝ) / 2) * |δ|) := by
    have h3 : 0 ≤ (π / 4) * (2 * π ^ ((3 : ℝ) / 2) * |δ|) := by positivity
    nlinarith
  have hbr : 1 / (2 * sqrt x) - (π / 4) * (sqrt x + 2 * π ^ ((3 : ℝ) / 2) * |δ|) ≤ 0 := by
    linarith
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hbr

/-- PROVED. The majorant of display 3.3 is antitone on every interval of heights at least 1. -/
private theorem smallEnv_antitoneOn (δ T : ℝ) (hT : 1 ≤ T) :
    AntitoneOn (smallEnv δ) (Set.Ici T) := by
  have hcont : ContinuousOn (smallEnv δ) (Set.Ici T) := by
    intro x hx
    have hx0 : 0 < x := by linarith [Set.mem_Ici.mp hx]
    exact (hasDerivAt_smallEnv δ hx0).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (smallEnv δ) (interior (Set.Ici T)) := by
    intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
    exact (hasDerivAt_smallEnv δ hx0).differentiableAt.differentiableWithinAt
  have hsign : ∀ x ∈ interior (Set.Ici T), deriv (smallEnv δ) x ≤ 0 := by
    intro x hx
    rw [interior_Ici] at hx
    have hx1 : 1 ≤ x := by linarith [Set.mem_Ioi.mp hx, hT]
    rw [(hasDerivAt_smallEnv δ (by linarith [Set.mem_Ioi.mp hx])).deriv]
    exact smallEnv_deriv_nonpos δ hx1
  exact antitoneOn_of_deriv_nonpos (convex_Ici T) hcont hdiff hsign

/-- PROVED. The density of display 4.35 is nonnegative at height at least 100. -/
private theorem countDensity_nonneg (q : ℕ) [NeZero q] {t : ℝ} (ht : 100 ≤ t) :
    0 ≤ TailIntegral123.countDensity q t := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have ht0 : 0 < t := by linarith
  have hqt : t ≤ (q : ℝ) * t := by nlinarith
  have h1 : (1 : ℝ) ≤ (q : ℝ) * t / (2 * π) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [pi_le_four]
  have h2 : 0 ≤ log ((q : ℝ) * t / (2 * π)) := log_nonneg h1
  unfold TailIntegral123.countDensity
  have h3 : 0 ≤ 1 / (2 * π) * log ((q : ℝ) * t / (2 * π)) := mul_nonneg (by positivity) h2
  have h4 : 0 ≤ 1 / (4 * t) := by positivity
  linarith

/-- PROVED. At height at least 100 the density of display 4.35 is at most (q + 1) t. -/
private theorem countDensity_le (q : ℕ) [NeZero q] {t : ℝ} (ht : 100 ≤ t) :
    TailIntegral123.countDensity q t ≤ ((q : ℝ) + 1) * t := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have ht0 : 0 < t := by linarith
  have hpos : 0 < (q : ℝ) * t / (2 * π) := by positivity
  have hle : log ((q : ℝ) * t / (2 * π)) ≤ (q : ℝ) * t / (2 * π) := log_le_self hpos.le
  have hqpos : (0 : ℝ) < q := by linarith
  have hA : 1 / (2 * π) * log ((q : ℝ) * t / (2 * π)) ≤ (q : ℝ) * t := by
    have h2 : (1 / (2 * π) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [pi_gt_three]
    have h3 : 0 ≤ log ((q : ℝ) * t / (2 * π)) := log_nonneg (by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [pi_le_four])
    have h4 : (1 / (2 * π)) * log ((q : ℝ) * t / (2 * π)) ≤
        1 * log ((q : ℝ) * t / (2 * π)) :=
      mul_le_mul_of_nonneg_right h2 h3
    have hy : (q : ℝ) * t / (2 * π) ≤ (q : ℝ) * t := by
      rw [div_le_iff₀ (by positivity)]
      calc (q : ℝ) * t = (q : ℝ) * t * 1 := by ring
        _ ≤ (q : ℝ) * t * (2 * π) :=
            mul_le_mul_of_nonneg_left (by linarith [pi_gt_three]) (by positivity)
    have h5 : log ((q : ℝ) * t / (2 * π)) ≤ (q : ℝ) * t := hle.trans hy
    linarith
  have hB : 1 / (4 * t) ≤ t := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  unfold TailIntegral123.countDensity
  linarith

/-- PROVED. The majorant of display 3.3 is at most a constant multiple of t squared times
e^(-pi t/4) on the tail, the crude dominating shape used for integrability. -/
private theorem smallEnv_le_pow_two (δ : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    smallEnv δ t ≤ exp (π / 2) / 2 * (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ|) *
      (t * exp (-(π / 4) * t)) := by
  have ht0 : 0 < t := by linarith
  have hs : sqrt t ≤ t := by
    rw [sqrt_le_iff]
    refine ⟨le_of_lt ht0, ?_⟩
    rw [sq]
    nlinarith
  have hd0 : 0 ≤ |δ| := abs_nonneg δ
  have hc : 2 * π ^ ((3 : ℝ) / 2) * |δ| ≤ 2 * π ^ ((3 : ℝ) / 2) * |δ| * t := by
    have h1 : 0 ≤ 2 * π ^ ((3 : ℝ) / 2) * |δ| := by positivity
    nlinarith
  have hsum : sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ| ≤
      (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ|) * t := by
    have h1 : sqrt t ≤ 1 * t := by linarith
    nlinarith
  have he : 0 < exp (-(π / 4) * t) := exp_pos _
  rw [smallEnv_eq δ ht0]
  have hK : 0 < exp (π / 2) / 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsum (le_of_lt hK), he]

/-- PROVED. The majorant of display 3.3 times the density of display 4.35 is bounded by a
constant times t squared times e^(-pi t/4) on the tail, from height 100. -/
private theorem smallEnv_mul_countDensity_le (q : ℕ) [NeZero q] (δ : ℝ) {T t : ℝ}
    (hT : 100 ≤ T) (hTt : T ≤ t) :
    |smallEnv δ t * TailIntegral123.countDensity q t| ≤
      (exp (π / 2) / 2 * (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ|) * ((q : ℝ) + 1)) *
        (t ^ (2 : ℝ) * exp (-(π / 4) * t)) := by
  have ht100 : 100 ≤ t := hT.trans hTt
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have h1 : 0 ≤ smallEnv δ t := smallEnv_nonneg δ ht0.le
  have h2 : 0 ≤ TailIntegral123.countDensity q t := countDensity_nonneg q ht100
  have h3 : smallEnv δ t ≤ exp (π / 2) / 2 * (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ|) *
      (t * exp (-(π / 4) * t)) := smallEnv_le_pow_two δ ht1
  have h4 : TailIntegral123.countDensity q t ≤ ((q : ℝ) + 1) * t := countDensity_le q ht100
  have hq1 : (0 : ℝ) ≤ (q : ℝ) + 1 := by positivity
  have hK : 0 ≤ exp (π / 2) / 2 * (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ|) := by positivity
  have he : 0 ≤ t * exp (-(π / 4) * t) := by positivity
  rw [abs_of_nonneg (mul_nonneg h1 h2), Real.rpow_two, pow_two]
  have step : smallEnv δ t * TailIntegral123.countDensity q t ≤
      (exp (π / 2) / 2 * (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ|) * (t * exp (-(π / 4) * t))) *
        (((q : ℝ) + 1) * t) :=
    mul_le_mul h3 h4 h2 (mul_nonneg hK he)
  calc smallEnv δ t * TailIntegral123.countDensity q t
      ≤ (exp (π / 2) / 2 * (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ|) * (t * exp (-(π / 4) * t))) *
          (((q : ℝ) + 1) * t) := step
    _ = exp (π / 2) / 2 * (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ|) * ((q : ℝ) + 1) *
          (t * t * exp (-(π / 4) * t)) := by ring

/-- PROVED. Integrability of x^s e^(-b x) on a tail, s above -1, b above 0, from the Gamma
integral `integrableOn_rpow_mul_exp_neg_rpow`. -/
private theorem integrableOn_rpow_exp_neg_mul {s b : ℝ} (hs : -1 < s) (hb : 0 < b) {a : ℝ}
    (ha : 0 ≤ a) :
    IntegrableOn (fun x : ℝ => x ^ s * exp (-b * x)) (Set.Ioi a) := by
  have h0 : IntegrableOn (fun x : ℝ => x ^ s * exp (- x ^ (1 : ℝ))) (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_rpow (p := (1 : ℝ)) (s := s) hs one_pos
  have h1 : IntegrableOn (fun x : ℝ => (b * x) ^ s * exp (- (b * x))) (Set.Ioi 0) := by
    have h := (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ => x ^ s * exp (- x ^ (1 : ℝ))) 0 hb).mpr (by simpa using h0)
    simpa only [Real.rpow_one, mul_zero] using h
  have h2 : IntegrableOn (fun x : ℝ => x ^ s * exp (-b * x)) (Set.Ioi 0) := by
    have hb' : 0 < b ^ s := rpow_pos_of_pos hb s
    have hc : IntegrableOn (fun x : ℝ => (b ^ s)⁻¹ * ((b * x) ^ s * exp (-(b * x))))
        (Set.Ioi 0) :=
      h1.const_mul ((b ^ s)⁻¹)
    refine hc.congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [Set.mem_Ioi] at hx
    simp only [neg_mul, mul_rpow hb.le hx.le]
    field_simp
  exact h2.mono_set (Set.Ioi_subset_Ioi ha)

/-- PROVED. The majorant of display 3.3 times the density of display 4.35 is integrable on the
tail from height 100. -/
private theorem integrableOn_smallEnv_mul_countDensity (q : ℕ) [NeZero q] (δ : ℝ) {T : ℝ}
    (hT : 100 ≤ T) :
    IntegrableOn (fun t => smallEnv δ t * TailIntegral123.countDensity q t) (Set.Ioi T) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hq0 : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  set D : ℝ := exp (π / 2) / 2 * (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ|) * ((q : ℝ) + 1) with hD
  have hdom : IntegrableOn (fun t : ℝ => D * (t ^ (2 : ℝ) * exp (-(π / 4) * t)))
      (Set.Ioi T) :=
    (integrableOn_rpow_exp_neg_mul (s := (2 : ℝ)) (b := π / 4) (a := T) (by norm_num)
      (by positivity) hT0.le).const_mul D
  have hcont : ContinuousOn
      (fun t : ℝ => smallEnv δ t * TailIntegral123.countDensity q t) (Set.Ioi T) := by
    intro t ht
    have ht0 : 0 < t := lt_trans hT0 ht
    have h1 : ContinuousAt (smallEnv δ) t := (hasDerivAt_smallEnv δ ht0).continuousAt
    have h2 : ContinuousAt (fun t : ℝ => TailIntegral123.countDensity q t) t := by
      unfold TailIntegral123.countDensity
      refine ContinuousAt.add ?_ ?_
      · exact (ContinuousAt.log (by fun_prop) (by positivity)).const_mul _
      · exact ContinuousAt.div continuousAt_const (by fun_prop) (by positivity)
    exact (h1.mul h2).continuousWithinAt
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hle := smallEnv_mul_countDensity_le q δ hT (le_of_lt ht)
  simpa [hD, Real.norm_eq_abs] using hle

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
      rw [h2] at h1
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
    (∑ ρ ∈ S.filter (fun ρ => ρ.val.im ≤ t), (ZeroCount1623.mult χ ρ.val : ℝ)) ≤
      ZeroCount1623.bookCount χ t' - ZeroCount1623.bookCount χ T := by
  classical
  set A := (ZeroCount1623.stripZeros_finite χ T).toFinset.filter
    (fun ρ : ℂ => 0 ≤ ρ.im) with hA
  set A' := (ZeroCount1623.stripZeros_finite χ t').toFinset.filter
    (fun ρ : ℂ => 0 ≤ ρ.im) with hA'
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
  have hw0 : ∀ ρ : ℂ, 0 ≤ ZeroCount1623.halfWeight t' ρ.im * (ZeroCount1623.mult χ ρ : ℝ) := by
    intro ρ
    refine mul_nonneg ?_ (Nat.cast_nonneg _)
    unfold ZeroCount1623.halfWeight
    split_ifs <;> norm_num
  have h1 : ∑ ρ ∈ A ∪ I, ZeroCount1623.halfWeight t' ρ.im * (ZeroCount1623.mult χ ρ : ℝ) ≤
      ZeroCount1623.bookCount χ t' :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ρ _ _ => hw0 ρ)
  rw [Finset.sum_union hdisj] at h1
  have h2 : ZeroCount1623.bookCount χ T ≤
      ∑ ρ ∈ A, ZeroCount1623.halfWeight t' ρ.im * (ZeroCount1623.mult χ ρ : ℝ) := by
    unfold ZeroCount1623.bookCount
    refine Finset.sum_le_sum (fun ρ hρ => ?_)
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    obtain ⟨h6, h5, -⟩ := hmemA ρ hρ
    unfold ZeroCount1623.halfWeight
    have hne : ρ.im ≠ t' := by intro h; linarith
    by_cases h0 : ρ.im = 0
    · rw [if_pos (Or.inl h0 : ρ.im = 0 ∨ ρ.im = T),
        if_pos (Or.inl h0 : ρ.im = 0 ∨ ρ.im = t')]
    · rw [if_neg (not_or.mpr ⟨h0, hne⟩ : ¬(ρ.im = 0 ∨ ρ.im = t'))]
      split_ifs <;> norm_num
  have h3 : ∑ ρ ∈ I, ZeroCount1623.halfWeight t' ρ.im * (ZeroCount1623.mult χ ρ : ℝ) =
      ∑ ρ ∈ S.filter (fun ρ => ρ.val.im ≤ t), (ZeroCount1623.mult χ ρ.val : ℝ) := by
    have e : ∀ ρ ∈ I, ZeroCount1623.halfWeight t' ρ.im * (ZeroCount1623.mult χ ρ : ℝ) =
        (ZeroCount1623.mult χ ρ : ℝ) := by
      intro ρ hρ
      obtain ⟨h6, h7, -⟩ := hmemI ρ hρ
      have hne0 : ρ.im ≠ 0 := by intro h; linarith
      have hne : ρ.im ≠ t' := by intro h; linarith
      unfold ZeroCount1623.halfWeight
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
    ContinuousAt (fun x => ZeroCount1623.bookMain q x) t := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  unfold ZeroCount1623.bookMain
  refine ContinuousAt.mul (by fun_prop) (ContinuousAt.log (by fun_prop) ?_)
  have := Real.pi_pos
  have := Real.exp_pos 1
  positivity

/-- PROVED. The derivative of M(t) + (log t)/4, M = bookMain, is the density of P0014 display
4.35, page 41, `TailIntegral123.countDensity`, for t above 0. -/
private theorem hasDerivAt_bookMain_add_log (q : ℕ) [NeZero q] {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => ZeroCount1623.bookMain q t + 0.25 * log t)
      (TailIntegral123.countDensity q x) x := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hpe : (0 : ℝ) < 2 * π * exp 1 := by positivity
  have hqx : (0 : ℝ) < (q : ℝ) * x / (2 * π * exp 1) := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t / (2 * π)) (1 / (2 * π)) x := by
    simpa using (hasDerivAt_id x).div_const (2 * π)
  have harg : HasDerivAt (fun t : ℝ => (q : ℝ) * t / (2 * π * exp 1))
      ((q : ℝ) / (2 * π * exp 1)) x := by
    simpa using ((hasDerivAt_id x).const_mul (q : ℝ)).div_const (2 * π * exp 1)
  have hlog : HasDerivAt (fun t : ℝ => log ((q : ℝ) * t / (2 * π * exp 1)))
      (((q : ℝ) / (2 * π * exp 1)) / ((q : ℝ) * x / (2 * π * exp 1))) x :=
    harg.log hqx.ne'
  have hmul := h1.mul hlog
  have h3 : HasDerivAt (fun t : ℝ => 0.25 * log t) (0.25 * x⁻¹) x :=
    (hasDerivAt_log hx.ne').const_mul (0.25 : ℝ)
  refine HasDerivAt.congr_deriv (hmul.add h3) ?_
  have hqx' : (0 : ℝ) < (q : ℝ) * x / (2 * π) := by positivity
  have hlogeq : log ((q : ℝ) * x / (2 * π * exp 1)) = log ((q : ℝ) * x / (2 * π)) - 1 := by
    rw [show (q : ℝ) * x / (2 * π * exp 1) = ((q : ℝ) * x / (2 * π)) / exp 1 by rw [div_div],
      log_div hqx'.ne' (exp_ne_zero 1), Real.log_exp]
  unfold TailIntegral123.countDensity
  rw [hlogeq]
  have hval : x / (2 * π) *
      (((q : ℝ) / (2 * π * exp 1)) / ((q : ℝ) * x / (2 * π * exp 1))) = 1 / (2 * π) := by
    field_simp
  rw [hval]
  field_simp
  ring

/-- PROVED. The density of display 4.35 is continuous on every tail above 0. -/
private theorem continuousOn_countDensity (q : ℕ) [NeZero q] {T : ℝ} (hT : 0 < T) :
    ContinuousOn (fun t => TailIntegral123.countDensity q t) (Set.Ici T) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  intro t ht
  have ht0 : 0 < t := lt_of_lt_of_le hT ht
  have hc : ContinuousAt (fun t : ℝ => TailIntegral123.countDensity q t) t := by
    unfold TailIntegral123.countDensity
    refine ContinuousAt.add ?_ ?_
    · exact (ContinuousAt.log (by fun_prop) (by positivity)).const_mul _
    · exact ContinuousAt.div continuousAt_const (by fun_prop) (by positivity)
  exact hc.continuousWithinAt

/-- The two half planes of the tail index set, P0014 page 41. -/
def upSet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : Set ℂ :=
  {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im}

/-- The lower half plane of the tail index set, P0014 page 41. -/
def downSet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : Set ℂ :=
  {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ ρ.im < -T}

lemma ne_one_of_re_lt {ρ : ℂ} (h : ρ.re < 1) : ρ ≠ 1 := by
  intro h1; rw [h1] at h; simp at h

/-- PROVED. Conjugation maps the lower half plane zeros of chi onto the upper half plane zeros
of chi inverse, P0014 page 41, the reflection behind display 4.33. -/
def conjEquiv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) :
    downSet χ T ≃ upSet χ⁻¹ T where
  toFun ρ := ⟨conj ρ.val, by
    obtain ⟨h0, h1, h2, h3⟩ := ρ.property
    refine ⟨?_, by simpa using h1, by simpa using h2, by simp; linarith⟩
    rw [ZeroCount1623.LFunction_inv_conj χ (ne_one_of_re_lt h2), h0, map_zero]⟩
  invFun ρ := ⟨conj ρ.val, by
    obtain ⟨h0, h1, h2, h3⟩ := ρ.property
    have h2' : (conj ρ.val).re < 1 := by simpa using h2
    refine ⟨?_, by simpa using h1, h2', by simp; linarith⟩
    have h := ZeroCount1623.LFunction_inv_conj χ (ne_one_of_re_lt h2')
    rw [Complex.conj_conj, h0] at h
    exact (map_eq_zero _).mp h.symm⟩
  left_inv ρ := by ext1; simp
  right_inv ρ := by ext1; simp

/-- PROVED. The lower half plane sum for chi is the upper half plane sum for chi inverse, with
the same multiplicities, ZeroCount1623.mult_inv_conj, and the same absolute ordinates. -/
theorem lower_to_upper {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T : ℝ} (hT0 : 0 ≤ T)
    (f : ℝ → ℝ) (a : ℝ)
    (h : HasSum (fun ρ : UpIdx χ⁻¹ T => (ZeroCount1623.mult χ⁻¹ ρ.val : ℝ) * f ρ.val.im) a) :
    HasSum (fun ρ : downSet χ T => (ZeroCount1623.mult χ ρ.val : ℝ) * f |ρ.val.im|) a := by
  have h' : HasSum (fun ρ : upSet χ⁻¹ T => (ZeroCount1623.mult χ⁻¹ ρ.val : ℝ) * f ρ.val.im) a :=
    h
  rw [← (conjEquiv χ T).hasSum_iff] at h'
  convert h' using 1 <;> try with_reducible_and_instances rfl
  funext ρ
  obtain ⟨_, _, h2, h3⟩ := ρ.property
  simp only [Function.comp_apply, conjEquiv, Equiv.coe_fn_mk]
  rw [ZeroCount1623.mult_inv_conj χ (ne_one_of_re_lt h2), Complex.conj_im,
    abs_of_neg (by linarith)]

end LeanLab.HelfgottMajor.S11TailLemma43
