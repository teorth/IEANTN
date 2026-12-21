module

public import LeanLab.HelfgottMajor.UpperTailCount748
public import LeanLab.HelfgottMajor.StieltjesCount748

/-! The endpoint and density in the one sided form of Helfgott Lemma 16.9.
AI wrote the Lean code. Binary Goldbach is open. -/

@[expose] public section


namespace LeanLab.HelfgottMajor
open ZeroCount1623 S11TailLemma43 Decomp526a Real MeasureTheory Set Filter
open scoped Topology

/-- A one sided count with a logarithmic error transfers to all decreasing weights.
The constant offset in the count cancels at the two endpoints. -/
theorem upper_weighted_tail_of_log_count {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T a c k : ℝ} (hT : 100 ≤ T) (ha : a ≤ 1/4)
    (hcount : ∀ t, T ≤ t → |bookCount χ t-(bookMain q t+k)| ≤ a*log t+c)
    (f : ℝ → ℝ) (hf : AntitoneOn f (Ici T)) (hn : ∀ t, T ≤ t → 0 ≤ f t)
    (hw : IntegrableOn (fun t => f t*TailIntegral123.countDensity q t) (Ioi T)) :
    Summable (fun i : UpIdx χ T => (mult χ i.val : ℝ)*f i.val.im) ∧
    (∑' i : UpIdx χ T, (mult χ i.val : ℝ)*f i.val.im) ≤
      (∫ t in Ioi T, f t*TailIntegral123.countDensity q t)+2*f T*(a*log T+c) := by
  let D := TailIntegral123.countDensity (q:ℝ)
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast NeZero.pos q
  have closed (t : ℝ) (ht : T ≤ t) :
      |closedPositiveCount χ t-(bookMain q t+k)| ≤ a*log t+c := by
    have hp := hT0.trans_le ht
    have ev : ∀ᶠ u in 𝓝[>] t, |closedPositiveCount χ t-(bookMain q u+k)| ≤ a*log u+c := by
      filter_upwards [book_count_right_eventually χ t hp,self_mem_nhdsWithin] with u he hu
      rw [← he]
      exact hcount u (ht.trans hu.le)
    have m : ContinuousAt (fun u => bookMain q u+k) t := (bookMain_hasDerivAt q t hp).continuousAt.add continuousAt_const
    exact le_of_tendsto_of_tendsto
      ((continuousAt_const.sub m).abs.tendsto.mono_left nhdsWithin_le_nhds)
      (((continuousAt_const.mul (Real.continuousAt_log hp.ne')).add continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds) ev
  have hD0 (t : ℝ) (ht : T ≤ t) : 0 ≤ D t := by
    have ht0 := hT0.trans_le ht
    have harg : 1 ≤ (q:ℝ)*t/(2*π) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith [Real.pi_lt_four,mul_nonneg (sub_nonneg.mpr hq) ht0.le]
    exact add_nonneg (mul_nonneg (by positivity) (Real.log_nonneg harg)) (by positivity)
  have intD (s t : ℝ) (hs : T ≤ s) (hst : s ≤ t) : IntervalIntegrable D volume s t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hst]
    exact (Prep1121TailRepair.continuousOn_countDensity q hT1).mono (fun u hu => hs.trans hu.1)
  have prim (b : ℝ) (hb : T ≤ b) :
      (∫ t in T..b,D t) = (bookMain q b+1/4*log b)-(bookMain q T+1/4*log T) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (intD T b le_rfl hb)
    intro t ht
    rw [uIcc_of_le hb] at ht
    have hp := hT0.trans_le ht.1
    have hd := (bookMain_hasDerivAt q t hp).add ((Real.hasDerivAt_log hp.ne').const_mul (1/4:ℝ))
    convert hd using 1 <;> try with_reducible_and_instances rfl
    dsimp [D,TailIntegral123.countDensity]
    ring
  have hbnd (s : Finset (UpIdx χ T)) (b : ℝ) (hb : T ≤ b) (hs : ∀ i ∈ s,i.val.im ≤ b) :
      ∑ i ∈ s,(mult χ i.val : ℝ) ≤ (∫ t in T..b,D t)+2*(a*log T+c) := by
    rw [prim b hb]
    have lo := (abs_le.mp (closed T le_rfl)).1
    have up := (abs_le.mp (closed b hb)).2
    have mono := Real.log_le_log hT0 hb
    linarith only [upper_finite_mass_le_closed_increment χ hT0.le hb s hs,lo,up,
      mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr mono)]
  have he : 0 ≤ a*log T+c := (abs_nonneg _).trans (hcount T le_rfl)
  have res := decreasing_weight_of_integral_counts (fun i : UpIdx χ T => i.val.im)
    (fun i => (mult χ i.val : ℝ)) f D T (2*(a*log T+c))
    (fun i => Nat.cast_nonneg _) (fun i => i.property.2.2.2.le) (by positivity) hf hn hD0 intD hw hbnd
  exact ⟨res.1,by linarith only [res.2]⟩

/-- The one sided character count of display 3.95 implies Lemma 16.9 with its endpoint retained. -/
theorem upper_weighted_tail_of_book_count {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T : ℝ} (hT : 100 ≤ T) (hcount : ∀ t, T ≤ t → |bookCount χ t-bookMain q t| ≤ bookError q t)
    (f : ℝ → ℝ) (hf : AntitoneOn f (Ici T)) (hn : ∀ t, T ≤ t → 0 ≤ f t)
    (hw : IntegrableOn (fun t => f t*TailIntegral123.countDensity q t) (Ioi T)) :
    Summable (fun i : UpIdx χ T => (mult χ i.val : ℝ)*f i.val.im) ∧
    (∑' i : UpIdx χ T, (mult χ i.val : ℝ)*f i.val.im) ≤
      (∫ t in Ioi T, f t*TailIntegral123.countDensity q t)+2*f T*bookError q T := by
  have he (t : ℝ) (ht : T ≤ t) : bookError q t = 0.15*log t+(0.15*log (q:ℝ)+3.389) := by
    unfold bookError
    rw [Real.log_mul (by exact_mod_cast NeZero.ne q) (by linarith : t ≠ 0)]
    ring
  rw [he T le_rfl]
  apply upper_weighted_tail_of_log_count χ (k := 0) hT (by norm_num) _ f hf hn hw
  intro t ht
  simpa [he t ht] using hcount t ht

/-- The first Trudgian count in display 3.63 gives the one sided zeta tail with its endpoint. -/
theorem upper_weighted_tail_of_zeta_count (χ : DirichletCharacter ℂ 1)
    {T : ℝ} (hT : 100 ≤ T)
    (hcount : ∀ t, T ≤ t → |bookCount χ t-bookMain 1 t-7/8| ≤
      0.17*log t+1.998+5/(48*π*t)+0.068/t^3)
    (f : ℝ → ℝ) (hf : AntitoneOn f (Ici T)) (hn : ∀ t, T ≤ t → 0 ≤ f t)
    (hw : IntegrableOn (fun t => f t*TailIntegral123.countDensity ((1:ℕ):ℝ) t) (Ioi T)) :
    Summable (fun i : UpIdx χ T => (mult χ i.val : ℝ)*f i.val.im) ∧
    (∑' i : UpIdx χ T, (mult χ i.val : ℝ)*f i.val.im) ≤
      (∫ t in Ioi T, f t*TailIntegral123.countDensity ((1:ℕ):ℝ) t)+2*f T*(0.17*log T+2) := by
  apply upper_weighted_tail_of_log_count χ (k := 7/8) hT (by norm_num) _ f hf hn hw
  intro t ht
  have hp : 0<t := by linarith
  have hl : 5/(48*π*t) ≤ 0.001 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_lt Real.pi_gt_three)) (by linarith : 0 ≤ t-100),
      Real.pi_gt_three]
  have his : 1 ≤ t^2 := by nlinarith [sq_nonneg (t-1)]
  have hu : 0.068/t^3 ≤ 0.001 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right his hp.le,hT,ht]
  rw [← sub_sub]
  linarith only [hcount t ht,hl,hu]

end LeanLab.HelfgottMajor
