module

public import Mathlib

/-! Comparison with the one sided zero count in Helfgott Part IV page 431.
AI wrote the Lean code. Binary Goldbach is open. -/

@[expose] public section


namespace LeanLab.HelfgottMajor
open MeasureTheory Real Set
/-- A cumulative count bound transfers to any nonnegative decreasing weight.
The functions K and V are the primitives of the density and its weighted density. -/
theorem decreasing_weight_of_prefix_counts {ι : Type*} (h m : ι → ℝ) (f K V : ℝ → ℝ)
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
theorem decreasing_weight_of_integral_counts {ι : Type*} (h m : ι → ℝ) (f D : ℝ → ℝ)
    (T B : ℝ) (hm : ∀ i, 0 ≤ m i) (hh : ∀ i, T ≤ h i) (hB : 0 ≤ B)
    (hf : AntitoneOn f (Ici T)) (hn : ∀ t, T ≤ t → 0 ≤ f t) (hd : ∀ t, T ≤ t → 0 ≤ D t)
    (hi : ∀ a b, T ≤ a → a ≤ b → IntervalIntegrable D volume a b)
    (hw : IntegrableOn (fun t => f t*D t) (Ioi T))
    (hc : ∀ (s : Finset ι) b, T ≤ b → (∀ i ∈ s, h i ≤ b) →
      ∑ i ∈ s,m i ≤ (∫ t in T..b,D t)+B) :
    Summable (fun i => m i*f (h i)) ∧
      ∑' i, m i*f (h i) ≤ (∫ t in Ioi T,f t*D t)+B*f T := by
  let K := fun b => ∫ t in T..b,D t
  let V := fun b => ∫ t in T..b,f t*D t
  have wi (a b : ℝ) (ha : T ≤ a) (hab : a ≤ b) :
      IntervalIntegrable (fun t => f t*D t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (hw.mono_set (fun _ hx => lt_of_le_of_lt ha hx.1))
  apply decreasing_weight_of_prefix_counts h m f K V T B _ hm hh hB hf hn
    (by simp [K]) (by simp [V]) _ _ hc
  · intro b hb
    rw [show V b = ∫ t in Ioc T b,f t*D t from intervalIntegral.integral_of_le hb]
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

end LeanLab.HelfgottMajor
