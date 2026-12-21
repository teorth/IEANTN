module

public import LeanLab.HelfgottMajor.S16OneSided

/-!
S16 large side unit, step CLOUD-S16-large-abelpf, built on S16OneSided, branch large-closed-p9.
PROVED: the MEDIUM LEAF `S16OneSided.abel_antitone_le`, the partial summation in the proof of
book Part IV draft of 2020-04-01, Lemma 16.9, page 431, as a statement on finite weighted sums
with no zeros.

Proof, by strong induction on the finite set with T and c general, which replaces the sorting of
the heights: let m be the least height and W the total weight at height m, so W <= c + U(m) - U(T)
by the count bound at m. The points above m satisfy the count bound from m with the constant
c' = c + U(m) - U(T) - W >= 0, so by induction their sum is at most c' f(m) + the integral of
f u over (m, oo). Then W f(m) + c' f(m) = c f(m) + (U(m) - U(T)) f(m), where c f(m) <= c f(T) and
(U(m) - U(T)) f(m) = the integral of f(m) u over [T, m] <= the integral of f u over [T, m],
f being antitone and u nonnegative.

AI wrote this Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor.S16AbelProof
open Real MeasureTheory


/-- PROVED. The exact statement of the MEDIUM LEAF `S16OneSided.abel_antitone_le`: book Part IV,
Lemma 16.9, page 431, the integration by parts of its proof on finite weighted sums against a
nonnegative antitone f. Strong induction on the finite set, removing the least height. -/
theorem abel_antitone_le_S16 {ι : Type*} (S : Finset ι) (h w : ι → ℝ) {T c : ℝ} (f U u : ℝ → ℝ)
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
  -- the integral pieces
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

universe v in
example : type_of% @S16OneSided.abel_antitone_le.{v} = type_of% @abel_antitone_le_S16.{v} := rfl

end LeanLab.HelfgottMajor.S16AbelProof

