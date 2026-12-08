import LeanLab.KadiriLumley2014.PROOF_endpoint_power_window_task4515
import LeanLab.HelfgottMajor.ZeroCount1623

namespace LeanLab.KadiriLumley2014.Task92
open Real Set MeasureTheory Finset
open scoped ComplexConjugate
open Task64 Task259 Task399

/-- Zeta at a point equals the conjugate of zeta at the conjugate point, from riemannZeta_conj. -/
theorem riemannZeta_eq_conj_conj_S1k :
    riemannZeta = fun z : ℂ => conj (riemannZeta (conj z)) := by
  funext z
  rw [riemannZeta_conj, Complex.conj_conj]

/-- A zero of zeta and its conjugate have the same multiplicity, away from the pole at 1. -/
theorem analyticOrderNatAt_zeta_conj_S1k {ρ : ℂ} (hρ : ρ ≠ 1) :
    analyticOrderNatAt riemannZeta (conj ρ) = analyticOrderNatAt riemannZeta ρ := by
  have han : AnalyticAt ℂ riemannZeta ρ := by
    apply DifferentiableOn.analyticAt (s := ({1}ᶜ : Set ℂ))
    · intro s hs
      exact (differentiableAt_riemannZeta hs).differentiableWithinAt
    · exact isOpen_compl_singleton.mem_nhds hρ
  have h := LeanLab.HelfgottMajor.ZeroCount1623.order_conj han
  simp only [analyticOrderNatAt]
  rw [← riemannZeta_eq_conj_conj_S1k] at h
  rw [h]

/-- The conjugate of a zero in the open critical strip, again a zero in the open strip. -/
noncomputable def stripZeroConjS1k (ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} :=
  ⟨conj (ρ : ℂ), by rw [riemannZeta_conj, ρ.2.1, map_zero], by simpa using ρ.2.2.1,
    by simpa using ρ.2.2.2⟩

theorem stripZeroConjS1k_injective : Function.Injective stripZeroConjS1k := by
  intro a b h
  apply Subtype.ext
  have h1 := congrArg (fun x : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => conj (x : ℂ)) h
  simpa [stripZeroConjS1k] using h1

/-- The proof of endpoint_power_window_proved_S1k with the numeric bound as a hypothesis. -/
theorem power_window_generic_S1k {m : ℕ} (hm0 : 0 < m) {H C : ℝ}
    (hH : H = 30610000000 ∨ H = 3000000000000) {V : ℝ} (hV : H ≤ V)
    (hN : (1 / (2 * π) + countQ (H - 1)) *
        ((1 + (m : ℝ) * Real.log ((H - 1) / (2 * π))) / ((m : ℝ) ^ 2 * (H - 1) ^ m)) +
      2 * countRemainder (H - 1) * (1 / (H - 1) ^ (m + 1)) ≤ C) :
    positiveZeroSum (fun z => if H ≤ z.im ∧ z.im < V then 1 / z.im ^ (m + 1) else 0) ≤ C := by
  classical
  have hH1 : (30610000000 : ℝ) ≤ H := by rcases hH with rfl | rfl <;> norm_num
  set U := H - 1 with hUdef
  have hU : (1132491 : ℝ) ≤ U := by linarith
  have hU0 : (0 : ℝ) < U := by linarith
  have hUV : U ≤ V := by linarith
  -- step A: the window [H, V) lies in (U, V]
  have hA : positiveZeroSum (fun z => if H ≤ z.im ∧ z.im < V then 1 / z.im ^ (m + 1) else 0) ≤
      positiveZeroSum (fun z => if U < z.im ∧ z.im ≤ V then 1 / z.im ^ (m + 1) else 0) := by
    rw [positiveZeroSum_eq_finite (V + 1) _ ?_, positiveZeroSum_eq_finite (V + 1) _ ?_]
    · apply Finset.sum_le_sum
      intro ρ hρ
      obtain ⟨hp, _⟩ := mem_positiveZerosBelow.mp hρ
      have hmult : (0 : ℝ) ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := by positivity
      apply mul_le_mul_of_nonneg_left _ hmult
      by_cases h : H ≤ (ρ : ℂ).im ∧ (ρ : ℂ).im < V
      · have h' : U < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ V := ⟨by linarith [h.1], h.2.le⟩
        rw [if_pos h, if_pos h']
      · rw [if_neg h]
        split_ifs
        · positivity
        · exact le_rfl
    · intro ρ hρ
      have : ¬ ((ρ : ℂ).im ≤ V) := by linarith
      simp [this]
    · intro ρ hρ
      have : ¬ ((ρ : ℂ).im < V) := by linarith
      simp [this]
  -- step B: the Rosser window bound on (U, V]
  have hcont : ContinuousOn (fun t : ℝ => 1 / t ^ (m + 1)) (Icc U V) := by
    apply ContinuousOn.div continuousOn_const
    · exact continuousOn_id.pow (m + 1)
    · intro t ht
      exact pow_ne_zero _ (hU0.trans_le ht.1).ne'
  have hcont' : ContinuousOn (fun t : ℝ => -((m : ℝ) + 1) / t ^ (m + 2)) (Icc U V) := by
    apply ContinuousOn.div continuousOn_const
    · exact continuousOn_id.pow (m + 2)
    · intro t ht
      exact pow_ne_zero _ (hU0.trans_le ht.1).ne'
  have hi : IntervalIntegrable (fun t : ℝ => -((m : ℝ) + 1) / t ^ (m + 2)) volume U V :=
    hcont'.intervalIntegrable_of_Icc hUV
  have hderiv : ∀ t ∈ Icc U V,
      HasDerivAt (fun t : ℝ => 1 / t ^ (m + 1)) (-((m : ℝ) + 1) / t ^ (m + 2)) t :=
    fun t ht => reciprocal_power_derivative m (hU0.trans_le ht.1)
  have hnn : ∀ t ∈ Icc U V, 0 ≤ 1 / t ^ (m + 1) := by
    intro t ht
    have h : (0 : ℝ) < t := hU0.trans_le ht.1
    positivity
  have hnp : ∀ t ∈ Icc U V, -((m : ℝ) + 1) / t ^ (m + 2) ≤ 0 := by
    intro t ht
    have h : (0 : ℝ) < t := hU0.trans_le ht.1
    have h2 : (0 : ℝ) < t ^ (m + 2) := by positivity
    have h3 : (-((m : ℝ) + 1)) ≤ 0 := by
      have : (0 : ℝ) ≤ (m : ℝ) := by positivity
      linarith
    exact div_nonpos_of_nonpos_of_nonneg h3 h2.le
  have hB := rosser_window_bound_S1k (U := U) (V := V)
    (φ := fun t : ℝ => 1 / t ^ (m + 1)) (φ' := fun t : ℝ => -((m : ℝ) + 1) / t ^ (m + 2))
    hU hUV hcont hderiv hi hnn hnp published_zero_count
  -- step C: the closed form integral, dropping the nonpositive upper end term
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hint : (∫ t in U..V, Real.log (t / (2 * π)) * (1 / t ^ (m + 1))) ≤
      (1 + (m : ℝ) * Real.log (U / (2 * π))) / ((m : ℝ) ^ 2 * U ^ m) := by
    have h := integral_log_div_power_S1k hm0 h2pi hU0 hUV
    have he : (∫ t in U..V, Real.log (t / (2 * π)) * (1 / t ^ (m + 1))) =
        ∫ t in U..V, Real.log (t / (2 * π)) / t ^ (m + 1) := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [mul_one_div]
    rw [he, h]
    have hV0 : 0 < V := by linarith
    have hlogV : 0 ≤ Real.log (V / (2 * π)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ h2pi]
      have := Real.pi_lt_four
      linarith
    have : 0 ≤ (1 + (m : ℝ) * Real.log (V / (2 * π))) / ((m : ℝ) ^ 2 * V ^ m) := by positivity
    linarith
  have hQ0 : 0 ≤ 1 / (2 * π) + countQ U := by
    have hlU : 0 ≤ Real.log U := Real.log_nonneg (by linarith)
    have hlq : 0 ≤ Real.log (U / (2 * π)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ h2pi]
      have := Real.pi_lt_four
      linarith
    have : 0 ≤ countQ U := by unfold countQ; positivity
    positivity
  calc positiveZeroSum (fun z => if H ≤ z.im ∧ z.im < V then 1 / z.im ^ (m + 1) else 0)
      ≤ positiveZeroSum (fun z => if U < z.im ∧ z.im ≤ V then 1 / z.im ^ (m + 1) else 0) := hA
    _ ≤ (1 / (2 * π) + countQ U) * (∫ t in U..V, Real.log (t / (2 * π)) * (1 / t ^ (m + 1))) +
        2 * countRemainder U * (1 / U ^ (m + 1)) := hB
    _ ≤ (1 / (2 * π) + countQ U) *
          ((1 + (m : ℝ) * Real.log (U / (2 * π))) / ((m : ℝ) ^ 2 * U ^ m)) +
        2 * countRemainder U * (1 / U ^ (m + 1)) := by
        gcongr
    _ ≤ C := hN

/-- The proof of endpoint_power_tail_pos_split_S1k with the window bound as a hypothesis. -/
theorem power_tail_pos_generic_S1k {m : ℕ} {H C : ℝ}
    (hH : H = 30610000000 ∨ H = 3000000000000)
    (hwin : ∀ V : ℝ, H ≤ V →
      positiveZeroSum (fun z => if H ≤ z.im ∧ z.im < V then 1 / z.im ^ (m + 1) else 0) ≤ C)
    (t : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ t.filter (fun ρ => H < ρ.1.im),
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (m + 1) ≤
      C := by
  classical
  have hH0 : 0 < H := by rcases hH with rfl | rfl <;> norm_num
  set V : ℝ := H + 1 + ∑ ρ ∈ t, |ρ.1.im| with hVdef
  have hsum0 : 0 ≤ ∑ ρ ∈ t, |ρ.1.im| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hHV : H ≤ V := by linarith
  have hlt : ∀ ρ ∈ t, ρ.1.im < V := by
    intro ρ hρ
    have h1 : |ρ.1.im| ≤ ∑ ρ ∈ t, |ρ.1.im| :=
      Finset.single_le_sum (f := fun ρ => |ρ.1.im|) (fun _ _ => abs_nonneg _) hρ
    have h2 := le_abs_self ρ.1.im
    linarith
  set g := fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (m + 1) with hg
  have hsub : t.filter (fun ρ => H < ρ.1.im) ⊆
      (positiveZerosBelow V).filter (fun ρ => H ≤ (ρ : ℂ).im) := by
    intro ρ hρ
    obtain ⟨hmem, hH'⟩ := Finset.mem_filter.mp hρ
    refine Finset.mem_filter.mpr ⟨mem_positiveZerosBelow.mpr ⟨by linarith, hlt ρ hmem⟩, hH'.le⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := g) (fun ρ _ _ => by simp only [hg]; positivity)
  refine hle.trans (le_of_eq_of_le ?_ (hwin V hHV))
  rw [positiveZeroSum_eq_finite V _ ?_, Finset.sum_filter]
  · apply Finset.sum_congr rfl
    intro ρ hρ
    obtain ⟨hp, hv⟩ := mem_positiveZerosBelow.mp hρ
    by_cases hHρ : H ≤ (ρ : ℂ).im
    · simp only [hg, hHρ, hv, and_self, if_true, abs_of_pos hp]
      ring
    · simp [hHρ]
  · intro ρ hρ
    have : ¬ (ρ : ℂ).im < V := not_lt.mpr hρ
    simp [this]

/-- The proof of endpoint_power_tail_low_split_S1k with the one sign bound as a hypothesis. -/
theorem power_tail_both_generic_S1k {m : ℕ} {H C : ℝ}
    (hH : H = 30610000000 ∨ H = 3000000000000)
    (hone : ∀ t : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1},
      ∑ ρ ∈ t.filter (fun ρ => H < ρ.1.im),
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (m + 1) ≤ C)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ H),
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (m + 1) ≤
      2 * C := by
  have hH0 : 0 ≤ H := by rcases hH with rfl | rfl <;> norm_num
  set f := fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (m + 1) with hf
  set u := s.filter (fun ρ => ¬ |ρ.1.im| ≤ H) with hu
  rw [← Finset.sum_filter_add_sum_filter_not u (fun ρ => H < ρ.1.im)]
  have hpos : u.filter (fun ρ => H < ρ.1.im) = s.filter (fun ρ => H < ρ.1.im) := by
    rw [hu, Finset.filter_filter]
    apply Finset.filter_congr
    intro ρ _
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rw [abs_of_pos (by linarith)]
      linarith
  have hneg : u.filter (fun ρ => ¬ H < ρ.1.im) = s.filter (fun ρ => ρ.1.im < -H) := by
    rw [hu, Finset.filter_filter]
    apply Finset.filter_congr
    intro ρ _
    constructor
    · rintro ⟨h1, h2⟩
      push_neg at h1 h2
      rcases le_or_gt 0 ρ.1.im with h0 | h0
      · rw [abs_of_nonneg h0] at h1; linarith
      · rw [abs_of_neg h0] at h1; linarith
    · intro h
      refine ⟨?_, by linarith⟩
      rw [abs_of_neg (by linarith)]
      linarith
  rw [hpos, hneg]
  have h1 := hone s
  set t := (s.filter (fun ρ => ρ.1.im < -H)).image stripZeroConjS1k with ht
  have hsum : ∑ ρ ∈ s.filter (fun ρ => ρ.1.im < -H), f ρ = ∑ ρ ∈ t, f ρ := by
    rw [ht, Finset.sum_image (fun a _ b _ hab => stripZeroConjS1k_injective hab)]
    apply Finset.sum_congr rfl
    intro ρ _
    have hne : (ρ : ℂ) ≠ 1 := by
      intro h1; have := ρ.2.2.2; rw [h1] at this; norm_num at this
    simp only [hf, stripZeroConjS1k, Complex.conj_im, abs_neg]
    rw [analyticOrderNatAt_zeta_conj_S1k hne]
  have htf : t.filter (fun ρ => H < ρ.1.im) = t := by
    apply Finset.filter_true_of_mem
    intro ρ hρ
    rw [ht, Finset.mem_image] at hρ
    obtain ⟨a, ha, rfl⟩ := hρ
    have := (Finset.mem_filter.mp ha).2
    simp only [stripZeroConjS1k, Complex.conj_im]
    linarith
  have h2 := hone t
  rw [htf] at h2
  rw [hsum]
  have e : (2 : ℝ) * C = C + C := by ring
  rw [e]
  exact add_le_add h1 h2

/-- Low-row both-sign tail from the generic Rosser window estimate. -/
theorem endpoint_power_tail_low_task4515 {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57) {H : ℝ} (hH : H = 30610000000 ∨ H = 3000000000000)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ H),
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1) ≤
      2 / H ^ r.m := by
  obtain ⟨h5, h59⟩ := row_m_bounds_S1k r hr hlow
  have hm0 : 0 < r.m := by omega
  have h := power_tail_both_generic_S1k (m := r.m) (C := 1 / H ^ r.m) hH
    (fun t => power_tail_pos_generic_S1k hH
      (fun V hV => power_window_generic_S1k hm0 hH hV (window_numeric_S1k h5 h59 hH)) t) s
  have e : 2 * (1 / H ^ r.m) = 2 / H ^ r.m := by ring
  linarith


end LeanLab.KadiriLumley2014.Task92
