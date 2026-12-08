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

end LeanLab.KadiriLumley2014.Task92
