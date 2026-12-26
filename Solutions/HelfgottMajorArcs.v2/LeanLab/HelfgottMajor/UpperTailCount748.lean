module

public import LeanLab.HelfgottMajor.Decomp526a
public import LeanLab.HelfgottMajor.S11TailLemma43
public import LeanLab.HelfgottMajor.Prep1121TailRepair

/-! The endpoint and density in the one sided form of Helfgott Lemma 16.9.
AI wrote the Lean code. Binary Goldbach is open. -/

@[expose] public section


namespace LeanLab.HelfgottMajor
open ZeroCount1623 S11TailLemma43 Decomp526a Real MeasureTheory Set Filter
open scoped Topology

/-- The increment of the right closed count dominates the multiplicity of every finite subset
of the upper tail cut at the upper endpoint. -/
theorem upper_finite_mass_le_closed_increment {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T b : ℝ} (hT : 0 ≤ T) (hb : T ≤ b) (s : Finset (UpIdx χ T))
    (hs : ∀ i ∈ s, i.val.im ≤ b) :
    ∑ i ∈ s,(mult χ i.val : ℝ) ≤ closedPositiveCount χ b - closedPositiveCount χ T := by
  classical
  let A := (stripZeros_finite χ T).toFinset
  let D := (stripZeros_finite χ b).toFinset
  let w (z : ℂ) := if z.im = 0 then (mult χ z : ℝ)/2 else if 0 < z.im then (mult χ z : ℝ) else 0
  let e : UpIdx χ T ↪ ℂ := ⟨Subtype.val,Subtype.val_injective⟩
  have hAD : A ⊆ D := by
    intro z hz
    have a : z ∈ stripZeros χ T := by simpa [A] using hz
    exact (stripZeros_finite χ b).mem_toFinset.mpr ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.trans hb⟩
  have hsub : s.map e ⊆ D \ A := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hz
    have hp := hT.trans_lt i.property.2.2.2
    apply Finset.mem_sdiff.mpr
    constructor
    · exact (stripZeros_finite χ b).mem_toFinset.mpr ⟨i.property.1,i.property.2.1,i.property.2.2.1,
        by change |i.val.im| ≤ b; rw [abs_of_pos hp]; exact hs i hi⟩
    · intro hin
      have hx := ((stripZeros_finite χ T).mem_toFinset.mp hin).2.2.2
      change |i.val.im| ≤ T at hx
      rw [abs_of_pos hp] at hx
      exact (not_le_of_gt i.property.2.2.2) hx
  have hw (z : ℂ) : 0 ≤ w z := by unfold w; split_ifs <;> positivity
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hsub (fun i _ _ => hw i)
  have hsame : ∑ i ∈ s.map e,w i = ∑ i ∈ s,(mult χ i.val : ℝ) := by
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i _
    have hp := hT.trans_lt i.property.2.2.2
    simp [w,e,hp,hp.ne']
  change _ ≤ (∑ z ∈ D,w z)-(∑ z ∈ A,w z)
  rw [hsame] at hsum
  linarith only [hsum,Finset.sum_sdiff hAD (f := w)]

end LeanLab.HelfgottMajor
