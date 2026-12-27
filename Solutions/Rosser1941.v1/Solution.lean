/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import IEANTN.Nodes.Rosser1941.v1.Conclusions
import RSBounds.Rosser1941

/-!
# Solution: `Rosser1941.v1`

Bridges `TernaryGoldbach.RSBounds.Rosser1941.zero_count_bounds` (vendored from
`Solutions/RosserSchoenfeld.v2/`) to `Rosser1941.v1.challenge_theorem_19`.

The challenge module is deliberately **not** imported.
-/

private lemma riemannZeta_analyticAt_of_im_pos {ρ : ℂ} (hρ : 0 < ρ.im) :
    AnalyticAt ℂ riemannZeta ρ := by
  have hne : ∀ s ∈ {z : ℂ | 0 < z.im}, s ≠ (1 : ℂ) := by
    intro s hs h1
    subst h1
    simp at hs
  have hdiff : DifferentiableOn ℂ riemannZeta {z : ℂ | 0 < z.im} :=
    fun s hs => (differentiableAt_riemannZeta (hne s hs)).differentiableWithinAt
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  exact hdiff.analyticOnNhd hopen ρ hρ

private lemma zetaOrder_eq_analyticOrderAt_toNat {ρ : ℂ} (hρ : 0 < ρ.im) :
    IEANTN.zetaOrder ρ = ((analyticOrderAt riemannZeta ρ).toNat : ℤ) := by
  have hana : AnalyticAt ℂ riemannZeta ρ := riemannZeta_analyticAt_of_im_pos hρ
  unfold IEANTN.zetaOrder
  rw [hana.meromorphicOrderAt_eq]
  cases analyticOrderAt riemannZeta ρ with
  | top => rfl
  | coe n => rfl

private lemma zetaZeroesSum_Ioc_eq_positiveZeroCount {T : ℝ} (hT : 0 < T) :
    IEANTN.zetaZeroesSum Set.univ (Set.Ioc 0 T) (fun _ ↦ (1 : ℝ)) =
      TernaryGoldbach.RSBounds.Rosser1941.positiveZeroCount T := by
  classical
  rw [TernaryGoldbach.RSBounds.Rosser1941.positiveZeroCount_eq hT]
  unfold IEANTN.zetaZeroesSum TernaryGoldbach.RSBounds.BacklundCountIdentity.N_le
  push_cast
  let S := TernaryGoldbach.RSBounds.BacklundCountIdentity.closedPositiveZeros T
  have hmem : ∀ ρ : ℂ, ρ ∈ IEANTN.zetaZeroesIn Set.univ (Set.Ioc 0 T) ↔ ρ ∈ S := by
    intro ρ
    rw [TernaryGoldbach.RSBounds.BacklundCountIdentity.mem_closedPositiveZeros_iff hT]
    simp only [IEANTN.zetaZeroesIn, IEANTN.zetaZeroes, Set.mem_ofPred_eq, Set.mem_univ,
      Set.mem_Ioc, true_and]
    tauto
  rw [show (∑' ρ : IEANTN.zetaZeroesIn Set.univ (Set.Ioc 0 T),
        (1 : ℝ) * ((IEANTN.zetaOrder ρ : ℤ) : ℝ)) =
      ∑' ρ : S, ((IEANTN.zetaOrder ρ : ℤ) : ℝ) from by
    simpa [one_mul] using
      Equiv.tsum_eq (Equiv.subtypeEquivRight hmem) (fun ρ : S => ((IEANTN.zetaOrder ρ : ℤ) : ℝ))]
  rw [tsum_fintype, Finset.sum_coe_sort S (fun ρ => ((IEANTN.zetaOrder ρ : ℤ) : ℝ))]
  apply Finset.sum_congr rfl
  intro ρ hρ
  have hpos : 0 < ρ.im :=
    ((TernaryGoldbach.RSBounds.BacklundCountIdentity.mem_closedPositiveZeros_iff hT).mp hρ).2.1
  rw [zetaOrder_eq_analyticOrderAt_toNat hpos]
  norm_cast

theorem Rosser1941.v1.challenge_theorem_19 : Rosser1941.v1.theorem_19 := by
  intro T hT
  rw [zetaZeroesSum_Ioc_eq_positiveZeroCount (by linarith)]
  exact TernaryGoldbach.RSBounds.Rosser1941.zero_count_bounds T hT
