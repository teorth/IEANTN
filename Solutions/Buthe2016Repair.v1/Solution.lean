/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Buthe2016Repair.v1.Conclusions
import Constant
import Right

/-!
# The sharp cutoff in `Buthe2016.v2`

`Before` and `Interval` check the cells on either side of the last bad cell. `Window`
locates the crossing there. `PsiInitial` and `Transfer` take the unconditional result to
5000. `Constant` identifies the exact multiplier needed on the whole interval.
Only the extension to arbitrary x uses the paper's intermediate ψ estimate.
-/

namespace Buthe2016Repair.v1
open IEANTN Real

theorem challenge_exception : exception := by
  obtain ⟨ξ, hl, hu, he, hf⟩ := crossing
  refine ⟨ξ, hl, hu, he, fun x hx hx' ↦ ?_⟩
  rcases lt_or_ge x 96 with h | h
  · exact iff_of_false (before x hx h.le).not_gt fun hc ↦ (h.trans hl).not_gt hc.1
  rcases lt_or_ge x 97 with h' | h'
  · exact (hf x h h').trans ⟨fun hξ ↦ ⟨hξ, h'⟩, And.left⟩
  exact iff_of_false (finite_range x h' hx').not_gt fun hc ↦ h'.not_gt hc.2

theorem challenge_optimal : optimal := sharp

theorem challenge_refutation
    (zetazerolocations_v1_located_0_1000 : ZetaZeroLocations.v1.located_0_1000) : refutation :=
  refuted zetazerolocations_v1_located_0_1000

/-- A stronger estimate above the certified initial range. -/
lemma improved (h : Buthe2016Psi.v1.strong_psi) :
    ∀ T : ℝ, RiemannHypothesisUpTo T → ∀ x : ℝ, 3000 ≤ x → Buthe2016.v1.withinRange T x →
      |riemannPrimeCounting x - li x| ≤ √x * (log x - 1 - 6 / (log x - 2)) / (8 * π) := by
  intro T hT x hx hr
  refine transfer hx fun t ht ↦ ?_
  rcases le_total t 5000 with hu | hu
  · exact Dev.psi_initial ht.1 hu
  exact right_limit h T hT t hu (within_mono ht.1 ht.2 hr)

theorem challenge_repaired (buthe2016psi_v1_strong_psi : Buthe2016Psi.v1.strong_psi) : repaired := by
  intro T hT x hx hr
  rcases le_total x 3000 with hu | hu
  · exact interval x hx hu
  exact weaken hu (improved buthe2016psi_v1_strong_psi T hT x hu hr)

end Buthe2016Repair.v1
