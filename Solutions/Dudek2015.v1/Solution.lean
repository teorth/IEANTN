/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import IEANTN.Nodes.Dudek2015.v1.Conclusions
import IEANTN.Nodes.Rosser1941.v1.Conclusions
import LeanLab.Dudek2014.OrdinateCount
import LeanLab.PrimePowerWindow.Display

/-!
# Solution: `Dudek2015.v1`

The proof follows section 2 of the paper. Lemma 4, the explicit formula for `ψ₁`, is
`lemma4_Zpatch`. The zero sum of page 5 is bounded in `SigmaRosser.lean` from Rosser's count, the
import, which `OrdinateCount.lean` restates for the ordinates of both signs. `PrimePowerWindow`
replaces Schoenfeld's bounds for `ψ - θ`, and `SmallRange.lean` checks `x < 67001` in the kernel.
The `LeanLab` files are the proof of Theorem 2 in the entry `entries/dudek2014` of
https://github.com/sthubbar/goldbach-lean, moved to this repository's toolchain.
-/

open LeanLab.Dudek2014 LeanLab.PNTPort.ExplicitPsi1 LeanLab.PNTPort.ExplicitPsi1.Trivial in
theorem Dudek2015.v1.challenge_theorem_2
    (rosser1941_v1_theorem_19 : Rosser1941.v1.theorem_19) :
    Dudek2015.v1.theorem_2 := by
  intro hRH
  have hS := SigmaRosser.sigmaBd_of_rosser (OrdinateCount.rosserN70_gZ rosser1941_v1_theorem_19)
  refine Section22.theorem2_of_lemma4_window lemma4_Zpatch ?_
  intro x hx
  obtain ⟨h0, h1⟩ := Section22.hD_small hx
  have := hS x hx
  simp only at this ⊢
  rw [sigma_patch hx]
  rwa [Zr_eq_Zreal hRH (by linarith), Zr_eq_Zreal hRH (by linarith),
    Zr_eq_Zreal hRH (by linarith)] at this
