/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import IEANTN.Nodes.Pomerance2011.v1.Conclusions
import LeanLab.HelfgottMajor.PomeranceInt682

/-!
# Solution: `Pomerance2011.v1`

Both cases of Pomerance's Theorem 1 follow from
`LeanLab.HelfgottMajor.PomeranceInt682.pomerance_theorem_1_int`, the Landau–Bateman argument of
Sections 2 to 4 of the paper. The `LeanLab` files are the proof of the entry
`entries/pomerance2011` of https://github.com/sthubbar/goldbach-lean, moved to this repository's
toolchain.
-/

open LeanLab.HelfgottMajor.PomeranceInt682

theorem Pomerance2011.v1.challenge_theorem_1_even : Pomerance2011.v1.theorem_1_even := by
  intro q _ hq χ hχ heven M N
  have h := pomerance_theorem_1_int χ hχ hq M N
  have h1 : χ (-1) = 1 := heven
  rwa [if_pos h1] at h

theorem Pomerance2011.v1.challenge_theorem_1_odd : Pomerance2011.v1.theorem_1_odd := by
  intro q _ hq χ hχ hodd M N
  have h := pomerance_theorem_1_int χ hχ hq M N
  have h1 : χ (-1) ≠ 1 := by
    have h2 : χ (-1) = -1 := hodd
    rw [h2]
    norm_num
  rwa [if_neg h1] at h
