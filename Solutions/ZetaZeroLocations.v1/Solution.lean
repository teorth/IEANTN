/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import IEANTN.Nodes.ZetaZeroLocations.v1.Conclusions
import Zeros0to1000Solution

/-!
# Solution: `ZetaZeroLocations.v1`

The three conclusions are the theorems `Zeros0to1000.located`, `Zeros0to1000.unique` and
`Zeros0to1000.count` of `Garald1/zeta-zero-locations`, pinned in `lakefile.toml`. Each zero is
checked there by a certificate evaluated in the kernel (Euler–Maclaurin, a contraction argument
and the functional equation), and the zeros are counted with the argument principle. This file
only translates those statements into the network's vocabulary:

* `zetaZeroesIn Set.univ (Set.Ioc 0 1000)` is that repository's `zerosBetween 0 1000`;
* at a zero `s` with `0 < Im s`, `ζ` is analytic, so `analyticOrderAt riemannZeta s = 1` gives
  `zetaOrder s = 1`;
* `ordinates_0_1000` is that repository's `ordinates`, entry for entry.
-/

open IEANTN

namespace ZetaZeroLocationsV1Solution

theorem zetaZeroesIn_eq :
    zetaZeroesIn Set.univ (Set.Ioc 0 1000) = Zeros0to1000.zerosBetween 0 1000 := by
  ext s
  simp only [zetaZeroesIn, zetaZeroes, Zeros0to1000.zerosBetween, Set.mem_ofPred_eq,
    Set.mem_univ, Set.mem_Ioc, true_and]
  tauto

theorem ordinates_eq : ZetaZeroLocations.v1.ordinates_0_1000 = Zeros0to1000.ordinates := by
  rfl

/-- Away from its pole `ζ` is analytic, so its meromorphic order is its analytic order. -/
theorem zetaOrder_eq_one {s : ℂ} (hs : s ≠ 1) (h : analyticOrderAt riemannZeta s = 1) :
    zetaOrder s = 1 := by
  have hd : DifferentiableOn ℂ riemannZeta {1}ᶜ := fun z hz =>
    (differentiableAt_riemannZeta hz).differentiableWithinAt
  have hA : AnalyticAt ℂ riemannZeta s := hd.analyticAt (isOpen_compl_singleton.mem_nhds hs)
  unfold zetaOrder
  rw [hA.meromorphicOrderAt_eq, h]
  rfl

end ZetaZeroLocationsV1Solution

open ZetaZeroLocationsV1Solution in
theorem ZetaZeroLocations.v1.challenge_located_0_1000 : ZetaZeroLocations.v1.located_0_1000 := by
  intro s hs
  rw [zetaZeroesIn_eq] at hs
  have him : 0 < s.im := hs.2.1
  have hs1 : s ≠ 1 := by
    rintro rfl
    simp at him
  obtain ⟨hre, hord, m, hm, hclose⟩ := Zeros0to1000.located s hs
  refine ⟨hre, zetaOrder_eq_one hs1 hord, m, ?_, hclose⟩
  rw [ordinates_eq]
  exact hm

open ZetaZeroLocationsV1Solution in
theorem ZetaZeroLocations.v1.challenge_unique_0_1000 : ZetaZeroLocations.v1.unique_0_1000 := by
  intro m hm
  rw [ordinates_eq] at hm
  exact Zeros0to1000.unique m hm

open ZetaZeroLocationsV1Solution in
theorem ZetaZeroLocations.v1.challenge_count_0_1000 : ZetaZeroLocations.v1.count_0_1000 := by
  unfold ZetaZeroLocations.v1.count_0_1000
  rw [zetaZeroesIn_eq]
  exact Zeros0to1000.count
