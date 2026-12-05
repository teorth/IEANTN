/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import IEANTN.Nodes.ZetaZeroLocations.v2.Conclusions
import Zeros1000to2000Solution

/-!
# Solution: `ZetaZeroLocations.v2`

The three conclusions are the theorems `Zeros1000to2000.located`, `Zeros1000to2000.unique` and
`Zeros1000to2000.count` of `Garald1/zeta-zero-locations`, pinned in `lakefile.toml`. Each zero is
checked there by a certificate evaluated in the kernel (Euler–Maclaurin, a contraction argument
and the functional equation), and the zeros are counted with the argument principle. This file
only translates those statements into the network's vocabulary, as
`Solutions/ZetaZeroLocations.v1/Solution.lean` does for `0 < Im s ≤ 1000`:

* `zetaZeroesIn Set.univ (Set.Ioc 1000 2000)` is that repository's `zerosBetween 1000 2000`;
* at a zero `s` with `1000 < Im s`, `ζ` is analytic, so `analyticOrderAt riemannZeta s = 1` gives
  `zetaOrder s = 1`;
* `ordinates_1000_2000` is that repository's `ordinates`, entry for entry.
-/

open IEANTN

namespace ZetaZeroLocationsV2Solution

theorem zetaZeroesIn_eq :
    zetaZeroesIn Set.univ (Set.Ioc 1000 2000) = Zeros1000to2000.zerosBetween 1000 2000 := by
  ext s
  simp only [zetaZeroesIn, zetaZeroes, Zeros1000to2000.zerosBetween, Set.mem_ofPred_eq,
    Set.mem_univ, Set.mem_Ioc, true_and]
  tauto

theorem ordinates_eq :
    ZetaZeroLocations.v2.ordinates_1000_2000 = Zeros1000to2000.ordinates := by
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

end ZetaZeroLocationsV2Solution

open ZetaZeroLocationsV2Solution in
theorem ZetaZeroLocations.v2.challenge_located_1000_2000 :
    ZetaZeroLocations.v2.located_1000_2000 := by
  intro s hs
  rw [zetaZeroesIn_eq] at hs
  have him : 0 < s.im := lt_trans (by norm_num) hs.2.1
  have hs1 : s ≠ 1 := by
    rintro rfl
    simp at him
  obtain ⟨hre, hord, m, hm, hclose⟩ := Zeros1000to2000.located s hs
  refine ⟨hre, zetaOrder_eq_one hs1 hord, m, ?_, hclose⟩
  rw [ordinates_eq]
  exact hm

open ZetaZeroLocationsV2Solution in
theorem ZetaZeroLocations.v2.challenge_unique_1000_2000 :
    ZetaZeroLocations.v2.unique_1000_2000 := by
  intro m hm
  rw [ordinates_eq] at hm
  exact Zeros1000to2000.unique m hm

open ZetaZeroLocationsV2Solution in
theorem ZetaZeroLocations.v2.challenge_count_1000_2000 :
    ZetaZeroLocations.v2.count_1000_2000 := by
  unfold ZetaZeroLocations.v2.count_1000_2000
  rw [zetaZeroesIn_eq]
  exact Zeros1000to2000.count
