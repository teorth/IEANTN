/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import IEANTN.Nodes.ZetaZeroLocations.v7.Conclusions
import Zeros6000to7000Solution

/-!
# Solution: `ZetaZeroLocations.v7`

The three conclusions are the theorems `Zeros6000to7000.located`, `Zeros6000to7000.unique` and
`Zeros6000to7000.count` of `Garald1/zeta-zero-locations`, pinned in `lakefile.toml`. Each zero is
checked there by a certificate evaluated in the kernel (Euler–Maclaurin, a contraction argument
and the functional equation), and the zeros are counted with the argument principle. This file
only translates those statements into the network's vocabulary, as
`Solutions/ZetaZeroLocations.v1/Solution.lean` does for `0 < Im s ≤ 1000`:

* `zetaZeroesIn Set.univ (Set.Ioc 6000 7000)` is that repository's `zerosBetween 6000 7000`;
* at a zero `s` with `6000 < Im s`, `ζ` is analytic, so `analyticOrderAt riemannZeta s = 1` gives
  `zetaOrder s = 1`;
* `ordinates_6000_7000` is that repository's `ordinates`, entry for entry.
-/

open IEANTN

namespace ZetaZeroLocationsV7Solution

theorem zetaZeroesIn_eq :
    zetaZeroesIn Set.univ (Set.Ioc 6000 7000) = Zeros6000to7000.zerosBetween 6000 7000 := by
  ext s
  simp only [zetaZeroesIn, zetaZeroes, Zeros6000to7000.zerosBetween, Set.mem_ofPred_eq,
    Set.mem_univ, Set.mem_Ioc, true_and]
  tauto

theorem ordinates_eq :
    ZetaZeroLocations.v7.ordinates_6000_7000 = Zeros6000to7000.ordinates := by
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

end ZetaZeroLocationsV7Solution

open ZetaZeroLocationsV7Solution in
theorem ZetaZeroLocations.v7.challenge_located_6000_7000 :
    ZetaZeroLocations.v7.located_6000_7000 := by
  intro s hs
  rw [zetaZeroesIn_eq] at hs
  have him : 0 < s.im := lt_trans (by norm_num) hs.2.1
  have hs1 : s ≠ 1 := by
    rintro rfl
    simp at him
  obtain ⟨hre, hord, m, hm, hclose⟩ := Zeros6000to7000.located s hs
  refine ⟨hre, zetaOrder_eq_one hs1 hord, m, ?_, hclose⟩
  rw [ordinates_eq]
  exact hm

open ZetaZeroLocationsV7Solution in
theorem ZetaZeroLocations.v7.challenge_unique_6000_7000 :
    ZetaZeroLocations.v7.unique_6000_7000 := by
  intro m hm
  rw [ordinates_eq] at hm
  exact Zeros6000to7000.unique m hm

open ZetaZeroLocationsV7Solution in
theorem ZetaZeroLocations.v7.challenge_count_6000_7000 :
    ZetaZeroLocations.v7.count_6000_7000 := by
  unfold ZetaZeroLocations.v7.count_6000_7000
  rw [zetaZeroesIn_eq]
  exact Zeros6000to7000.count
