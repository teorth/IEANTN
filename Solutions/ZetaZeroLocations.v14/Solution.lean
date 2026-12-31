/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import IEANTN.Nodes.ZetaZeroLocations.v14.Conclusions
import Zeros9000to9500Solution

/-!
# Solution: `ZetaZeroLocations.v14`

The three conclusions are the theorems `Zeros9000to9500.located`, `Zeros9000to9500.unique` and
`Zeros9000to9500.count` of `Garald1/zeta-zero-locations`, pinned in `lakefile.toml`. Each zero is
checked there by a certificate evaluated in the kernel (Euler–Maclaurin, a contraction argument
and the functional equation), and the zeros are counted with the argument principle. This file
only translates those statements into the network's vocabulary, as
`Solutions/ZetaZeroLocations.v1/Solution.lean` does for `0 < Im s ≤ 1000`:

* `zetaZeroesIn Set.univ (Set.Ioc 9000 9500)` is that repository's `zerosBetween 9000 9500`;
* at a zero `s` with `9000 < Im s`, `ζ` is analytic, so `analyticOrderAt riemannZeta s = 1` gives
  `zetaOrder s = 1`;
* `ordinates_9000_9500` is that repository's `ordinates`, entry for entry.
-/

open IEANTN

namespace ZetaZeroLocationsV14Solution

theorem zetaZeroesIn_eq :
    zetaZeroesIn Set.univ (Set.Ioc 9000 9500) = Zeros9000to9500.zerosBetween 9000 9500 := by
  ext s
  simp only [zetaZeroesIn, zetaZeroes, Zeros9000to9500.zerosBetween, Set.mem_ofPred_eq,
    Set.mem_univ, Set.mem_Ioc, true_and]
  tauto

theorem ordinates_eq :
    ZetaZeroLocations.v14.ordinates_9000_9500 = Zeros9000to9500.ordinates := by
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

end ZetaZeroLocationsV14Solution

open ZetaZeroLocationsV14Solution in
theorem ZetaZeroLocations.v14.challenge_located_9000_9500 :
    ZetaZeroLocations.v14.located_9000_9500 := by
  intro s hs
  rw [zetaZeroesIn_eq] at hs
  have him : 0 < s.im := lt_trans (by norm_num) hs.2.1
  have hs1 : s ≠ 1 := by
    rintro rfl
    simp at him
  obtain ⟨hre, hord, m, hm, hclose⟩ := Zeros9000to9500.located s hs
  refine ⟨hre, zetaOrder_eq_one hs1 hord, m, ?_, hclose⟩
  rw [ordinates_eq]
  exact hm

open ZetaZeroLocationsV14Solution in
theorem ZetaZeroLocations.v14.challenge_unique_9000_9500 :
    ZetaZeroLocations.v14.unique_9000_9500 := by
  intro m hm
  rw [ordinates_eq] at hm
  exact Zeros9000to9500.unique m hm

open ZetaZeroLocationsV14Solution in
theorem ZetaZeroLocations.v14.challenge_count_9000_9500 :
    ZetaZeroLocations.v14.count_9000_9500 := by
  unfold ZetaZeroLocations.v14.count_9000_9500
  rw [zetaZeroesIn_eq]
  exact Zeros9000to9500.count
