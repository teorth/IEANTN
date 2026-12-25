/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import IEANTN.Nodes.ZetaZeroLocations.v12.Conclusions
import Zeros8000to8500Solution

/-!
# Solution: `ZetaZeroLocations.v12`

The three conclusions are the theorems `Zeros8000to8500.located`, `Zeros8000to8500.unique` and
`Zeros8000to8500.count` of `Garald1/zeta-zero-locations`, pinned in `lakefile.toml`. Each zero is
checked there by a certificate evaluated in the kernel (Euler–Maclaurin, a contraction argument
and the functional equation), and the zeros are counted with the argument principle. This file
only translates those statements into the network's vocabulary, as
`Solutions/ZetaZeroLocations.v1/Solution.lean` does for `0 < Im s ≤ 1000`:

* `zetaZeroesIn Set.univ (Set.Ioc 8000 8500)` is that repository's `zerosBetween 8000 8500`;
* at a zero `s` with `8000 < Im s`, `ζ` is analytic, so `analyticOrderAt riemannZeta s = 1` gives
  `zetaOrder s = 1`;
* `ordinates_8000_8500` is that repository's `ordinates`, entry for entry.
-/

open IEANTN

namespace ZetaZeroLocationsV12Solution

theorem zetaZeroesIn_eq :
    zetaZeroesIn Set.univ (Set.Ioc 8000 8500) = Zeros8000to8500.zerosBetween 8000 8500 := by
  ext s
  simp only [zetaZeroesIn, zetaZeroes, Zeros8000to8500.zerosBetween, Set.mem_ofPred_eq,
    Set.mem_univ, Set.mem_Ioc, true_and]
  tauto

theorem ordinates_eq :
    ZetaZeroLocations.v12.ordinates_8000_8500 = Zeros8000to8500.ordinates := by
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

end ZetaZeroLocationsV12Solution

open ZetaZeroLocationsV12Solution in
theorem ZetaZeroLocations.v12.challenge_located_8000_8500 :
    ZetaZeroLocations.v12.located_8000_8500 := by
  intro s hs
  rw [zetaZeroesIn_eq] at hs
  have him : 0 < s.im := lt_trans (by norm_num) hs.2.1
  have hs1 : s ≠ 1 := by
    rintro rfl
    simp at him
  obtain ⟨hre, hord, m, hm, hclose⟩ := Zeros8000to8500.located s hs
  refine ⟨hre, zetaOrder_eq_one hs1 hord, m, ?_, hclose⟩
  rw [ordinates_eq]
  exact hm

open ZetaZeroLocationsV12Solution in
theorem ZetaZeroLocations.v12.challenge_unique_8000_8500 :
    ZetaZeroLocations.v12.unique_8000_8500 := by
  intro m hm
  rw [ordinates_eq] at hm
  exact Zeros8000to8500.unique m hm

open ZetaZeroLocationsV12Solution in
theorem ZetaZeroLocations.v12.challenge_count_8000_8500 :
    ZetaZeroLocations.v12.count_8000_8500 := by
  unfold ZetaZeroLocations.v12.count_8000_8500
  rw [zetaZeroesIn_eq]
  exact Zeros8000to8500.count
