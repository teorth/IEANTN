/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import IEANTN.Nodes.ZetaZeroLocations.v8.Conclusions
import Zeros7000to8000Solution

/-!
# Solution: `ZetaZeroLocations.v8`

The three conclusions are the theorems `Zeros7000to8000.located`, `Zeros7000to8000.unique` and
`Zeros7000to8000.count` of `Garald1/zeta-zero-locations`, pinned in `lakefile.toml`. Each zero is
checked there by a certificate evaluated in the kernel (Euler–Maclaurin, a contraction argument
and the functional equation), and the zeros are counted with the argument principle. This file
only translates those statements into the network's vocabulary, as
`Solutions/ZetaZeroLocations.v1/Solution.lean` does for `0 < Im s ≤ 1000`:

* `zetaZeroesIn Set.univ (Set.Ioc 7000 8000)` is that repository's `zerosBetween 7000 8000`;
* at a zero `s` with `7000 < Im s`, `ζ` is analytic, so `analyticOrderAt riemannZeta s = 1` gives
  `zetaOrder s = 1`;
* `ordinates_7000_8000` is that repository's `ordinates`, entry for entry.
-/

open IEANTN

namespace ZetaZeroLocationsV8Solution

theorem zetaZeroesIn_eq :
    zetaZeroesIn Set.univ (Set.Ioc 7000 8000) = Zeros7000to8000.zerosBetween 7000 8000 := by
  ext s
  simp only [zetaZeroesIn, zetaZeroes, Zeros7000to8000.zerosBetween, Set.mem_ofPred_eq,
    Set.mem_univ, Set.mem_Ioc, true_and]
  tauto

theorem ordinates_eq :
    ZetaZeroLocations.v8.ordinates_7000_8000 = Zeros7000to8000.ordinates := by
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

end ZetaZeroLocationsV8Solution

open ZetaZeroLocationsV8Solution in
theorem ZetaZeroLocations.v8.challenge_located_7000_8000 :
    ZetaZeroLocations.v8.located_7000_8000 := by
  intro s hs
  rw [zetaZeroesIn_eq] at hs
  have him : 0 < s.im := lt_trans (by norm_num) hs.2.1
  have hs1 : s ≠ 1 := by
    rintro rfl
    simp at him
  obtain ⟨hre, hord, m, hm, hclose⟩ := Zeros7000to8000.located s hs
  refine ⟨hre, zetaOrder_eq_one hs1 hord, m, ?_, hclose⟩
  rw [ordinates_eq]
  exact hm

open ZetaZeroLocationsV8Solution in
theorem ZetaZeroLocations.v8.challenge_unique_7000_8000 :
    ZetaZeroLocations.v8.unique_7000_8000 := by
  intro m hm
  rw [ordinates_eq] at hm
  exact Zeros7000to8000.unique m hm

open ZetaZeroLocationsV8Solution in
theorem ZetaZeroLocations.v8.challenge_count_7000_8000 :
    ZetaZeroLocations.v8.count_7000_8000 := by
  unfold ZetaZeroLocations.v8.count_7000_8000
  rw [zetaZeroesIn_eq]
  exact Zeros7000to8000.count
