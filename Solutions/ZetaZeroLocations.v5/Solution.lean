/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import IEANTN.Nodes.ZetaZeroLocations.v5.Conclusions
import Zeros4000to5000Solution

/-!
# Solution: `ZetaZeroLocations.v5`

The three conclusions are the theorems `Zeros4000to5000.located`, `Zeros4000to5000.unique` and
`Zeros4000to5000.count` of `Garald1/zeta-zero-locations`, pinned in `lakefile.toml`. Each zero is
checked there by a certificate evaluated in the kernel (Euler–Maclaurin, a contraction argument
and the functional equation), and the zeros are counted with the argument principle. This file
only translates those statements into the network's vocabulary, as
`Solutions/ZetaZeroLocations.v1/Solution.lean` does for `0 < Im s ≤ 1000`:

* `zetaZeroesIn Set.univ (Set.Ioc 4000 5000)` is that repository's `zerosBetween 4000 5000`;
* at a zero `s` with `4000 < Im s`, `ζ` is analytic, so `analyticOrderAt riemannZeta s = 1` gives
  `zetaOrder s = 1`;
* `ordinates_4000_5000` is that repository's `ordinates`, entry for entry.
-/

open IEANTN

namespace ZetaZeroLocationsV5Solution

theorem zetaZeroesIn_eq :
    zetaZeroesIn Set.univ (Set.Ioc 4000 5000) = Zeros4000to5000.zerosBetween 4000 5000 := by
  ext s
  simp only [zetaZeroesIn, zetaZeroes, Zeros4000to5000.zerosBetween, Set.mem_ofPred_eq,
    Set.mem_univ, Set.mem_Ioc, true_and]
  tauto

theorem ordinates_eq :
    ZetaZeroLocations.v5.ordinates_4000_5000 = Zeros4000to5000.ordinates := by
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

end ZetaZeroLocationsV5Solution

open ZetaZeroLocationsV5Solution in
theorem ZetaZeroLocations.v5.challenge_located_4000_5000 :
    ZetaZeroLocations.v5.located_4000_5000 := by
  intro s hs
  rw [zetaZeroesIn_eq] at hs
  have him : 0 < s.im := lt_trans (by norm_num) hs.2.1
  have hs1 : s ≠ 1 := by
    rintro rfl
    simp at him
  obtain ⟨hre, hord, m, hm, hclose⟩ := Zeros4000to5000.located s hs
  refine ⟨hre, zetaOrder_eq_one hs1 hord, m, ?_, hclose⟩
  rw [ordinates_eq]
  exact hm

open ZetaZeroLocationsV5Solution in
theorem ZetaZeroLocations.v5.challenge_unique_4000_5000 :
    ZetaZeroLocations.v5.unique_4000_5000 := by
  intro m hm
  rw [ordinates_eq] at hm
  exact Zeros4000to5000.unique m hm

open ZetaZeroLocationsV5Solution in
theorem ZetaZeroLocations.v5.challenge_count_4000_5000 :
    ZetaZeroLocations.v5.count_4000_5000 := by
  unfold ZetaZeroLocations.v5.count_4000_5000
  rw [zetaZeroesIn_eq]
  exact Zeros4000to5000.count
