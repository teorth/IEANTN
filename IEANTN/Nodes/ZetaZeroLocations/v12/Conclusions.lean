/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import IEANTN.Vocabulary.Zeta
import IEANTN.Nodes.ZetaZeroLocations.v12.Tables

/-!
# Node `ZetaZeroLocations.v12`: the zeros of `ζ` with `8000 < Im ρ ≤ 8500`

A 500-height `computation` node splitting the `lower` half of
`ZetaZeroLocations.v9` (`8000 < Im ρ ≤ 9000`) so that each half verifies comfortably within
GitHub Actions' 360-minute job limit; `IEANTN/Bridges/ZetaZeroLocations/HalvesToV9.lean`
concatenates `v12` and `v13` into the three conclusions of `ZetaZeroLocations.v9`.

The three conclusions are the statements `located`, `unique` and `count` of
`challenge/Zeros8000to8500.lean` in `Garald1/zeta-zero-locations`, in the network's vocabulary, as
in `ZetaZeroLocations.v1`.
-/

namespace ZetaZeroLocations.v12

open IEANTN

/-- **Every zero with `8000 < Im s ≤ 8500` is simple, on the critical line, and listed:** its
ordinate is within `10⁻²⁰` of `m / 10²⁴` for some `m` in `ordinates_8000_8500`.

Imports nothing. -/
def located_8000_8500 : Prop :=
  ∀ s ∈ zetaZeroesIn Set.univ (Set.Ioc 8000 8500), s.re = 1 / 2 ∧ zetaOrder s = 1 ∧
    ∃ m ∈ ordinates_8000_8500, |s.im - (m : ℝ) / 10 ^ 24| ≤ 1 / 10 ^ 20

/-- **Each listed `m` has exactly one zero near it:** exactly one zero of `ζ` has its ordinate
within `10⁻²⁰` of `m / 10²⁴`.

Imports nothing. -/
def unique_8000_8500 : Prop :=
  ∀ m ∈ ordinates_8000_8500,
    ∃! s : ℂ, s ∈ zetaZeroes ∧ |s.im - (m : ℝ) / 10 ^ 24| ≤ 1 / 10 ^ 20

/-- **There are exactly 572 zeros with `8000 < Im s ≤ 8500`.**

`Set.ncard` of an infinite set is `0`, so this also says the set is finite.

Imports nothing. -/
def count_8000_8500 : Prop :=
  (zetaZeroesIn Set.univ (Set.Ioc 8000 8500)).ncard = 572

end ZetaZeroLocations.v12
