/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import IEANTN.Vocabulary.Zeta
import IEANTN.Nodes.ZetaZeroLocations.v14.Tables

/-!
# Node `ZetaZeroLocations.v14`: the zeros of `ζ` with `9000 < Im ρ ≤ 9500`

A 500-height `computation` node splitting the `lower` half of
`ZetaZeroLocations.v10` (`9000 < Im ρ ≤ 10000`) so that each half verifies comfortably within
GitHub Actions' 360-minute job limit; `IEANTN/Bridges/ZetaZeroLocations/HalvesToV10.lean`
concatenates `v14` and `v15` into the three conclusions of `ZetaZeroLocations.v10`.

The three conclusions are the statements `located`, `unique` and `count` of
`challenge/Zeros9000to9500.lean` in `Garald1/zeta-zero-locations`, in the network's vocabulary, as
in `ZetaZeroLocations.v1`.
-/

namespace ZetaZeroLocations.v14

open IEANTN

/-- **Every zero with `9000 < Im s ≤ 9500` is simple, on the critical line, and listed:** its
ordinate is within `10⁻²⁰` of `m / 10²⁴` for some `m` in `ordinates_9000_9500`.

Imports nothing. -/
def located_9000_9500 : Prop :=
  ∀ s ∈ zetaZeroesIn Set.univ (Set.Ioc 9000 9500), s.re = 1 / 2 ∧ zetaOrder s = 1 ∧
    ∃ m ∈ ordinates_9000_9500, |s.im - (m : ℝ) / 10 ^ 24| ≤ 1 / 10 ^ 20

/-- **Each listed `m` has exactly one zero near it:** exactly one zero of `ζ` has its ordinate
within `10⁻²⁰` of `m / 10²⁴`.

Imports nothing. -/
def unique_9000_9500 : Prop :=
  ∀ m ∈ ordinates_9000_9500,
    ∃! s : ℂ, s ∈ zetaZeroes ∧ |s.im - (m : ℝ) / 10 ^ 24| ≤ 1 / 10 ^ 20

/-- **There are exactly 580 zeros with `9000 < Im s ≤ 9500`.**

`Set.ncard` of an infinite set is `0`, so this also says the set is finite.

Imports nothing. -/
def count_9000_9500 : Prop :=
  (zetaZeroesIn Set.univ (Set.Ioc 9000 9500)).ncard = 580

end ZetaZeroLocations.v14
