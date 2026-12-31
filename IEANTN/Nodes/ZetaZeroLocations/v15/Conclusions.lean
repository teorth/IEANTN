/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import IEANTN.Vocabulary.Zeta
import IEANTN.Nodes.ZetaZeroLocations.v15.Tables

/-!
# Node `ZetaZeroLocations.v15`: the zeros of `ζ` with `9500 < Im ρ ≤ 10000`

A 500-height `computation` node splitting the `upper` half of
`ZetaZeroLocations.v10` (`9000 < Im ρ ≤ 10000`) so that each half verifies comfortably within
GitHub Actions' 360-minute job limit; `IEANTN/Bridges/ZetaZeroLocations/HalvesToV10.lean`
concatenates `v14` and `v15` into the three conclusions of `ZetaZeroLocations.v10`.

The three conclusions are the statements `located`, `unique` and `count` of
`challenge/Zeros9500to10000.lean` in `Garald1/zeta-zero-locations`, in the network's vocabulary, as
in `ZetaZeroLocations.v1`.
-/

namespace ZetaZeroLocations.v15

open IEANTN

/-- **Every zero with `9500 < Im s ≤ 10000` is simple, on the critical line, and listed:** its
ordinate is within `10⁻²⁰` of `m / 10²⁴` for some `m` in `ordinates_9500_10000`.

Imports nothing. -/
def located_9500_10000 : Prop :=
  ∀ s ∈ zetaZeroesIn Set.univ (Set.Ioc 9500 10000), s.re = 1 / 2 ∧ zetaOrder s = 1 ∧
    ∃ m ∈ ordinates_9500_10000, |s.im - (m : ℝ) / 10 ^ 24| ≤ 1 / 10 ^ 20

/-- **Each listed `m` has exactly one zero near it:** exactly one zero of `ζ` has its ordinate
within `10⁻²⁰` of `m / 10²⁴`.

Imports nothing. -/
def unique_9500_10000 : Prop :=
  ∀ m ∈ ordinates_9500_10000,
    ∃! s : ℂ, s ∈ zetaZeroes ∧ |s.im - (m : ℝ) / 10 ^ 24| ≤ 1 / 10 ^ 20

/-- **There are exactly 584 zeros with `9500 < Im s ≤ 10000`.**

`Set.ncard` of an infinite set is `0`, so this also says the set is finite.

Imports nothing. -/
def count_9500_10000 : Prop :=
  (zetaZeroesIn Set.univ (Set.Ioc 9500 10000)).ncard = 584

end ZetaZeroLocations.v15
