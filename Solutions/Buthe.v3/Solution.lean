/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Solution.Endpoints
import Solution.Primitive
import Solution.Psi
import Solution.Witnesses

/-!
# Büthe's Lemma 3 with the corrected sign and the original 5

Partial summation gives an integral of `(t - θ(t)) / √t` against
`dt / (√t log² t)`. Replacing this ratio everywhere by `C` or `c` loses too
much: the required bound (6.14) on the mass of that measure is false.

`Weighted` instead estimates how much is lost in each replacement. Both
slacks are nonnegative pointwise. Test them against a smaller weight built
from `K(s) = P(s) + 3 P(4s)`, where `P` is the derivative of a sum over
multiples. `Primitive` supplies the kernel estimates. The important one
comes from `Cancellation`: summing over multiples turns the von Mangoldt
function into a logarithm, so a weighted integral of the discrepancy for `ψ`
can be controlled without a prime number theorem. Prime powers account for
the difference between `ψ` and `θ`.

`Endpoints` controls the excess mass by calculus. When there is an excess,
the interval contains one of two points where `C ≥ 1.8`. `Witnesses` checks
these points using log factorials, and `Psi` handles the small arguments
in the prime power estimates. Both finite checks use kernel reduction.
-/

open Buthe.Weighted

theorem Buthe.v3.challenge_lemma_3_bounds : Buthe.v3.lemma_3_bounds :=
  of_primitive primitive psiBounds endpoints witnesses
