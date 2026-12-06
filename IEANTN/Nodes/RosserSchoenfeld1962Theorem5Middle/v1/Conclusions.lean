/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import IEANTN.Nodes.RosserSchoenfeld1962MertensConstant.v1.Conclusions

/-!
# The finite middle interval for Rosser-Schoenfeld Theorem 5

The constant is exactly the series in (2.7), already identified with the
prime-reciprocal limit. The finite result preserves both original strict
inequalities and includes both endpoints. It replaces the use of Theorem 20
on this interval; it does not assert the stronger Theorem 20 estimate.
-/

open RosserSchoenfeld1962Theorem5.v1 (primeReciprocalSum)
open RosserSchoenfeld1962MertensConstant.v1 (seriesConstant)

namespace RosserSchoenfeld1962Theorem5Middle.v1

/-- A strict upper bound for the common Meissel-Mertens series constant,
obtained from the existing prime table through 680 and a finite-product estimate. -/
def series_constant_lt : Prop := seriesConstant < (2617 : ℝ) / 10000

/-- Both strict inequalities (3.17)-(3.18) on the closed finite interval
`681 <= x <= 10^5`, using the inclusive sum over primes `p <= x`. -/
def middle_band : Prop :=
  ∀ x : ℝ, 681 ≤ x → x ≤ (10 : ℝ) ^ (5 : ℕ) →
    Real.log (Real.log x) + seriesConstant - 1 / (2 * Real.log x ^ 2) <
      primeReciprocalSum x ∧
    primeReciprocalSum x <
      Real.log (Real.log x) + seriesConstant + 1 / (2 * Real.log x ^ 2)

end RosserSchoenfeld1962Theorem5Middle.v1
