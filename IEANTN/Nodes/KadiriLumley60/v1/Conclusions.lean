/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
# Node `KadiriLumley60.v1`: prime in short interval above `exp 60`

Proves the exact statement of `KadiriLumley.v1.prime_in_interval_above_exp_60` from
Habiba Kadiri and Allysa Lumley, *Short effective intervals containing primes*,
Integers **14** (2014), Paper No. A61 (Table 2, row `log x₀ = 60`):

for every real `x ≥ exp 60`, there is a prime `p` with `x * (1 - 1 / 1966196911) < p < x`.

**Why this is its own pipeline node.** `KadiriLumley.v1` keeps the paper's conclusions under a
`literature` justification. This pipeline node isolates the `exp 60` row verbatim (with the
identical canonical statement fingerprint) and proves it in `Solutions/KadiriLumley60.v1/` from
`PlattTrudgian.v1.rh_up_to`, `Buthe2016.v1.theorem_1_table2` (row `b = 55`), and the already
Comparator-verified `BKLNW.v2.corollary_5_1` and
`PrimeInterval.v1.numericalBound_hasPrimeInInterval`.
-/

namespace KadiriLumley60.v1

open Real

/-- **A prime in `(x(1 − 1/1 966 196 911), x)` for every `x ≥ exp 60`.**

Identical to `KadiriLumley.v1.prime_in_interval_above_exp_60`, proved in
`Solutions/KadiriLumley60.v1/` from `PlattTrudgian.v1.rh_up_to`,
`Buthe2016.v1.theorem_1_table2`, `BKLNW.v2.corollary_5_1`, and
`PrimeInterval.v1.numericalBound_hasPrimeInInterval`. -/
def prime_in_interval_above_exp_60 : Prop :=
  ∀ x : ℝ, exp 60 ≤ x →
    ∃ p : ℕ, Nat.Prime p ∧ x * (1 - 1 / 1966196911) < p ∧ (p : ℝ) < x

end KadiriLumley60.v1
