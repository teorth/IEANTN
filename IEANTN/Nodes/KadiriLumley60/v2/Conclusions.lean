/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard, Teddy Tennant
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
# Node `KadiriLumley60.v2`: prime in short interval above `exp 60`

Proves the exact statement of `KadiriLumley.v1.prime_in_interval_above_exp_60` from
Habiba Kadiri and Allysa Lumley, *Short effective intervals containing primes*,
Integers **14** (2014), Paper No. A61 (Table 2, row `log x₀ = 60`):

for every real `x ≥ exp 60`, there is a prime `p` with `x * (1 - 1 / 1966196911) < p < x`.

**Why a second version.** `KadiriLumley60.v1` proves the same statement but converts Büthe's
`ψ` bound to `θ` through `BKLNW.v2.corollary_5_1`, which brings every input of BKLNW's Table 8
along with it. That conversion only needs `(ψ(y) − θ(y)) / y ≤ 3·10⁻¹²` for `y ≥ e⁵⁵`, and
Rosser and Schoenfeld's `ψ(y) − θ(y) < 1.42620 √y` (`RosserSchoenfeld1962.v4.equation_3_36`,
proved in Lean) gives at most `1.63·10⁻¹²` there. So this version is proved in
`Solutions/KadiriLumley60.v2/` from `PlattTrudgian.v1.rh_up_to`,
`Buthe2016.v1.theorem_1_table2` (row `b = 55`), `RosserSchoenfeld1962.v4.equation_3_36` and
`PrimeInterval.v1.numericalBound_hasPrimeInInterval`. The last two are proved in Lean, so the
first two are the only unproved inputs.
-/

namespace KadiriLumley60.v2

open Real

/-- **A prime in `(x(1 − 1/1 966 196 911), x)` for every `x ≥ exp 60`.**

Identical to `KadiriLumley.v1.prime_in_interval_above_exp_60`, proved in
`Solutions/KadiriLumley60.v2/` from `PlattTrudgian.v1.rh_up_to`,
`Buthe2016.v1.theorem_1_table2`, `RosserSchoenfeld1962.v4.equation_3_36`, and
`PrimeInterval.v1.numericalBound_hasPrimeInInterval`. -/
def prime_in_interval_above_exp_60 : Prop :=
  ∀ x : ℝ, exp 60 ≤ x →
    ∃ p : ℕ, Nat.Prime p ∧ x * (1 - 1 / 1966196911) < p ∧ (p : ℝ) < x

end KadiriLumley60.v2
