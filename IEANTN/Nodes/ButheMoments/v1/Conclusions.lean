/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Buthe.v2.Conclusions

/-!
# Finite inputs for Büthe's Lemma 3

`certificate.py` checks these inequalities by a single segmented sieve with rational bounds
on all transcendental quantities. This is numerical evidence, not a Lean proof.
-/

namespace ButheMoments.v1

open Real

/-- The sign needed to discard a prefix of the integral in (6.17). -/
noncomputable def theta_le : Prop :=
  ∀ t ∈ Set.Icc (10 : ℝ) (exp 20), Chebyshev.theta t ≤ t

/-- Two values that force `C ≥ 1.7` when the interval contains the corresponding point. -/
noncomputable def witnesses : Prop :=
  17 / 10 ≤ (3593310 - Chebyshev.theta 3593310) / sqrt 3593310 ∧
  17 / 10 ≤ (36917098 - Chebyshev.theta 36917098) / sqrt 36917098

/-- By (6.17), `A(10) - A(y)` is the integral of `(t - θ(t))/(t log² t)` from `10` to `y`.
Only differences occur, so the convention for the additive constant in `li` is immaterial. -/
noncomputable def moments : Prop :=
  Buthe.v2.lemma3A 10 - Buthe.v2.lemma3A (exp 16) ≤ 39 ∧
  Buthe.v2.lemma3A 10 - Buthe.v2.lemma3A (exp 20) ≤ 155

end ButheMoments.v1
