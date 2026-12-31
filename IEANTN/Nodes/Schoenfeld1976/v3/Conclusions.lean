/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Vocabulary.Zeta
import Mathlib.NumberTheory.Chebyshev

/-!
# Schoenfeld (1976), Theorem 7*, equation (5.6*)

This pipeline isolates `Schoenfeld1976.v1.theta_log_5_6`, including its finite RH
premise. It combines the companion estimates in v2 with Büthe's square root
bound and a finite certificate for the lower bound on `[758711, 1300000]`.
-/

namespace Schoenfeld1976.v3

/-- The two-sided logarithmic bound for `θ` in Theorem 7*, p. 357. -/
def theta_log_5_6 : Prop :=
  IEANTN.RiemannHypothesisUpTo 1894438.5122 → ∀ x : ℝ, 758711 ≤ x →
    |Chebyshev.theta x - x| < 0.0239922 * x / Real.log x

end Schoenfeld1976.v3
