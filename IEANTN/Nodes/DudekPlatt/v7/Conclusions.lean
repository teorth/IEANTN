/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant (AI-assisted)
-/
import IEANTN.Vocabulary.PrimeCounting

/-!
# Node `DudekPlatt.v7`

An explicit two-sided remainder for Ramanujan's gap. The estimate already
forces the sign on its entire domain. In particular it implies Theorem 1.1
of Christian Axler, *On Ramanujan's prime counting inequality*, arXiv:2207.02486v2.
-/

namespace DudekPlatt.v7

open IEANTN Real

/-- Quantitative Ramanujan inequality. In units of `x² / L⁹`, where `L = log x`,
the gap is within `31631600000` of `L³ + 14L² + 145L` for `L ≥ 3157.9`.
The polynomial comes from Hassani's expansion, with the sign reversed. -/
noncomputable def ramanujan_gap : Prop :=
  ∀ x : ℝ, exp 3157.9 ≤ x →
    |(exp 1 * x / log x * primeCounting (x / exp 1) - primeCounting x ^ 2) *
      log x ^ 9 / x ^ 2 - (log x ^ 3 + 14 * log x ^ 2 + 145 * log x)| ≤ 31631600000

/-- **Axler, Theorem 1.1**: Ramanujan's prime counting inequality for `x ≥ exp 3158.442`. -/
noncomputable def ramanujan_inequality_3158_442 : Prop :=
  ∀ x : ℝ, exp 3158.442 ≤ x →
    primeCounting x ^ 2 < exp 1 * x / log x * primeCounting (x / exp 1)

end DudekPlatt.v7
