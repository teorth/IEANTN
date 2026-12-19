/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rahim Iqbal (AI-assisted)
-/
import IEANTN.Vocabulary.PrimeCounting
import IEANTN.Vocabulary.Numerics

/-!
# Node `DudekPlattNumerics.v5`

Two sharpened explicit two-sided bounds on `π(x)` derived in Lean by the whole-range
partial-summation machinery (`Solutions/DudekPlattNumerics.v5`), completing both routes of
Issue #63:

1. **`pi_two_sided_route_a`** (Route A, `R = 6.455`, from `Trudgian2016.v1.theorem_1_theta`):
   at Dudek and Platt's own `xₐ = exp(9656.8)` and `R = 6.455`, we have
   `f_{6.455}(9656.8) = 3219.8122… < 3220` (whereas Dudek–Platt chose `a = 3223`). Using `3220`
   yields the clean integer constants `mₐ = −3101`, `Mₐ = 3341` for all `x > exp(9656.8)`.
   This strictly implies `DudekPlattNumerics.v1.pi_two_sided_paper` (`−3103.33` / `3343.48`, see
   `IEANTN/Bridges/DudekPlattNumerics/V5ToV1.lean`) and gives enough room for
   `DudekPlatt.v3.criterion` to recover Dudek–Platt's own `exp(9657.8)` and `exp(9658)` under the
   repaired criterion with more than `6.16` log-units of slack.

2. **`pi_two_sided_footnote_9392`** (Route B1, `R = 6.315`, from `MT.v2.corollary_1`):
   tightening `DudekPlattNumerics.v4`'s `xₐ = exp(9400)` down to `xₐ = exp(9392)`, where
   `f_{6.315}(9392) = 3134.0286… < 3134.1`, yields `mₐ = −3014.55`, `Mₐ = 3254.65` for all
   `x > exp(9392)`. Fed into `DudekPlatt.v3.criterion`, this sharpens `DudekPlatt.v4` (`exp(9401)`)
   to `exp(9393)` — beating even Dudek–Platt Footnote 1's unrepaired `exp(9394)`.
-/

namespace DudekPlattNumerics.v5

open IEANTN

/-- The fifth partial sum of `li(x)`'s asymptotic expansion, `x Σ_{k=0}^{4} k!/(log x)^{k+1}`.

Spelled identically to `DudekPlattNumerics.v1`, `.v4`, and `DudekPlatt.v3`. -/
noncomputable def mainTerm (x : ℝ) : ℝ :=
  x * ∑ k ∈ Finset.range 5, (Nat.factorial k : ℝ) / Real.log x ^ (k + 1)

/-- **Route A two-sided `π(x)` estimate** at Dudek–Platt's own `xₐ = exp(9656.8)` and
`R = 6.455` (`Trudgian2016.v1.theorem_1_theta`): for every `x > exp(9656.8)`,

`mainTerm x − 3101 · x/(log x)⁶ < π(x) < mainTerm x + 3341 · x/(log x)⁶`.

Strictly stronger than `DudekPlattNumerics.v1.pi_two_sided_paper` (`−3103.33` / `3343.48`), and
proves that Issue #63 Route A succeeds with wide margin under the repaired criterion. -/
noncomputable def pi_two_sided_route_a : Prop :=
  ∀ x : ℝ, Real.exp 9656.8 < x →
    mainTerm x - margin 0 * (3101 * (x / Real.log x ^ (6 : ℕ))) < primeCounting x ∧
      primeCounting x < mainTerm x + margin 0 * (3341 * (x / Real.log x ^ (6 : ℕ)))

/-- **Tightened Route B two-sided `π(x)` estimate** at `xₐ = exp(9392)` and `R = 6.315`
(`MT.v2.corollary_1`): for every `x > exp(9392)`,

`mainTerm x − 3014.55 · x/(log x)⁶ < π(x) < mainTerm x + 3254.65 · x/(log x)⁶`.

Lowers `DudekPlattNumerics.v4`'s threshold `exp(9400)` by `8` log-units so that
`DudekPlatt.v3.criterion` clears at `exp(9393)` (beating both `DudekPlatt.v4`'s `exp(9401)` and
Footnote 1's unrepaired `exp(9394)`). -/
noncomputable def pi_two_sided_footnote_9392 : Prop :=
  ∀ x : ℝ, Real.exp 9392 < x →
    mainTerm x - margin 0 * (3014.55 * (x / Real.log x ^ (6 : ℕ))) < primeCounting x ∧
      primeCounting x < mainTerm x + margin 0 * (3254.65 * (x / Real.log x ^ (6 : ℕ)))

end DudekPlattNumerics.v5
