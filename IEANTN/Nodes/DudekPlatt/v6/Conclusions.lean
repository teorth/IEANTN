/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rahim Iqbal (AI-assisted)
-/
import IEANTN.Vocabulary.PrimeCounting

/-!
# Node `DudekPlatt.v6`

Completing both routes of **Issue #63** under the repaired `DudekPlatt.v3.criterion`:

1. **`ramanujan_inequality_9657_8` (Route A, `R = 6.455`)**:
   recovers Dudek and Platt's own working threshold `e · xₐ = exp(9657.8)` — and hence their
   published Theorem 1.2 threshold `exp(9658)` (`DudekPlatt.v1.ramanujan_inequality`) — directly
   at the paper's **own** `R = 6.455` (`Trudgian2016.v1.theorem_1_theta`) and **own**
   `xₐ = exp(9656.8)`. PR #109 / #117 had left Route A unresolved; tightening `a` from the paper's
   `3223` to `3220` (`mₐ = −3101`, `Mₐ = 3341`, proved in `DudekPlattNumerics.v5`) recovers `9`
   log-units against the `1.93` repair cost and clears `log x = 9657.8` with more than `6.16`
   log-units of slack.

2. **`ramanujan_inequality_9393` (Route B1, `R = 6.315`)**:
   sharpens `DudekPlatt.v4` (`exp(9401)`) by `8` log-units to `exp(9393)` using the same
   `MT.v2.corollary_1` (`R = 6.315`) via `DudekPlattNumerics.v5.pi_two_sided_footnote_9392`
   (`xₐ = exp(9392)`, `mₐ = −3014.55`, `Mₐ = 3254.65`) — beating even Dudek–Platt Footnote 1's
   own unrepaired `exp(9394)` under the **repaired** criterion.

Versioned as `.v6` so that this node composes cleanly alongside the sibling `DudekPlatt.v5`
(`exp(3159)` from `FKS2.v1.corollary_22`).
-/

namespace DudekPlatt.v6

open IEANTN

/-- **Route A (`R = 6.455`): Ramanujan's inequality above `exp(9657.8)`.**

`π(x)² < (e x / log x) · π(x/e)` for every `x > exp(9657.8)`.

Recovers Dudek and Platt's own working threshold `e · exp(9656.8) = exp(9657.8)` — and implies
their published Theorem 1.2 threshold `x ≥ exp(9658)` (`DudekPlatt.v1.ramanujan_inequality`, via
`IEANTN/Bridges/DudekPlatt/V6RouteAToV1.lean`) — at the paper's own `R = 6.455`, settling Issue #63
Route A affirmatively. -/
noncomputable def ramanujan_inequality_9657_8 : Prop :=
  ∀ x : ℝ, Real.exp 9657.8 < x →
    primeCounting x ^ (2 : ℕ) < Real.exp 1 * x / Real.log x * primeCounting (x / Real.exp 1)

/-- **Tightened Route B (`R = 6.315`): Ramanujan's inequality above `exp(9393)`.**

`π(x)² < (e x / log x) · π(x/e)` for every `x > exp(9393)`.

Tightens `DudekPlatt.v4.ramanujan_inequality_9401` (`exp(9401)`) by `8` log-units (bridged via
`IEANTN/Bridges/DudekPlatt/V6RouteBToV4.lean`) and beats even Dudek–Platt Footnote 1's unrepaired
`exp(9394)` under the repaired `DudekPlatt.v3.criterion`. -/
noncomputable def ramanujan_inequality_9393 : Prop :=
  ∀ x : ℝ, Real.exp 9393 < x →
    primeCounting x ^ (2 : ℕ) < Real.exp 1 * x / Real.log x * primeCounting (x / Real.exp 1)

end DudekPlatt.v6
