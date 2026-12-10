/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rahim Iqbal (AI-assisted)
-/
import IEANTN.Vocabulary.PrimeCounting

/-!
# Node `DudekPlatt.v5`

**Ramanujan's inequality above `exp(3159)`**, obtained by combining the **repaired**
`DudekPlatt.v3.criterion` directly with `FKS2.v1.corollary_22` (the Fiori–Kadiri–Swidinsky
explicit bound on `|π(x) − Li(x)|`).

A **variant** of `DudekPlatt.v1`, `.v2` and `.v4`, not a successor — all five coexist:

* `DudekPlatt.v1` is Dudek and Platt's own printed threshold, `exp(9658)`, on citation.
* `DudekPlatt.v2` is `PrimeNumberTheoremAnd`'s threshold, `exp(3915)`.
* `DudekPlatt.v3` is the repaired pipeline itself, parameter-free.
* `DudekPlatt.v4` is the paper's footnote-1 parameters run through `.v3`, giving `exp(9401)`.
* this node feeds `FKS2.v1.corollary_22` directly into `.v3` via six elementary integrations by
  parts of `Li(x)`, giving `exp(3159)` — `756` log-units below `DudekPlatt.v2`'s `exp(3915)` —
  with **no** intermediate `DudekPlattNumerics` node and **no** unverified numerical inputs beyond
  the existing transitive dependencies of `FKS2.v1.corollary_22`.

## Why this beats `exp(3915)` directly

`FKS2.v1.corollary_22` (`lean-comparator` verified) gives
`|π(x) − Li(x)| ≤ 9.2211 · x √(log x) · exp(−0.84768363 √(log x))` for all `x ≥ 2`.
Expanding `Li(x) = ∫₂ˣ dt / log t` by six integrations by parts expresses `π(x)` directly around
`DudekPlatt.v3.mainTerm x` without passing through Chebyshev's `θ(x)` or any split partial
summation. At `xₐ = exp(3158)`, the `Li` error coefficient is bounded by `1054`, yielding
`mₐ = −935` and `Mₐ = 1175` for all `x > exp(3158)`, which clears `DudekPlatt.v3.criterion`'s
repaired threshold condition at `log x = 3159` with more than `5.4` log-units of slack.
-/

namespace DudekPlatt.v5

open IEANTN

/-- **Ramanujan's inequality above `exp(3159)`.**

`π(x)² < (e x / log x) · π(x/e)` for every `x > exp(3159)`.

The same statement as `DudekPlatt.v2.ramanujan_inequality_3915` at a threshold `756` log-units
lower, so this conclusion is **strictly stronger** and implies both `.v2` (`exp(3915)`) and `.v1`
(`exp(9658)`). Uses strict `<`, matching `.v2`, `.v4`, and `DudekPlatt.v3.criterion`. -/
noncomputable def ramanujan_inequality_3159 : Prop :=
  ∀ x : ℝ, Real.exp 3159 < x →
    primeCounting x ^ (2 : ℕ) < Real.exp 1 * x / Real.log x * primeCounting (x / Real.exp 1)

end DudekPlatt.v5
