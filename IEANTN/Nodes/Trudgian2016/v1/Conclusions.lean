/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rahim Iqbal (AI-assisted)
-/
import IEANTN.Vocabulary.ErrorTerms

/-!
# Node `Trudgian2016.v1`

Timothy S. Trudgian, *Updating the error term in the prime number theorem*,
Ramanujan J. **39** (2016), no. 2, 225–234 (`arXiv:1401.2689`) — **Theorem 1** (the `θ(x)`
bound), which is cited verbatim as **Lemma 2.2** in Dudek and Platt (2015).

## Why this node exists

`DudekPlattNumerics.v1` traces its main-text `R = 6.455` to this theorem, and `MT.v2` cites this
paper's conversion recipe verbatim (substituting Mossinghoff–Trudgian's `R₀ = 5.573412` for
Kadiri's `5.69693` to lower `R` from `6.455` to `6.315`). Stating Theorem 1 here makes `R = 6.455`
an importable graph edge so that Route A of Issue #63 (`DudekPlattNumerics.v5` and `DudekPlatt.v6`)
can derive Dudek–Platt's main-text `π` estimate and `exp(9657.8)` / `exp(9658)` threshold in Lean
from the paper's own `R = 6.455`.

**Not proved here.** Like `MT.v2.corollary_1`, this conclusion is `literature`-justified on the
paper's authority: the underlying contour-integration conversion from a classical zero-free region
to an explicit `θ(x)` bound is not formalized here.
-/

namespace Trudgian2016.v1

open IEANTN Real

/-- **Theorem 1 (`θ` bound).** For every `x ≥ 149`,

`|θ(x) − x| ≤ x · √(8/(17π)) · (log x / R)^{1/4} · exp(−√(log x / R))`, `R = 6.455`.

Spelled in the network's `HasClassicalBound Eθ` vocabulary with `A = √(8/(17π))`, `B = 1/4`,
`C = 1`, `R = 6.455 = 1291/200`, and threshold `x₀ = 149` — the exact counterpart of
`MT.v2.corollary_1` (`R = 6.315 = 1263/200`). -/
def theorem_1_theta : Prop :=
  HasClassicalBound Eθ (Real.sqrt (8 / (17 * Real.pi))) (1 / 4 : ℝ) 1 (1291 / 200 : ℝ) 149

end Trudgian2016.v1
