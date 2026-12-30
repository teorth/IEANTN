/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Node `Alpoge2026RH.v1`

The RH conclusion of the compact Alpöge/Claude formalization,
`lsernau/grh-lean`, revision `72fead102f663d5c7a407964a13dc0cf9d977207`,
`grh-compact/src/Main.lean`, theorem `riemannHypothesis`.

The cited research artifact has machine checks but no completed line-by-line
human mathematical review. Source eligibility for IEANTN is pending maintainer
review. The proof is confined to the separate solution's external dependency.
-/

namespace Alpoge2026RH.v1

/-- The cited root theorem's full Riemann Hypothesis, using Mathlib's existing
predicate: every nontrivial zero of `riemannZeta`, other than its pole at `1`,
has real part `1 / 2`. There is no finite-height restriction or simplicity claim. -/
def riemann_hypothesis : Prop := RiemannHypothesis

end Alpoge2026RH.v1
