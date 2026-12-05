/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
-/
import LeanCert.Engine.Chebyshev.Theta

/-!
# The two Bool evaluations, done by the kernel

`PrimeNumberTheoremAnd` establishes exactly these two equations with `native_decide`
(`allThetaChecks_3_599` and `thetaCheck599`, `IEANTN/Ramanujan/Ramanujan.lean` lines 500 and 505),
which introduces `Lean.ofReduceBool` and so forbids a Comparator receipt. Nothing else about the
computation changes: the checker is LeanCert's, unmodified and pinned, invoked at the same
tolerances and the same Taylor depth. Only the evaluator is different — here it is the Lean kernel.

Isolated in its own module because these two declarations are the whole cost of the build: about
34 s and 33 s respectively on the reference machine, against a few seconds for everything else.
-/

namespace LeanCertTheta

open LeanCert.Engine.Chebyshev.Theta

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- The certified relative-error check at every integer in `[3, 599)`, tolerance `0.768`,
log reduction to Taylor depth `20`. PNT+'s `allThetaChecks_3_599`. -/
theorem allThetaChecks_3_599 :
    checkAllThetaRelErrorReal 3 599 (768 / 1000) 20 = true := by
  decide +kernel

/-- The certified relative-error check at the single integer `599`, tolerance `0.065`.
PNT+'s `thetaCheck599`. -/
theorem thetaCheck599 :
    checkThetaRelErrorReal 599 (65 / 1000) 20 = true := by
  decide +kernel

end LeanCertTheta
