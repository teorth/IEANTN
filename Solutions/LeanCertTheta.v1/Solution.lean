/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
-/
import Theta

/-!
# Solution: `LeanCertTheta.v1`

Both conclusions, with the challenge's exact types. The work is in `Checks.lean` (the two
evaluations, by the kernel rather than by `native_decide`) and `Theta.lean` (the integer-to-real
step). This file is the two-line bridge out of the development's own namespace, which Comparator
requires: the compared names are `LeanCertTheta.v1.*` and may not be the ones the proofs live
under.

Nothing here is weaker or stronger than what the node states. Both tolerances are PNT+'s, and the
`[3, 599)` range and the isolated point `599` are PNT+'s split as well.
-/

theorem LeanCertTheta.v1.challenge_theta_rel_error_below_599 :
    LeanCertTheta.v1.theta_rel_error_below_599 :=
  LeanCertTheta.theta_rel_error_below_599

theorem LeanCertTheta.v1.challenge_theta_rel_error_at_599 :
    LeanCertTheta.v1.theta_rel_error_at_599 :=
  LeanCertTheta.theta_rel_error_at_599
