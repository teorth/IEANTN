/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
-/
import IEANTN.Vocabulary.ErrorTerms

/-!
# Node `LeanCertTheta.v1` — the certified `θ` checks below 599

Two conclusions, and both are computations: the relative error in `θ` is at most `0.768` on
`[3, 599)`, and at most `0.065` at the single point `599`.

## Why these two, and why here

`PrimeNumberTheoremAnd`'s route to Ramanujan's inequality bounds `Eθ(x) · (log x)⁵` by a
six-piece function `a(x)` on `[2, ∞)`, and the step from `θ` to `π` is a partial summation that
integrates `a(t)/(log t)⁷` over `[2, x]`. So the whole of `a` is load-bearing, including the two
pieces nearest `2`, and those two are the only places in the chain where a kernel checks nothing:
they are `allThetaChecks_3_599` and `thetaCheck599`, both LeanCert's certified ChebyshevTheta
engine evaluated by `native_decide`. `native_decide` introduces `Lean.ofReduceBool`, which
Comparator does not admit.

Splitting them off here is the same move `ChebyshevNumerics.v1`, `BKLNWNumerics.v1` and
`FKS2Numerics.v1` make: the analytic half of the argument becomes a conditional theorem that can
carry a receipt, and the part no kernel checks is named in the graph instead of buried in a
solution.

## Why the range starts at 3

PNT+ states the first piece as `Eθ(x) ≤ 1 − log 2 / 3` on `[2, 599)`, and that constant is the
*exact* supremum of `Eθ` there: on `[2, 3)` the only prime below `x` is `2`, so `θ(x) = log 2` and
`Eθ(x) = 1 − log 2 / x`, which rises to `1 − log 2 / 3 = 0.76895…` as `x → 3⁻`. Nothing is
computed on `[2, 3)` — it is one line of Mathlib — and the constant that is forced there is what
the computation on `[3, 599)` then has to fit under. So this node claims only what was computed,
and a consumer assembles the two halves. The alternative, stating `[2, 599)` in one conclusion,
would dress an elementary fact as a numerical assertion.

## What the constants are, against what is true

On `[3, 599)` the true supremum of `Eθ` is `0.64165…`, approached as `x → 5⁻`, so the certified
`0.768` carries about `0.126` of slack. It is not slack that can be spent: `0.768` was chosen to
sit just under the `[2, 3)` value `0.76895…`, with `0.00095` to spare, because the assembled
statement takes the larger of the two.

At `599` there is no such room. The consumer is the `(599, e⁵⁸)` piece, which needs
`Eθ(599) ≤ (log 599)² / (8π√599) = 0.06649…`, and `0.065` clears it by `0.0015`.

## What retires this node

Unlike most `numerical` conclusions, both of these are within reach of the kernel, and
`Solutions/LeanCertTheta.v1` reaches it: the same LeanCert checker, at the same tolerances and the
same Taylor depth, evaluated by `decide +kernel` instead of `native_decide`. About `34 s` for the
range and `33 s` for the point, which answers the natural guess that the thinner margin at `599`
would be the harder of the two — the checker certifies whatever tolerance it is asked for, so the
margin costs nothing.

So the justification recorded here is not the best available; it is what holds until that solution
is verified. Until then the node is `awaiting-verification` and these two statements are
`numerical`: computed, not checked.
-/

namespace LeanCertTheta.v1

open IEANTN

/-- **`Eθ(x) ≤ 0.768` for `3 ≤ x < 599`.**

LeanCert's `checkAllThetaRelErrorReal 3 599 (768/1000) 20`, as invoked by
`PrimeNumberTheoremAnd`'s `allThetaChecks_3_599`. The engine certifies the bound at each integer
in range, and LeanCert's `abs_theta_sub_le_mul_of_checkThetaRelErrorReal` carries each one to the
reals of its cell `[⌊x⌋, ⌊x⌋+1)`; stated here for real `x` because that is the form the consumer
needs.

`0.768` is a certified tolerance, not the truth: the supremum here is `0.64165…`, at `x → 5⁻`. The
value matters because a consumer assembling PNT+'s `[2, 599)` bound needs `0.768` to stay under
`1 − log 2 / 3 = 0.76895…`, the exact supremum on the `[2, 3)` cell this conclusion excludes. -/
def theta_rel_error_below_599 : Prop :=
  ∀ x : ℝ, 3 ≤ x → x < 599 → Eθ x ≤ 0.768

/-- **`Eθ(599) ≤ 0.065`.**

LeanCert's `checkThetaRelErrorReal 599 (65/1000) 20`, as invoked by `PrimeNumberTheoremAnd`'s
`thetaCheck599`. One point, because `599` is the left endpoint of the next piece of PNT+'s `a` and
the bound that piece carries, `(log x)²/(8π√x)`, is proved from Büthe's Theorem 2(b), which is
stated for `x > 599` strictly.

The margin is thin by design: the required value is `(log 599)²/(8π√599) = 0.06648…`, so `0.065`
clears it by `0.0015`. A consumer must not round this constant up. -/
def theta_rel_error_at_599 : Prop :=
  Eθ 599 ≤ 0.065

end LeanCertTheta.v1
