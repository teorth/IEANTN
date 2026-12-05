/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
-/
import IEANTN.Nodes.Buthe2016.v1.Conclusions

/-!
# Node `Buthe2016.v2` — (7.1) with a threshold that works

**The corrected form of `Buthe2016.v1.theorem_2_li_minus_riemann_pi`, which is refuted.** See issue
#284. That conclusion is `|π*(x) − li(x)| ≤ √x log x / (8π)` for `x > 59`, which is (7.1) exactly
as the paper prints it, and it is false: on all of `(96.2870, 97)` the left side reaches `1.9174`
against a bound of `1.7914`. The mechanism is the same one that breaks `Buthe.v1.theorem_2_theta`
— `π*` is a step function and `li` is not, so the gap peaks just below a prime, here `97`.

**The repair is not published, and this node is `asserted` rather than `literature` for that
reason.** Johnston (`arXiv:2109.02249`, Theorem 3.2) restates the same bound for `x ≥ 59` and so
inherits the defect. What is offered here is the smallest change that steps over the last failure
window: the threshold moves from `59` to `97`. Everything else — the `T`-conditional shape, the
range condition, the constant — is the paper's.

`Buthe2016.v1` stays, as refuted statements always do. The other five conclusions there are
unaffected, including the `ψ` and `θ` estimates and the `π` estimate (7.2); only (7.1) is refuted.

## What the threshold rests on

A direct check at every cell between consecutive primes. On `[97, 10⁵]` the bound holds with the
tightest margin at `x → 101⁻`, where the slack is `0.0357`; the issue reports no failure up to
`2 · 10⁷`. The margin grows with `x`, because the bound grows like `√x log x` while the jumps of
`π*` do not, so the failures are a small-`x` phenomenon and `97` is where they stop.

That is evidence and not a proof, and `97` is not claimed to be optimal — only that it is a
threshold the inequality survives. Three things would retire this node, in increasing order of
value: a published restatement with a threshold that works; a derivation of the threshold from the
paper's own argument, which is about a smoothed `π*` and so says nothing directly about the step
discontinuities; or a Lean proof, which needs a lower bound on `li` at the awkward points and is
the reason the refutation of (7.1) has no Lean proof either.

## Conventions

As `Buthe2016.v1`, from which `withinRange` is imported rather than restated: `li` is the
**un-offset** logarithmic integral and `π*` the Riemann prime-counting function
`∑_{k ≥ 1} π(x^{1/k}) / k`, not `π`. The two prime-counting functions differ by about
`√x / log x`, which is the size of this bound, so reading this as a statement about `π` would be
vacuous rather than merely imprecise — (7.2) is the statement about `π`, and it is not refuted.
-/

namespace Buthe2016.v2

open IEANTN

/-- **Equation (7.1), with the threshold raised from `59` to `97`.**
`|π*(x) − li(x)| ≤ √x log x / (8π)` for every `x ≥ 97` within range, under a verification to
height `T`.

The only difference from the refuted `Buthe2016.v1.theorem_2_li_minus_riemann_pi` is the
threshold, and `97` is chosen because the last failure window is `(96.2870, 97)` — the bound fails
just below the prime `97` and holds from it on. The inequality is checked at every cell up to
`2 · 10⁷`; the tightest margin above the threshold is `0.0357`, at `x → 101⁻`.

Non-strict `97 ≤ x` rather than strict, because `97` itself is fine: `π*` has already jumped
there. Compare `Buthe.v4.theorem_2_theta`, where the preprint's own threshold is strict for the
same reason in reverse. -/
def theorem_2_li_minus_riemann_pi : Prop :=
  ∀ T : ℝ, RiemannHypothesisUpTo T → ∀ x : ℝ, 97 ≤ x → Buthe2016.v1.withinRange T x →
    |riemannPrimeCounting x - li x| ≤ Real.sqrt x * Real.log x / (8 * Real.pi)

end Buthe2016.v2
