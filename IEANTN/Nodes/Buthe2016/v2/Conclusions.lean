/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
-/
import IEANTN.Nodes.Buthe2016.v1.Conclusions

/-!
# Node `Buthe2016.v2` — (7.1) with a threshold that works

**The corrected form of `Buthe2016.v1.theorem_2_li_minus_riemann_pi`, which is refuted.** See issue
#284. That conclusion is `|π*(x) − li(x)| ≤ √x log x / (8π)` for `x > 59`, the shape of (7.1)
with this repository's endpoint convention. Just before 97, the left side exceeds the
bound. The mechanism is the same one that breaks
`Buthe.v1.theorem_2_theta`: `π*` is a step function and `li` is not.

**The repair is not published, and this node is `asserted` rather than `literature` for that
reason.** Johnston (`arXiv:2109.02249`, Theorem 3.2) restates the same bound for `x ≥ 59` and so
inherits the defect. What is offered here is the smallest change that steps over the last failure
window: the threshold moves from `59` to `97`. Everything else — the `T`-conditional shape, the
range condition, the constant — is the paper's.

`Buthe2016.v1` stays, as refuted statements always do. The other five conclusions there are
unaffected, including the `ψ` and `θ` estimates and the `π` estimate (7.2); only (7.1) is refuted.

## What the threshold rests on

The original check on `[97, 10⁵]` found a slack of `0.0357` as `x → 101⁻`. The issue
reports no failure above `97` up to `2 · 10⁷`.

`Buthe2016Repair.v1` now gives a second route. Its solution proves the exact shape of
the failure set on `[59, 5000]`, including failure arbitrarily close to `97` from below.
For the full ray it needs the stronger intermediate `ψ` estimate in the proof of Theorem 2,
not the `ψ` conclusion of Theorem 2 itself. The bridge is not yet designated.

## Conventions

As `Buthe2016.v1`, from which `withinRange` is imported rather than restated: `li` is the
**un-offset** logarithmic integral and `π*` the Riemann prime-counting function
`∑_{k ≥ 1} π(x^{1/k}) / k`, not `π`. The two prime-counting functions differ by about
`√x / log x`, which is the size of this bound, so reading this as a statement about `π` would be
vacuous rather than merely imprecise — (7.2) is the statement about `π`, and it is not refuted.

In arXiv:1410.7015v4, §2 assigns half weight at the boundary and §7 uses this
normalised indicator in `π*`. In the repository a prime power `p^m = x` contributes
`1/m`, not `1/(2m)`. This matters at 97, but not on the open interval just below it.
-/

namespace Buthe2016.v2

open IEANTN

/-- **Equation (7.1), with the threshold raised from `59` to `97`.**
`|π*(x) − li(x)| ≤ √x log x / (8π)` for every `x ≥ 97` within range, under a verification to
height `T`.

The only difference from the refuted `Buthe2016.v1.theorem_2_li_minus_riemann_pi` is the
threshold. `Buthe2016Repair.v1.exception` describes the entire failure window on
`[59, 5000]`, with a left endpoint strictly between `96` and `96.9`.

Non-strict `97 ≤ x` rather than strict, because `97` itself is fine: `π*` has already jumped
there. Compare `Buthe.v4.theorem_2_theta`, where the preprint's own threshold is strict for the
same reason in reverse. -/
def theorem_2_li_minus_riemann_pi : Prop :=
  ∀ T : ℝ, RiemannHypothesisUpTo T → ∀ x : ℝ, 97 ≤ x → Buthe2016.v1.withinRange T x →
    |riemannPrimeCounting x - li x| ≤ Real.sqrt x * Real.log x / (8 * Real.pi)

end Buthe2016.v2
