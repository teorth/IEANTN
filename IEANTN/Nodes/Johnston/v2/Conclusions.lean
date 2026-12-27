/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Johnston.v1.Conclusions

/-!
# Node `Johnston.v2`: the `π*` lines of Theorem 3.2 and Corollary 3.3 from `97`

Johnston, *Improving bounds on prime counting functions by partial verification of the Riemann
hypothesis*, Ramanujan J. **59** (2022); [arXiv:2109.02249](https://arxiv.org/abs/2109.02249).
Theorem 3.2 and Corollary 3.3 state `|π*(x) − li(x)| < √x log x / (8π)` from `x = 59`. Both are
false on `(96.2870, 97)`: `Johnston.v1.theorem_3_2_li_minus_riemann_pi` and
`corollary_3_3_li_minus_riemann_pi` are refuted, see issue #284.

The constant, the shape and the range condition are the paper's; only the threshold changes, to
`97`, the right end of the failure interval. The paper does not print `97`, so both conclusions are
`asserted`. `97` is the threshold `Buthe2016.v2.theorem_2_li_minus_riemann_pi` already uses for
Büthe's (7.1), which is what Johnston's proof cites below `2.169·10²⁵`.

Both ranges are closed: `97` is prime, so `π*` has already jumped there and the bound holds at `97`.
The inequality stays strict, as Johnston prints it.

`Johnston.v1` stays. Its other conclusions are not refuted, and its two refuted ones record what the
paper prints.
-/

namespace Johnston.v2

open IEANTN

/-- **Theorem 3.2, the `π*` line, from `97`.** If the Riemann hypothesis holds up to height `T`,
then `|π*(x) − li(x)| < √x log x / (8π)` for every `x ≥ 97` with
`(9.06 / log log x) √(x / log x) ≤ T`.

The paper prints `x ≥ 59`. The failure interval is `(96.2870, 97)`; at `x = 97` itself the left side
is `0.939` and the right side `1.793`. -/
def theorem_3_2_li_minus_riemann_pi : Prop :=
  ∀ T : ℝ, RiemannHypothesisUpTo T → ∀ x : ℝ, 97 ≤ x → Johnston.v1.withinRange T x →
    |riemannPrimeCounting x - li x| < Real.sqrt x * Real.log x / (8 * Real.pi)

/-- **Corollary 3.3, the `π*` line, from `97`.** `|π*(x) − li(x)| < √x log x / (8π)` for
`97 ≤ x ≤ 1.101·10²⁶`.

The paper prints `59 ≤ x`. -/
def corollary_3_3_li_minus_riemann_pi : Prop :=
  ∀ x : ℝ, 97 ≤ x → x ≤ 1.101e26 →
    |riemannPrimeCounting x - li x| < Real.sqrt x * Real.log x / (8 * Real.pi)

end Johnston.v2
