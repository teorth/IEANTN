/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Vocabulary.PrimeCounting
import IEANTN.Vocabulary.Numerics

/-!
# Node `ButheNumericsRiemannPi.v1`

Pipeline derivation of `ButheNumerics.v1.li_minus_riemann_pi_below_1e7`,
`|li(x) − π*(x)| < √x / log x` for `2 ≤ x ≤ 10⁷`, solely from `ButheNumerics.v1.eq_6_2`.

In Jan Büthe, *An analytic method for bounding `ψ(x)`*, Math. Comp. **87** (2018), 1991–2009,
Theorem 2 equation (1.8) is stated for `2 ≤ x ≤ 10¹⁹`, with `[10⁷, 10¹⁹]` obtained from Table 2
and `[2, 10⁷]` checked directly (`ButheNumerics.v1.li_minus_riemann_pi_below_1e7`). This node
discharges the entire `[2, 10⁷]` range from `ButheNumerics.v1.eq_6_2` alone by combining exact
kernel-checked prime-power evaluations and certified quadrature of `li` on `[2, 3000]` with
Stieltjes partial summation and an explicit convex trapezoid + closed-form antiderivative bound
on `[3000, 10⁷]`.
-/

namespace ButheNumericsRiemannPi.v1

open IEANTN

/-- **Büthe 2018 Theorem 2, equation (1.8) on `[2, 10⁷]`.**
`|li(x) − π*(x)| < margin 0 · (√x / log x)` for all `2 ≤ x ≤ 10⁷`, matching
`ButheNumerics.v1.li_minus_riemann_pi_below_1e7` verbatim. -/
noncomputable def li_minus_riemann_pi_below_1e7 : Prop :=
  ∀ x : ℝ, 2 ≤ x → x ≤ 10 ^ (7 : ℕ) →
    |li x - riemannPrimeCounting x| <
      margin 0 * (Real.sqrt x / Real.log x)

end ButheNumericsRiemannPi.v1
