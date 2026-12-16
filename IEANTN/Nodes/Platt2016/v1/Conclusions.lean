/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.DirichletCharacter.Basic

/-!
# Node `Platt2016.v1`: the generalized Riemann hypothesis for conductors up to `400 000`

D. J. Platt, *Numerical computations concerning the GRH*, Math. Comp. **85** (2016), 3009–3027.

A finite verification of the generalized Riemann hypothesis: for every primitive Dirichlet character
of modulus `q ≤ 400 000`, the zeros of `L(s, χ)` in the critical strip lie on the critical line up
to a height that decreases with `q`. The height differs between even and odd moduli.
-/

namespace Platt2016.v1

/-- **Theorem 10.1**, page 3026. Let `χ` be a primitive Dirichlet character of modulus
`q ≤ 400 000`. Every zero of `L(s, χ)` with `0 < Re s < 1` and `|Im s| ≤ T` has `Re s = 1/2`, where
`T = max(10⁸/q, 7.5·10⁷/q + 200)` for even `q` and `T = max(10⁸/q, 3.75·10⁷/q + 200)` for odd `q`.

"Even" and "odd" refer to the modulus `q`, not to the parity of `χ`. The case `q = 1` is the Riemann
zeta function. The open strip excludes the trivial zeros, among them the zero at `s = 0` that
`L(s, χ)` has when `χ` is even and `q > 1`, and the point `s = 1`, where Mathlib's `LFunction` takes
a junk value for `q = 1`. -/
def theorem_10_1 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → q ≤ 400000 →
    ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ max (10 ^ 8 / (q : ℝ)) ((if Even q then 7.5e7 else 3.75e7) / (q : ℝ) + 200) →
      s.re = 1 / 2

end Platt2016.v1
