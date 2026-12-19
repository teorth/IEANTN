/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Nodes.BKLNWNumerics.v1.Conclusions
import IEANTN.Nodes.Buthe.v1.Conclusions
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bridge: `BKLNWNumerics.v1.theta_error_le_one` from `Buthe.v1.theorem_2_theta_lower`

Büthe's equation (1.7) (`Buthe.v1.theorem_2_theta_lower`) states `0.05 * √x < x - θ(x)` for
every `1 ≤ x ≤ 10¹⁹`. Since `e³⁰ < 3³⁰ < 10¹⁹`, every `x ∈ [2, e³⁰]` satisfies `θ(x) < x`.
Combined with `0 ≤ θ(x)` (`Chebyshev.theta_nonneg`), we have `|θ(x) − x| = x − θ(x) ≤ x`,
so `Eθ(x) = |θ(x) − x| / x ≤ 1` throughout `[2, e³⁰]`, requiring no numerical tables.

## Why this is a spare rather than the designated ground

`BKLNWNumerics.v1.theta_error_le_one` currently records the historical `numerical` citation to
BKLNW Tables 13–14 as used in `FKS2` Corollary 14, while `Buthe.v1.theorem_2_theta_lower` is
still `literature`. Retaining this bridge in the core build records the verified logical
reduction onto `Buthe.v1.theorem_2_theta_lower` on every push so it can be designated once
`Buthe.v1.theorem_2_theta_lower` carries a verification receipt (and the identical statement
`BKLNW.v1.theta_error_le_one` follows immediately as well).
-/

namespace IEANTN.Bridges.BKLNWNumerics

open IEANTN

/-- Büthe's equation (1.7) (`0.05 √x < x − θ(x)` on `[1, 10¹⁹]`) implies `Eθ(x) ≤ 1` on
`[2, e³⁰]`. -/
theorem theta_error_le_one_of_buthe
    (hθ : Buthe.v1.theorem_2_theta_lower) :
    BKLNWNumerics.v1.theta_error_le_one := by
  intro x hx2 hxe30
  have hexp30 : Real.exp 30 ≤ (10 : ℝ) ^ (19 : ℕ) := by
    have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc
      Real.exp 30 = Real.exp ((30 : ℕ) * (1 : ℝ)) := by norm_num
      _ = Real.exp 1 ^ (30 : ℕ) := Real.exp_nat_mul 1 30
      _ ≤ (3 : ℝ) ^ (30 : ℕ) := pow_le_pow_left₀ (Real.exp_pos 1).le he1 30
      _ ≤ (10 : ℝ) ^ (19 : ℕ) := by norm_num
  have hlt : 0.05 * Real.sqrt x < x - Chebyshev.theta x :=
    hθ x (by linarith) (hxe30.trans hexp30)
  have hpos : 0 < 0.05 * Real.sqrt x :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))
  have htheta_lt : Chebyshev.theta x < x := by linarith
  have htheta_nonneg : 0 ≤ Chebyshev.theta x := Chebyshev.theta_nonneg x
  have hx_pos : 0 < x := by linarith
  rw [IEANTN.Eθ, abs_of_neg (by linarith), neg_sub]
  exact (div_le_one hx_pos).mpr (by linarith)

end IEANTN.Bridges.BKLNWNumerics
