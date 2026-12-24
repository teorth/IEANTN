/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Primes
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import IEANTN.Nodes.Buthe.v1.Conclusions

/-!
# `Buthe.v1.theorem_2_theta` is false

Büthe, *An analytic method for bounding `ψ(x)`*, Math. Comp. 87 (2018), Theorem 2, (1.6):
`x − ϑ(x) ≤ 1.95 √x` for `1423 ≤ x ≤ 10¹⁹`.

At `x = 1426.9` the primes up to `x` are the primes up to `1423`, whose product is below `2 ^ 1952`,
so `ϑ(x) < 1952 log 2 < 1353.03`, and `x − ϑ(x) > 73.87`, while `1.95 √x < 73.67`.
The bound fails on all of `(1426.47, 1427)`; it holds at every integer.
-/

namespace ButheCounterexamples.v1.ButheTheta

open ButheNumerics.v2.Dev

/-- The product of the primes up to `1426` is below `2 ^ 1952`. -/
theorem primorial_1426 : primorial 1426 ≤ 2 ^ 1952 := by
  rw [primorial, filter_prime]
  decide +kernel

open Real

/-- **Büthe's (1.6) fails at `x = 1426.9`.** -/
theorem theta_counterexample :
    (1.95 : ℝ) * Real.sqrt 1426.9 < 1426.9 - Chebyshev.theta 1426.9 := by
  have hfloor : ⌊(1426.9 : ℝ)⌋₊ = 1426 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  have htheta : Chebyshev.theta 1426.9 ≤ 1952 * log 2 := by
    rw [Chebyshev.theta_eq_log_primorial, hfloor]
    calc log (primorial 1426) ≤ log ((2 : ℝ) ^ 1952) :=
          log_le_log (by exact_mod_cast primorial_pos 1426) (by exact_mod_cast primorial_1426)
      _ = 1952 * log 2 := by rw [log_pow]; norm_num
  have hsqrt : Real.sqrt 1426.9 ≤ 37.775 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  linarith [log_two_lt_d9]

/-- The node's statement of Büthe's Theorem 2, (1.6), is false. -/
theorem not_theorem_2_theta : ¬ Buthe.v1.theorem_2_theta := by
  intro h
  have := h 1426.9 (by norm_num) (by norm_num)
  linarith [theta_counterexample]

end ButheCounterexamples.v1.ButheTheta
