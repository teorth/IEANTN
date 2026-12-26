/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.Schoenfeld1976.v2.Conclusions

/-!
# Examples: `Schoenfeld1976.v2`

Consequences of Theorem 7*, taken as a hypothesis together with the
Riemann-hypothesis verification the statements already assume.
-/

namespace Schoenfeld1976.v2.Examples

/-- `(5.6a*)` at `x = 2`: `θ(2) - 2 < 0.0201384 * 2 / log 2`. -/
example (hRH : IEANTN.RiemannHypothesisUpTo 1894438.5122)
    (h : Schoenfeld1976.v2.theta_log_upper_5_6a) :
    Chebyshev.theta 2 - 2 < 0.0201384 * 2 / Real.log 2 :=
  h hRH 2 (by norm_num)

/-- `(5.6a*)` is a strict upper bound for every `x > 1`. -/
example (hRH : IEANTN.RiemannHypothesisUpTo 1894438.5122)
    (h : Schoenfeld1976.v2.theta_log_upper_5_6a) (x : ℝ) (hx : 1 < x) :
    Chebyshev.theta x < x + 0.0201384 * x / Real.log x := by
  have := h hRH x hx
  linarith

/-- `(5.6b*)` at the threshold `e²²`, both Chebyshev functions. -/
example (hRH : IEANTN.RiemannHypothesisUpTo 1894438.5122)
    (h : Schoenfeld1976.v2.psi_theta_log_5_6b) :
    |Chebyshev.psi (Real.exp 22) - Real.exp 22| <
        0.0077629 * Real.exp 22 / Real.log (Real.exp 22) ∧
      |Chebyshev.theta (Real.exp 22) - Real.exp 22| <
        0.0077629 * Real.exp 22 / Real.log (Real.exp 22) :=
  h hRH (Real.exp 22) le_rfl

end Schoenfeld1976.v2.Examples
