/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Shultsev
-/
import IEANTN.Nodes.Schoenfeld1976.v1.Conclusions

/-!
# Examples: `Schoenfeld1976.v1`

Consequences of Schoenfeld's Theorem 11 (`(7.2)`, `(7.3)`, `(7.4)`) and Theorem 7*
(`(5.5a*)`–`(5.6b*)`), taken as hypotheses together with the shared finite-height premise
`RiemannHypothesisUpTo 1894438.5122`.
-/

namespace Schoenfeld1976.v1.Examples

open IEANTN

/-- Combining both conjuncts of the corrigendum-corrected `(7.4)` gives the upper bound
`θ(x) < x + x * ε₀(x)` across `x ≥ 1` (below the `x = 101` threshold of `(7.3)`). -/
example (h : Schoenfeld1976.v1.psi_upper_theorem_11)
    (hrh : RiemannHypothesisUpTo 1894438.5122) {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.theta x < x + x * Schoenfeld1976.v1.epsilon0 x := by
  obtain ⟨hθψ, hψ⟩ := h hrh x hx
  linarith

/-- Display `(7.2)` at its threshold `x = 17` and display `(7.3)` at its threshold `x = 101`. -/
example (hψ : Schoenfeld1976.v1.psi_theorem_11) (hθ : Schoenfeld1976.v1.theta_theorem_11)
    (hrh : RiemannHypothesisUpTo 1894438.5122) :
    |Chebyshev.psi 17 - 17| < 17 * Schoenfeld1976.v1.epsilon0 17 ∧
      |Chebyshev.theta 101 - 101| < 101 * Schoenfeld1976.v1.epsilon0 101 :=
  ⟨hψ hrh 17 le_rfl, hθ hrh 101 le_rfl⟩

/-- Between `89909` and `161971`, `(5.5b*)` supplies the one-sided lower bound on `ψ(x) - x`
before `(5.5a*)` activates at `161971`. -/
example (ha : Schoenfeld1976.v1.psi_log_5_5a) (hb : Schoenfeld1976.v1.psi_log_lower_5_5b)
    (hrh : RiemannHypothesisUpTo 1894438.5122) :
    -(0.0220646 * 89909 / Real.log 89909) < Chebyshev.psi 89909 - 89909 ∧
      |Chebyshev.psi 161971 - 161971| < 0.0220646 * 161971 / Real.log 161971 :=
  ⟨hb hrh 89909 le_rfl, ha hrh 161971 le_rfl⟩

/-- Displays `(5.6*)`, `(5.6a*)` and `(5.6b*)` at `758711`, `2`, and `exp 22`. -/
example (h56 : Schoenfeld1976.v1.theta_log_5_6)
    (h56a : Schoenfeld1976.v1.theta_log_upper_5_6a)
    (h56b : Schoenfeld1976.v1.psi_theta_log_5_6b)
    (hrh : RiemannHypothesisUpTo 1894438.5122) :
    |Chebyshev.theta 758711 - 758711| < 0.0239922 * 758711 / Real.log 758711 ∧
      Chebyshev.theta 2 - 2 < 0.0201384 * 2 / Real.log 2 ∧
      |Chebyshev.psi (Real.exp 22) - Real.exp 22| <
        0.0077629 * Real.exp 22 / 22 := by
  refine ⟨h56 hrh 758711 le_rfl, h56a hrh 2 (by norm_num), ?_⟩
  simpa [Real.log_exp] using (h56b hrh (Real.exp 22) le_rfl).1

end Schoenfeld1976.v1.Examples
