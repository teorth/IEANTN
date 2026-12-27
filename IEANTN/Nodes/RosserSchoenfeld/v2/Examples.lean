/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.RosserSchoenfeld.v2.Conclusions
import IEANTN.Nodes.Platt2017.v1.Conclusions

/-!
# Examples: `RosserSchoenfeld.v2`

Consequences of `psi_error_b23`, taken as a hypothesis together with `Platt2017.v1.rh_up_to`.
Platt's height `3.0610046 · 10¹⁰` is far above Rosser and Schoenfeld's `1894438.5122`, so the
finite-RH premise is discharged and the bound holds unconditionally; it then forces a prime power
into every interval `(x, 1.001 x]` above `exp 23`.
-/

namespace RosserSchoenfeld.v2.Examples

open IEANTN

/-- Platt's verification discharges the premise: `|ψ(x) - x| < 0.00020211 x` for every
`x ≥ exp 23`, with no hypothesis left. -/
example (h : RosserSchoenfeld.v2.psi_error_b23) (hP : Platt2017.v1.rh_up_to) (x : ℝ)
    (hx : Real.exp 23 ≤ x) : |Chebyshev.psi x - x| < 0.00020211 * x := by
  refine h ⟨fun ⟨s, hre, him, hz⟩ ↦ hP.false ⟨s, hre, ⟨him.1, ?_⟩, hz⟩⟩ x hx
  linarith [him.2]

/-- With Platt's verification, `ψ(1.001 x) - ψ(x) > 0.0005 x` above `exp 23`, so every interval
`(x, 1.001 x]` there contains a prime power. -/
example (h : RosserSchoenfeld.v2.psi_error_b23) (hP : Platt2017.v1.rh_up_to) (x : ℝ)
    (hx : Real.exp 23 ≤ x) : 0.0005 * x < Chebyshev.psi (1.001 * x) - Chebyshev.psi x := by
  have hrh : RiemannHypothesisUpTo 1894438.5122 :=
    ⟨fun ⟨s, hre, him, hz⟩ ↦ hP.false ⟨s, hre, ⟨him.1, by linarith [him.2]⟩, hz⟩⟩
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have h1 := abs_lt.mp (h hrh x hx)
  have h2 := abs_lt.mp (h hrh (1.001 * x) (by nlinarith))
  linarith [h1.2, h2.1]

end RosserSchoenfeld.v2.Examples
