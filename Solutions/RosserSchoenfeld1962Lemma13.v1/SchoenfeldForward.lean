/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import SchoenfeldRH.Defs
import SchoenfeldRH.LargeRH
import SchoenfeldRH.Small

/-! A source-level port of the forward implication. RH is an explicit hypothesis;
this module does not assert that RH has been proved in the local environment. -/
namespace RS1962SchoenfeldPort

/-- The exact strict Schoenfeld bound, conditional on Mathlib's RH. -/
theorem strictBound_of_RH (hRH : RiemannHypothesis) :
    ∀ x : ℝ, 73.2 ≤ x →
      |Chebyshev.psi x - x| < Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi) := by
  intro x hx
  by_cases hlarge : 30000 ≤ x
  · exact SchoenfeldRH.schoenfeld_large_of_RH hRH x hlarge
  · exact SchoenfeldRH.schoenfeld_small x hx (le_of_not_ge hlarge)

-- The external decimal threshold is exactly the rational 366/5.
example (hRH : RiemannHypothesis) :
    ∀ x : ℝ, (366 / 5 : ℝ) ≤ x →
      |Chebyshev.psi x - x| < Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi) := by
  convert strictBound_of_RH hRH using 1 <;> norm_num

example (hRH : RiemannHypothesis) : SchoenfeldRH.SchoenfeldBoundStrict :=
  strictBound_of_RH hRH

end RS1962SchoenfeldPort
#print axioms RS1962SchoenfeldPort.strictBound_of_RH
#print axioms SchoenfeldRH.schoenfeld_small
