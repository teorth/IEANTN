import LeanLab.RamareSaouter2003.Decomp290c
import LeanLab.RamareSaouter2003.Decomp290b
import LeanLab.RamareSaouter2003.Theorem4LiteralZeta
import LeanLab.RamareSaouter2003.Lemma1Zeta
import LeanLab.RamareSaouter2003.Decomp1531a
import LeanLab.RamareSaouter2003.Decomp1531b

/-!
P0099, Theorem 4, printed pp. 17 to 20, displays 10 to 18.
The explicit formula uses the sign correction in Ramare 2023, Lemma 1.1.
The corrected constant cancels in the psi difference.
AI wrote this Lean code. Binary Goldbach is OPEN.
All six LEAF inputs remain OPEN. The assemblies are CONDITIONAL ON them.
-/

namespace LeanLab.RamareSaouter2003.Decomp290a

open Real Chebyshev Smooth Thm4Parts Thm4Literal Thm4Assembly L3Zeta L3Zeros Decomp290c

/-- The weighted identity split into near and far sums. CONDITIONAL ON the
explicit formula and convergence leaves in Decomp290c. -/
theorem weighted_formula (m : ℕ) (X u T : ℝ) (hm : 2 ≤ m)
    (hX : 10 ^ 12 ≤ X) (hu : 0 < u) (hmu : (m : ℝ) * u ≤ 0.0001)
    (hT : 1000 ≤ T) :
    (∫ t in (0 : ℝ)..1, Dψ X u (m * u) t * fm m t) =
      (∫ t in (0 : ℝ)..1,
        (Real.exp u * (1 + m * u * t) * X - (1 + m * u * t) * X) * fm m t) -
      nearSum m X u T - farSum m X u T -
        ∫ t in (0 : ℝ)..1,
          (1 / 2) * (Real.log (1 - 1 / (Real.exp u * ((1 + m * u * t) * X)) ^ 2) -
            Real.log (1 - 1 / ((1 + m * u * t) * X) ^ 2)) * fm m t := by
  have hs := Decomp290c.zero_sum_split m X u T
    (Decomp290c.zeroTerm_summable m X u hm hX hu hmu)
  have hformula := Decomp290c.weighted_formula_total m X u hm hX hu hmu
  linarith

end LeanLab.RamareSaouter2003.Decomp290a

#print axioms LeanLab.RamareSaouter2003.Decomp290a.weighted_formula
