/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import IEANTN.Vocabulary.Zeta

/-!
# A strict reciprocal-ordinate sum below height 1000

The actual positive zeros of zeta, with ordinate at most 1000 and counted with
multiplicity, have reciprocal-ordinate sum less than 2.03. Summability is explicit.
The proof uses the already verified location and uniqueness results at height 1000;
its only new numerical work is one integer sum over their existing 649 entries.
This supplies a sharper finite-head input to the Rosser--Schoenfeld Theorem 5 route.
It is distinct from the height-20000 bounds recorded in LowZeroes and PlattZeroSum.
-/

namespace ZetaLowReciprocal.v1

/-- The positive reciprocal-ordinate sum through height 1000 is strictly less than
2.03. The height endpoint is included and zero ordinate excluded. The weight is the
actual `zetaOrder`; summability prevents an assertion about a divergent tsum's junk
value. Both imported numerical-zero conclusions already have canonical receipts. -/
noncomputable def reciprocal_sum_lt : Prop :=
  Summable (fun ρ : IEANTN.zetaZeroesIn Set.univ (Set.Ioc (0 : ℝ) 1000) =>
    (1 / (ρ : ℂ).im) * (IEANTN.zetaOrder ρ : ℝ)) ∧
  IEANTN.zetaZeroesSum Set.univ (Set.Ioc (0 : ℝ) 1000)
    (fun ρ : ℂ => 1 / ρ.im) < (2.03 : ℝ)

end ZetaLowReciprocal.v1
