/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import IEANTN.Nodes.Buthe.v1.Conclusions
import IEANTN.Nodes.Buthe.v2.Conclusions

/-!
# Bridge: `Buthe.v1.theorem_2_li_gt_pi` from (1.7) and Lemma 3

Büthe's equation (1.7) (`Buthe.v1.theorem_2_theta_lower`) gives `0.05 * √t < t - θ(t)` for every
`t ∈ [1, 10^19]`, hence `0 < t - θ(t)` throughout `[2, 10^19]`. Applying the positivity clause of
Lemma 3 (`Buthe.v2.lemma_3_positivity`) at `T = 10^19` yields equation (1.10)
(`Buthe.v1.theorem_2_li_gt_pi`): `0 < li(x) - π(x)` for all `x ∈ [2, 10^19]`.
-/

namespace IEANTN.Bridges.Buthe

/-- Büthe's equation (1.7) and the positivity clause of Lemma 3 imply (1.10) on `[2, 10^19]`. -/
theorem theorem_2_li_gt_pi_of_theta_lower
    (hθ : Buthe.v1.theorem_2_theta_lower)
    (hpos : Buthe.v2.lemma_3_positivity) :
    Buthe.v1.theorem_2_li_gt_pi :=
  hpos (10 ^ (19 : ℕ)) fun t ht2 ht19 =>
    (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))).trans
      (hθ t (by linarith) ht19)

end IEANTN.Bridges.Buthe
