/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import FiniteSplice
import IEANTN.Nodes.PlattTrudgian.v1.Conclusions

/-!
# Partial solution: `MTY.v1`

`FiniteSplice.finite_range` proves the finite part of Theorem Main conditional on
the two other regions. Neither of those inputs is proved here.
-/

theorem MTY.v1.challenge_classical_zero_free_region
    (platttrudgian_v1_rh_up_to : PlattTrudgian.v1.rh_up_to) :
    MTY.v1.classical_zero_free_region := by
  sorry

theorem MTY.v1.challenge_korobov_vinogradov_region
    (platttrudgian_v1_rh_up_to : PlattTrudgian.v1.rh_up_to)
    (mty_v1_classical_zero_free_region : MTY.v1.classical_zero_free_region)
    (mty_v1_intermediate_zero_free_region : MTY.v1.intermediate_zero_free_region) :
    MTY.v1.korobov_vinogradov_region := by
  intro σ t ht hσ
  rcases le_or_gt (Real.log t) 52238 with h | h
  · exact MTY.v1.FiniteSplice.finite_range mty_v1_classical_zero_free_region
      mty_v1_intermediate_zero_free_region σ t ht h hσ
  · -- Open: Theorem Main for log t > 52238.
    sorry

theorem MTY.v1.challenge_intermediate_zero_free_region : MTY.v1.intermediate_zero_free_region := by
  sorry
