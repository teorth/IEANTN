/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenzhuo Zhao
-/
import IEANTN.Nodes.BKLNW.v2.Conclusions
import IEANTN.Nodes.BKLNWNumerics.v1.Conclusions
import IEANTN.Nodes.Buthe.v1.Conclusions
import IEANTN.Nodes.PlattTrudgian2021.v1.Conclusions
import Table8Tail
import Corollary51

/-!
# Solution: `BKLNW.v2`

Entry point for Comparator. Signatures match the generated `IEANTN.Nodes.BKLNW.v2.Challenge`.
-/

theorem BKLNW.v2.challenge_corollary_5_1
    (buthe_v1_theorem_2_theta_lower : Buthe.v1.theorem_2_theta_lower)
    (bklnwnumerics_v1_table8_psi_bound : BKLNWNumerics.v1.table8_psi_bound)
    (platttrudgian2021_v1_theorem_1_numerical : PlattTrudgian2021.v1.theorem_1_numerical) :
    BKLNW.v2.corollary_5_1 :=
  BKLNW.v2.Solution.corollary_5_1
    buthe_v1_theorem_2_theta_lower
    bklnwnumerics_v1_table8_psi_bound
    platttrudgian2021_v1_theorem_1_numerical

theorem BKLNW.v2.challenge_table8_psi_bound_above
    (bklnwnumerics_v1_table8_psi_bound : BKLNWNumerics.v1.table8_psi_bound)
    (bklnwnumerics_v1_table8_last_row : BKLNWNumerics.v1.table8_last_row) :
    BKLNW.v2.table8_psi_bound_above :=
  BKLNW.v2.Solution.table8_psi_bound_above
    bklnwnumerics_v1_table8_psi_bound
    bklnwnumerics_v1_table8_last_row
