/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Nodes.BKLNW.v3.Conclusions
import IEANTN.Nodes.BKLNWNumerics.v1.Conclusions
import IEANTN.Nodes.Buthe.v1.Conclusions
import IEANTN.Nodes.PlattTrudgian2021.v1.Conclusions
import Corollary51Above

/-!
# Solution: `BKLNW.v3`

Entry point for Comparator. Signature matches the generated `IEANTN.Nodes.BKLNW.v3.Challenge`.
-/

theorem BKLNW.v3.challenge_corollary_5_1_above
    (buthe_v1_theorem_2_theta_lower : Buthe.v1.theorem_2_theta_lower)
    (bklnwnumerics_v1_table8_psi_bound : BKLNWNumerics.v1.table8_psi_bound)
    (bklnwnumerics_v1_table8_last_row : BKLNWNumerics.v1.table8_last_row)
    (platttrudgian2021_v1_theorem_1_classical : PlattTrudgian2021.v1.theorem_1_classical) :
    BKLNW.v3.corollary_5_1_above :=
  BKLNW.v3.Solution.corollary_5_1_above
    buthe_v1_theorem_2_theta_lower
    bklnwnumerics_v1_table8_psi_bound
    bklnwnumerics_v1_table8_last_row
    platttrudgian2021_v1_theorem_1_classical
