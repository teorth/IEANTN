/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.ButheTheorem2Pi.v2.Conclusions
import Transfer

open Real

theorem ButheTheorem2Pi.v2.challenge_theorem_2_li_minus_pi
    (buthenumerics_v1_eq_6_2 : ButheNumerics.v1.eq_6_2)
    (buthe_v1_table_1_interval_bounds : Buthe.v1.table_1_interval_bounds)
    (buthenumericspi_v1_li_minus_pi_below_1e7 : ButheNumericsPi.v1.li_minus_pi_below_1e7) :
    ButheTheorem2Pi.v2.theorem_2_li_minus_pi := by
  intro x hx hX
  rcases le_total x (10 ^ (7 : ℕ)) with h | h
  · simpa only [IEANTN.margin, pow_zero, one_mul] using
      buthenumericspi_v1_li_minus_pi_below_1e7 x hx h
  · refine (ButheTransfer.large buthenumerics_v1_eq_6_2 buthe_v1_table_1_interval_bounds
      buthenumericspi_v1_li_minus_pi_below_1e7 h hX).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith)
      (div_nonneg (sqrt_nonneg _) (log_pos (one_lt_two.trans_le hx)).le)
