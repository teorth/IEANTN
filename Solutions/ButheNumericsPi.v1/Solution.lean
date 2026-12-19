/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Nodes.ButheNumerics.v1.Conclusions
import IEANTN.Nodes.ButheNumericsPi.v1.Conclusions
import SmallRange
import LargeRange

/-!
# Solution: `ButheNumericsPi.v1`

Proves `ButheNumericsPi.v1.challenge_li_minus_pi_below_1e7` solely from `ButheNumerics.v1.eq_6_2`,
splitting `[2, 10^7]` at `100000` into `SmallRange` (`[2, 100000]`) and `LargeRange`
(`[100000, 10^7]`).
-/

theorem ButheNumericsPi.v1.challenge_li_minus_pi_below_1e7
    (buthenumerics_v1_eq_6_2 : ButheNumerics.v1.eq_6_2) :
    ButheNumericsPi.v1.li_minus_pi_below_1e7 := by
  intro x hx2 hx7
  by_cases h100 : x ≤ 100000
  · exact ButheNumericsPiSol.small_range_bound hx2 h100
  · push Not at h100
    exact ButheNumericsPiSol.large_range_bound buthenumerics_v1_eq_6_2 h100.le hx7
