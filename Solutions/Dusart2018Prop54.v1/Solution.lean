/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Nodes.BKLNW.v2.Conclusions
import IEANTN.Nodes.ButheNumerics.v1.Conclusions
import IEANTN.Nodes.Dusart2018Prop54.v1.Conclusions
import IEANTN.Nodes.FKS.v3.Conclusions
import Ladder01
import Ladder02
import Ladder03
import Ladder04
import Ladder05
import Ladder06
import Ladder07
import Ladder08
import Ladder09
import Ladder10
import Ladder11
import Ladder12
import Ladder13
import Ladder14
import Ladder15
import Ladder16
import LargeRange

/-!
# Solution: `Dusart2018Prop54.v1`

Proves `Dusart2018Prop54.v1.challenge_proposition_5_4` unconditionally on `[89693, 110007371)` via
16 parallel kernel-verified Pocklington prime ladder shards (`Ladder01`–`Ladder16`) and on
`[110000000, ∞)` via `ButheNumerics.v1.eq_6_2`, four rows of `BKLNW.v2.table8_psi_bound_above`,
and `FKS.v3.psi_classical_bound` (`LargeRange`).
-/

theorem Dusart2018Prop54.v1.challenge_proposition_5_4
    (buthenumerics_v1_eq_6_2 : ButheNumerics.v1.eq_6_2)
    (bklnw_v2_table8_psi_bound_above : BKLNW.v2.table8_psi_bound_above)
    (fks_v3_psi_classical_bound : FKS.v3.psi_classical_bound) :
    Dusart2018Prop54.v1.proposition_5_4 := by
  intro x hx
  by_cases h01 : x < 198491
  · exact Dusart2018Prop54.Ladder01.range_bound x hx h01
  push Not at h01
  by_cases h02 : x < 410029
  · exact Dusart2018Prop54.Ladder02.range_bound x h01 h02
  push Not at h02
  by_cases h03 : x < 783661
  · exact Dusart2018Prop54.Ladder03.range_bound x h02 h03
  push Not at h03
  by_cases h04 : x < 1401233
  · exact Dusart2018Prop54.Ladder04.range_bound x h03 h04
  push Not at h04
  by_cases h05 : x < 2372101
  · exact Dusart2018Prop54.Ladder05.range_bound x h04 h05
  push Not at h05
  by_cases h06 : x < 3831119
  · exact Dusart2018Prop54.Ladder06.range_bound x h05 h06
  push Not at h06
  by_cases h07 : x < 5951867
  · exact Dusart2018Prop54.Ladder07.range_bound x h06 h07
  push Not at h07
  by_cases h08 : x < 8948813
  · exact Dusart2018Prop54.Ladder08.range_bound x h07 h08
  push Not at h08
  by_cases h09 : x < 13088281
  · exact Dusart2018Prop54.Ladder09.range_bound x h08 h09
  push Not at h09
  by_cases h10 : x < 18686873
  · exact Dusart2018Prop54.Ladder10.range_bound x h09 h10
  push Not at h10
  by_cases h11 : x < 26131223
  · exact Dusart2018Prop54.Ladder11.range_bound x h10 h11
  push Not at h11
  by_cases h12 : x < 35873521
  · exact Dusart2018Prop54.Ladder12.range_bound x h11 h12
  push Not at h12
  by_cases h13 : x < 48470941
  · exact Dusart2018Prop54.Ladder13.range_bound x h12 h13
  push Not at h13
  by_cases h14 : x < 64542431
  · exact Dusart2018Prop54.Ladder14.range_bound x h13 h14
  push Not at h14
  by_cases h15 : x < 84823951
  · exact Dusart2018Prop54.Ladder15.range_bound x h14 h15
  push Not at h15
  by_cases h16 : x < 110007371
  · exact Dusart2018Prop54.Ladder16.range_bound x h15 h16
  push Not at h16
  exact Dusart2018Prop54.LargeRange.large_range_bound
    buthenumerics_v1_eq_6_2 bklnw_v2_table8_psi_bound_above fks_v3_psi_classical_bound
    (by linarith)
