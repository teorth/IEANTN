/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import SharpConstant
import MiddleAssembly
import IEANTN.Nodes.RosserSchoenfeld1962Theorem5Middle.v1.Conclusions

theorem RosserSchoenfeld1962Theorem5Middle.v1.challenge_series_constant_lt
    (rosserschoenfeld1962mertensconstant_v1_correction_summable :
      RosserSchoenfeld1962MertensConstant.v1.correction_summable) :
    RosserSchoenfeld1962Theorem5Middle.v1.series_constant_lt :=
  RSMiddle.series_constant_lt_2617 rosserschoenfeld1962mertensconstant_v1_correction_summable

theorem RosserSchoenfeld1962Theorem5Middle.v1.challenge_middle_band
    (rosserschoenfeld1962mertensconstant_v1_series_constant_gt :
      RosserSchoenfeld1962MertensConstant.v1.series_constant_gt)
    (rosserschoenfeld1962theorem5middle_v1_series_constant_lt :
      RosserSchoenfeld1962Theorem5Middle.v1.series_constant_lt) :
    RosserSchoenfeld1962Theorem5Middle.v1.middle_band := by
  intro x hx hxu
  apply RSMiddle.theorem5_middle _
    rosserschoenfeld1962theorem5middle_v1_series_constant_lt hx hxu
  rw [show (2612 : ℝ) / 10000 = 653 / 2500 by norm_num]
  exact rosserschoenfeld1962mertensconstant_v1_series_constant_gt
