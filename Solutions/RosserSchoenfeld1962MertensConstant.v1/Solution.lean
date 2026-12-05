/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import ConstantNumerics

namespace RosserSchoenfeld1962MertensConstant.v1

theorem challenge_correction_summable : correction_summable :=
  RS1962Constant.primeCorrection_summable

theorem challenge_euler_lower_bound : euler_lower_bound :=
  RS1962Constant.gamma_lower_bound

theorem challenge_series_truncation_lower : series_truncation_lower :=
  RS1962Constant.seriesConstant_lower

theorem challenge_series_constant_gt : series_constant_gt :=
  RS1962Constant.seriesConstant_gt_numeric

theorem challenge_lower_bound_from_series_identity : lower_bound_from_series_identity := by
  intro B hB
  rw [hB]
  exact challenge_series_constant_gt

end RosserSchoenfeld1962MertensConstant.v1
