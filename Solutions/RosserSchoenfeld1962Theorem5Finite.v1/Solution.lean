/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import Numerics

namespace RosserSchoenfeld1962Theorem5Finite.v1

theorem challenge_upper_main_strictMonoOn : upper_main_strictMonoOn :=
  RS1962Finite.upperMain_strictMonoOn

theorem challenge_endpoint_reduction : endpoint_reduction :=
  RS1962Finite.endpoint_reduction

theorem challenge_numerical_upper_bound : numerical_upper_bound := by
  intro x hx hx'
  have h := RS1962Finite.endpoint_reduction 286 680 (by norm_num) (653 / 2500)
    RS1962Finite.checked_endpoints x hx (by norm_num; exact hx')
  unfold upperMain at h
  linarith

theorem challenge_upper_bound_from_constant_lower : upper_bound_from_constant_lower := by
  intro B hB x hx hx'
  have h := challenge_numerical_upper_bound x hx hx'
  linarith

end RosserSchoenfeld1962Theorem5Finite.v1
