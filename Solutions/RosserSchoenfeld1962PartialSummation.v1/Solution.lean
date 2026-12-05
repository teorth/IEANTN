/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import PartialSummation

namespace RosserSchoenfeld1962PartialSummation.v1

theorem challenge_equation_4_18 : equation_4_18 := by
  intro x hx
  exact Proof.partialSummation hx

theorem challenge_mertens_limit_from_integrable_error : mertens_limit_from_integrable_error := by
  intro hi
  exact Proof.mertens_limit hi

theorem challenge_equation_4_20_from_mertens_limit : equation_4_20_from_mertens_limit := by
  intro B hi hB x hx
  exact Proof.error_identity B hi hB hx

end RosserSchoenfeld1962PartialSummation.v1
