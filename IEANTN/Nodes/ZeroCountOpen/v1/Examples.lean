/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import Mathlib.Tactic.Linarith
import IEANTN.Nodes.ZeroCountOpen.v1.Conclusions

/-!
# Examples for `ZeroCountOpen.v1`
-/

namespace ZeroCountOpen.v1.Examples

open IEANTN

/-- A closed count trapped near a fixed value just below `T` bounds the open count at `T`. -/
example (h : ioc_bound_to_ioo) (a T c δ : ℝ) (ha : a < T)
    (hb : ∀ t : ℝ, a < t → t < T → |ZeroCount.v1.zetaNClosed t - c| ≤ δ) :
    zetaN T ∈ Set.Icc (c - δ) (c + δ) := by
  have he : |zetaN T - c| ≤ δ :=
    h (fun _ => c) (fun _ => δ) a T ha continuousAt_const continuousAt_const hb
  obtain ⟨hl, hu⟩ := abs_le.mp he
  constructor <;> linarith

end ZeroCountOpen.v1.Examples
