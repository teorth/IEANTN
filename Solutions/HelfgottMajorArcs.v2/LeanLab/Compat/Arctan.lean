/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
module

public import Mathlib

@[expose] public section

/-! The bound `arctan x ≤ x` for `x ≥ 0`, which the source's Mathlib provides under this name and
this one does not. -/

theorem Real.arctan_le_self {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  rcases hx.eq_or_lt with rfl | h
  · simp
  · have h0 : 0 < Real.arctan x := by simpa using Real.arctan_strictMono h
    have := (Real.lt_tan h0 (Real.arctan_lt_pi_div_two x)).le
    rwa [Real.tan_arctan] at this
