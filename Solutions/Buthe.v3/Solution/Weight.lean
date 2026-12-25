/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Mathlib

noncomputable section
open Finset MeasureTheory Set
open scoped ArithmeticFunction
namespace Cancel

def w (s : ℝ) : ℝ := if s ≤ 1 then (1 - s)^3 * (1 - 5*s) / 4 else 0

def W (s : ℝ) : ℝ := if s = 0 then -1/8 else ∑ n ∈ Finset.Icc 1 ⌊1/s⌋₊, w (n*s)

theorem continuous_w : Continuous w := by
  unfold w
  apply Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  intro s hs
  simp [hs]

end Cancel
