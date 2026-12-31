/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Brown1967.v1.Conclusions
import Mathlib

/-! Symmetric sampling sums on the frequency side, with period `2π`. -/

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology
namespace Brown1967.Sampling

def wave (x : ℝ) := Complex.exp (Complex.I * (x : ℂ))

def kernel (a x : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) N, wave ((n : ℝ) * x) * (sinc (π * (a - n)) : ℂ)

@[simp] theorem wave_norm (x : ℝ) : ‖wave x‖ = 1 := by
  simp [wave, Complex.norm_exp]

theorem wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  simp [wave, mul_add, Complex.exp_add]

end Brown1967.Sampling
