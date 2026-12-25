/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Solution.Weighted
import Solution.KernelCancellation

/-! # The concrete cancellation kernel satisfies the primitive hypotheses -/

namespace ButheKernel

theorem measurable_P : Measurable P := by
  have heq : P = fun s : ℝ => cubic ⌊1 / s⌋₊ s := by
    funext s
    rcases le_or_gt s 0 with hs | hs
    · have h : 1 / s ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one hs
      rw [P_of_nonpos hs, Nat.floor_of_nonpos h]; simp [cubic]
    · exact P_floor hs
  rw [heq]
  have hm : Measurable (fun s : ℝ => (⌊1 / s⌋₊ : ℝ)) :=
    (measurable_of_countable (f := fun n : ℕ => (n : ℝ))).comp
      ((measurable_const (a := (1 : ℝ))).div measurable_id).nat_floor
  unfold cubic
  fun_prop

end ButheKernel

namespace Buthe.Weighted
open ButheKernel Real

theorem primitive : Primitive P where
  meas := measurable_P
  negative _ hs := P_of_nonpos hs.le
  bounds s _ := ⟨P_nonneg s, P_le s⟩
  support _ hs := P_eq_zero hs
  last s hs := by
    rw [P_cell 1 le_rfl (by norm_num; linarith [hs.2] : 1 / ((1 : ℕ) + 1 : ℝ) ≤ 1 - s)
      (by norm_num; linarith [hs.1]), cubic, Nat.cast_one]
    ring
  mass := by rw [integral_P]; norm_num
  weighted := sqrt_moment
  discrepancy z hz := by
    change -0.56 * (log z + 1) ≤ Cancel.E P z ∧ Cancel.E P z ≤ 0.304 * log z + 0.56
    obtain ⟨hl, hu⟩ := abs_le.mp (E_abs_le hz)
    constructor
    · linarith [log_nonneg hz]
    · linarith

end Buthe.Weighted
