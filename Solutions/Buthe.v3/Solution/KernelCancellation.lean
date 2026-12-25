/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Solution.Cancellation
import Solution.Kernel

/-! # Applying weighted cancellation to the concrete kernels

The two definitions of the sum over multiples agree at positive arguments.
The assigned values at zero differ, so we transfer derivatives only locally.
-/

open MeasureTheory Finset
namespace ButheKernel

theorem W_eq_cancel {s : ℝ} (hs : 0 < s) : W s = Cancel.W s := by
  rw [W, Cancel.W, ite_eq_right hs.ne', ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp [add_comm, Cancel.w, w]

theorem cancel_deriv : ∀ s ∈ Set.Ioo 0 1, HasDerivAt Cancel.W (P s) s := by
  intro s hs
  apply (hasDerivAt_W hs.1).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hs.1] with t ht
  exact (W_eq_cancel ht).symm

theorem weighted_cancellation {z : ℝ} (hz : 1 ≤ z) :
    (∫ s in (0 : ℝ)..1, P s * (z*s - Chebyshev.psi (z*s))) =
      (∑ n ∈ Icc 1 ⌊z⌋₊, w (n/z) * Real.log n) -
      ∫ t in (0 : ℝ)..z, w (t/z) * Real.log t :=
  Cancel.weighted_cancellation hz P_integrable cancel_deriv

theorem E_abs_le {z : ℝ} (hz : 1 ≤ z) :
    |Cancel.E P z| ≤ 0.304 * (Real.log z + 1) :=
  Cancel.E_abs_le hz P_integrable cancel_deriv

theorem integral_K_psi_eq {y : ℝ} (hy : 0 < y) :
    (∫ s in (0 : ℝ)..1, K s * (y*s - Chebyshev.psi (y*s))) =
    Cancel.E P y + (3/4) * Cancel.E P (y/4) := by
  have hi (z : ℝ) (hz : 0 < z) :
      IntervalIntegrable (fun s => P s * (z*s - Chebyshev.psi (z*s))) volume 0 1 := by
    simp_rw [mul_sub]
    exact (P_integrable.mul_continuousOn (by fun_prop)).sub (Cancel.integrable_P_psi hz P_integrable)
  have he (s : ℝ) : y * (s / 4) = y/4 * s := by ring
  rw [integral_K_mul (f := fun s => y*s - Chebyshev.psi (y*s)) (hi y hy)
    (by simp_rw [he]; exact hi (y/4) (by positivity))]
  simp_rw [he]
  rfl

theorem integral_K_psi_abs_le {y : ℝ} (hy : 4 ≤ y) :
    |∫ s in (0 : ℝ)..1, K s * (y*s - Chebyshev.psi (y*s))| ≤
    1.75 * (0.304 * (Real.log y + 1)) := by
  rw [integral_K_psi_eq (by linarith : 0 < y)]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (3:ℝ)/4)]
  have h := Real.log_le_log (by linarith : 0 < y/4) (by linarith : y/4 ≤ y)
  linarith [E_abs_le (by linarith : 1 ≤ y), E_abs_le (by linarith : 1 ≤ y/4)]

end ButheKernel
