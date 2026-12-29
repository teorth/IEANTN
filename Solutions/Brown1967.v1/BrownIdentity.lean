/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Sampling

/-! Integral representation and periodic extension of the sampling kernel. -/

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology
namespace Brown1967.Sampling

private theorem wave_average (b : ℝ) :
    (1 / (2 * π) : ℂ) * (∫ t in Icc (-π) π, wave (b * t)) = (sinc (π * b) : ℂ) := by
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]
  by_cases hb : b = 0
  · simp only [hb, zero_mul, mul_zero, sinc_zero, wave, Complex.ofReal_zero,
      Complex.exp_zero, intervalIntegral.integral_const, Complex.real_smul, Complex.ofReal_one]
    push_cast
    field_simp
    ring
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  rw [intervalIntegral.integral_comp_mul_left wave hb, mul_neg, mul_comm b π]
  have hw : (∫ t in -(π * b)..π * b, wave t) = 2 * (↑(π * b) : ℂ) * sinc (π * b) := by
    simpa only [wave, mul_comm Complex.I] using integral_exp_mul_I_eq_sinc (π * b)
  rw [hw, Complex.real_smul]
  push_cast
  field_simp

private theorem kernel_integral (a x : ℝ) (N : ℕ) :
    kernel a x N = (1 / (2 * π) : ℂ) * ∫ t in Icc (-π) π,
      wave (a * t) * ∑ n ∈ Finset.Icc (-(N : ℤ)) N, wave (n * (x - t)) := by
  have he (t : ℝ) (n : ℤ) : wave (a * t) * wave (n * (x - t)) =
      wave (n * x) * wave ((a - n) * t) := by
    rw [← wave_add, ← wave_add]
    congr 1
    ring
  simp_rw [Finset.mul_sum, he]
  rw [integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, mul_left_comm, wave_average]
  · intro n _
    apply Continuous.integrableOn_Icc
    unfold wave
    fun_prop

private theorem kernel_zero (x : ℝ) (N : ℕ) : kernel 0 x N = 1 := by
  unfold kernel
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp [wave]
  · intro n _ hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [zero_sub, mul_neg, sinc_neg, mul_comm π, sinc_of_ne_zero (mul_ne_zero hn' pi_ne_zero),
      sin_int_mul_pi]
    simp

theorem kernel_identity (a x : ℝ) (N : ℕ) :
    kernel a x N - wave (a * x) = (1 / (2 * π) : ℂ) * ∫ t in Set.Icc (-π) π,
      (wave (a * t) - wave (a * x)) * ∑ n ∈ Finset.Icc (-(N : ℤ)) N, wave (n * (x - t)) := by
  have hz := (kernel_integral 0 x N).symm.trans (kernel_zero x N)
  have h0 : wave 0 = 1 := by simp [wave]
  simp only [zero_mul, h0, one_mul] at hz
  simp_rw [sub_mul]
  rw [integral_sub, mul_sub, ← kernel_integral, integral_const_mul, mul_left_comm, hz, mul_one]
  all_goals
    apply Continuous.integrableOn_Icc
    unfold wave
    fun_prop

private theorem kernel_shift (a x : ℝ) (k : ℤ) :
    kernel a (x + k • (2 * π)) = kernel a x := by
  funext N
  unfold kernel
  refine Finset.sum_congr rfl fun n _ => ?_
  have h : wave (n * (k • (2 * π))) = 1 := by
    unfold wave
    rw [← Complex.exp_int_mul_two_pi_mul_I (n * k)]
    congr 1
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [mul_add, wave_add, h, mul_one]

theorem kernel_ae (hi : ∀ a x : ℝ, |x| < π → Tendsto (kernel a x) atTop (𝓝 (wave (a * x)))) :
    ∀ a : ℝ, ∀ᵐ x : ℝ, ∃ z : ℂ, Tendsto (kernel a x) atTop (𝓝 z) ∧
      ‖z‖ = 1 ∧ (|x| < π → z = wave (a * x)) := by
  intro a
  filter_upwards [(countable_range (fun k : ℤ => -π + k • (2 * π))).ae_notMem volume] with x hx
  by_cases h : |x| < π
  · exact ⟨_, hi a x h, wave_norm _, fun _ => rfl⟩
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 2 * π) x (-π)
  have hb : |x - k • (2 * π)| < π := by
    refine abs_lt.mpr ⟨lt_of_le_of_ne hk.1 ?_, ?_⟩
    · intro he
      exact hx ⟨k, eq_sub_iff_add_eq.mp he⟩
    · linarith [hk.2]
  refine ⟨_, ?_, wave_norm (a * (x - k • (2 * π))), fun h' => (h h').elim⟩
  have he := kernel_shift a (x - k • (2 * π)) k
  rw [sub_add_cancel] at he
  rw [he]
  exact hi a _ hb

end Brown1967.Sampling
