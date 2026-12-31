/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Sampling

/-! Interior convergence of the symmetric sampling kernel by Riemann-Lebesgue. -/

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology FourierTransform
namespace Brown1967.Sampling

private theorem wave_diff_ne_one {x t : ℝ} (hx : |x| < π) (ht : t ∈ Icc (-π) π)
    (hne : t ≠ x) : wave (x - t) ≠ 1 := by
  intro he
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp he
  have h : x - t = (n : ℝ) * (2 * π) := by
    simpa using congrArg Complex.im hn
  rcases abs_lt.mp hx with ⟨hx₁, hx₂⟩
  rcases ht with ⟨ht₁, ht₂⟩
  rcases lt_trichotomy n 0 with hneg | rfl | hpos
  · have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    nlinarith [Real.pi_pos]
  · simp only [Int.cast_zero, zero_mul] at h
    exact hne (sub_eq_zero.mp h).symm
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith [Real.pi_pos]

/-- Taking the quotient of two extended slopes removes the singularity at `x`. -/
private theorem exists_wave_quotient (a x : ℝ) (hx : |x| < π) :
    ∃ q : ℝ → ℂ, ContinuousOn q (Icc (-π) π) ∧ ∀ t ∈ Icc (-π) π,
      wave (a*t) - wave (a*x) = q t * (1 - wave (x-t)) := by
  let f := fun t : ℝ => wave (a*t)
  let d := fun t : ℝ => 1 - wave (x-t)
  have dx : d x = 0 := by simp [d, wave]
  have hd : HasDerivAt d Complex.I x := by
    simpa [d, wave] using ((((hasDerivAt_id' x).const_sub x).ofReal_comp.const_mul
      Complex.I).cexp.const_sub 1)
  have hne : ∀ t ∈ Icc (-π) π, dslope d x t ≠ 0 := by
    intro t ht
    by_cases he : t = x
    · rw [he, dslope_same, hd.deriv]
      exact Complex.I_ne_zero
    · intro hz
      have h := sub_smul_dslope d x t
      rw [hz, smul_zero, dx, sub_zero] at h
      exact wave_diff_ne_one hx ht he (sub_eq_zero.mp h.symm).symm
  have hx' := Icc_mem_nhds (abs_lt.mp hx).1 (abs_lt.mp hx).2
  refine ⟨fun t => dslope f x t / dslope d x t, ?_, ?_⟩
  · apply ContinuousOn.div _ _ hne
    · rw [continuousOn_dslope hx']
      unfold f wave
      constructor <;> fun_prop
    · rw [continuousOn_dslope hx']
      exact ⟨by unfold d wave; fun_prop, hd.differentiableAt⟩
  · intro t ht
    change f t - f x = dslope f x t / dslope d x t * d t
    rw [← sub_smul_dslope, ← sub_smul_dslope_of_zero dx t, Complex.real_smul,
      Complex.real_smul]
    field_simp [hne t ht]

private theorem dirichlet_telescope (y : ℝ) (N : ℕ) :
    (1 - wave y) * ∑ n ∈ Finset.Icc (-(N : ℤ)) N, wave (n*y) =
    wave (-(N : ℝ)*y) - wave (((N : ℝ)+1)*y) := by
  let F := fun n : ℤ => wave (n*y)
  have h (n : ℤ) : (1 - wave y) * wave (n*y) = F n - F (n+1) := by
    simp only [F, Int.cast_add, Int.cast_one, add_mul, one_mul, wave_add]
    ring
  rw [Finset.mul_sum]
  simp_rw [h]
  rw [Finset.sum_Icc_eq_sum_Ico_add _ (by omega), Finset.sum_Ico_int_sub]
  simp only [F, Int.cast_neg, Int.cast_natCast, Int.cast_add, Int.cast_one]
  ring

private theorem wave_integral_zero (q : ℝ → ℂ) (x : ℝ) (u : ℕ → ℝ)
    (hu : Tendsto (fun N => u N / (2 * π)) atTop (cocompact ℝ)) :
    Tendsto (fun N => ∫ t in Icc (-π) π, q t * wave (u N * (x-t))) atTop (𝓝 0) := by
  have h := (Real.zero_at_infty_fourier ((Icc (-π) π).indicator q)).comp hu
  rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
  refine h.congr' (Eventually.of_forall fun N => ?_)
  change ‖𝓕 ((Icc (-π) π).indicator q) (u N / (2 * π))‖ = _
  rw [Real.fourier_real_eq_integral_exp_smul]
  have heq : (∫ t in Icc (-π) π, q t * wave (u N * (x-t))) =
      wave (u N*x) * ∫ t, Complex.exp (↑(-2 * π * t * (u N / (2 * π))) * Complex.I) •
        (Icc (-π) π).indicator q t := by
    rw [← integral_indicator measurableSet_Icc, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ Icc (-π) π
    · rw [indicator_of_mem ht, indicator_of_mem ht, smul_eq_mul,
        show u N * (x-t) = u N*x + -2 * π * t * (u N / (2 * π)) by
          field_simp; ring, wave_add]
      unfold wave
      rw [mul_comm _ Complex.I]
      ring
    · simp [ht]
  dsimp only
  rw [heq, norm_mul, wave_norm, one_mul]

/-- Inside the period, the Dirichlet kernel reproduces the original wave in the limit. -/
theorem kernel_interior
    (hid : ∀ a x : ℝ, ∀ N : ℕ, kernel a x N - wave (a*x) = (1/(2*π) : ℂ) *
      ∫ t in Set.Icc (-π) π, (wave (a*t) - wave (a*x)) *
        ∑ n ∈ Finset.Icc (-(N : ℤ)) N, wave (n*(x-t)))
    (a x : ℝ) (hx : |x| < π) : Tendsto (kernel a x) atTop (𝓝 (wave (a*x))) := by
  obtain ⟨q, hq, hqp⟩ := exists_wave_quotient a x hx
  have hint (u : ℝ) : IntegrableOn (fun t => q t * wave (u * (x-t))) (Icc (-π) π) :=
    (hq.mul (by unfold wave; fun_prop)).integrableOn_compact isCompact_Icc
  have hneg := wave_integral_zero q x (fun N => -(N : ℝ))
    (((tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_div_const
      (by positivity)).mono_right atBot_le_cocompact)
  have hpos := wave_integral_zero q x (fun N => (N : ℝ) + 1)
    (((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_div_const
      (by positivity)).mono_right atTop_le_cocompact)
  have hlim := (hneg.sub hpos).const_mul (1/(2*π) : ℂ)
  rw [sub_zero, mul_zero] at hlim
  apply tendsto_sub_nhds_zero_iff.mp
  refine hlim.congr' (Eventually.of_forall fun N => ?_)
  dsimp only
  rw [hid, ← integral_sub (hint _) (hint _)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  rw [hqp t ht, mul_assoc, dirichlet_telescope, mul_sub (q t)]

end Brown1967.Sampling
