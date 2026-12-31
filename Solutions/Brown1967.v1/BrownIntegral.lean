/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Sampling

/-! The integral representation of sampling sums and the tail bound. -/

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology
namespace Brown1967.Sampling
open Brown1967.v1

private theorem integrable_mul_wave {F : ℝ → ℂ} (hF : Integrable F) (t : ℝ) :
    Integrable (fun ω => F ω * wave (t * ω)) := by
  have hm : Continuous (fun ω => wave (t * ω)) := by
    unfold wave
    fun_prop
  refine hF.norm.mono' (hF.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
  filter_upwards with ω
  simp

private theorem samplingPartialSum_eq {F : ℝ → ℂ} {W : ℝ} (hF : Integrable F)
    (hW : 0 < W) (t : ℝ) (N : ℕ) :
    samplingPartialSum F W t N = (1 / (2 * π) : ℂ) *
      ∫ ω : ℝ, F ω * kernel (2 * W * t) (ω / (2 * W)) N := by
  let G (n : ℤ) (ω : ℝ) := F ω * wave ((n : ℝ) / (2 * W) * ω) *
    (interpolant W (t - (n : ℝ) / (2 * W)) : ℂ)
  have hG (n : ℤ) : Integrable (G n) := (integrable_mul_wave hF _).mul_const _
  have heq (ω : ℝ) : F ω * kernel (2 * W * t) (ω / (2 * W)) N =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, G n ω := by
    rw [kernel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have harg : π * (2 * W * t - n) = 2 * π * W * (t - n / (2 * W)) := by
      field_simp
    rw [harg]
    simp only [G, interpolant, mul_assoc, div_mul_eq_mul_div, mul_div_assoc]
  simp_rw [heq]
  rw [integral_finsetSum _ (fun n _ => hG n), Finset.mul_sum, samplingPartialSum]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold G inverseTransform wave
  rw [integral_mul_const, mul_assoc]

private theorem rescale_limit {W t : ℝ} (hW : 0 < W)
    (hc : ∀ᵐ x : ℝ, ∃ z : ℂ, Tendsto (kernel (2 * W * t) x) atTop (𝓝 z) ∧
      ‖z‖ = 1 ∧ (|x| < π → z = wave (2 * W * t * x))) :
    ∃ Z : ℝ → ℂ, ∀ᵐ ω : ℝ,
      Tendsto (kernel (2 * W * t) (ω / (2 * W))) atTop (𝓝 (Z ω)) ∧
      ‖Z ω‖ = 1 ∧ (|ω| ≤ 2 * π * W → Z ω = wave (t * ω)) := by
  have hpos : 0 < 2 * W := by positivity
  have hq : Measure.QuasiMeasurePreserving (fun ω : ℝ => ω / (2 * W)) volume volume := by
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using
      Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hpos.ne')
  refine ⟨fun ω => limUnder atTop (kernel (2 * W * t) (ω / (2 * W))), ?_⟩
  filter_upwards [hq.ae hc, volume.ae_ne (2 * π * W), volume.ae_ne (-(2 * π * W))]
    with ω hω h₁ h₂
  obtain ⟨z, hz, hn, heq⟩ := hω
  rw [hz.limUnder_eq]
  refine ⟨hz, hn, fun h => ?_⟩
  have hne : |ω| ≠ 2 * π * W := fun e =>
    ((abs_eq (by positivity)).mp e).elim h₁ h₂
  have hlt : |ω / (2 * W)| < π := by
    rw [abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
    convert lt_of_le_of_ne h hne using 1
    ring
  rw [heq hlt, show 2 * W * t * (ω / (2 * W)) = t * ω by field_simp]

private theorem tail_bound {F Z : ℝ → ℂ} {W t : ℝ} (hF : Integrable F)
    (hZ : Integrable (fun ω => F ω * Z ω))
    (hz : ∀ᵐ ω : ℝ, ‖Z ω‖ = 1 ∧ (|ω| ≤ 2 * π * W → Z ω = wave (t * ω))) :
    ‖inverseTransform F t - (1 / (2 * π) : ℂ) * ∫ ω : ℝ, F ω * Z ω‖ ≤
      (1 / π) * ∫ ω in {ω : ℝ | 2 * π * W < |ω|}, ‖F ω‖ := by
  let s := {ω : ℝ | 2 * π * W < |ω|}
  have hs : MeasurableSet s := measurableSet_lt measurable_const measurable_id.abs
  let g := s.indicator (fun ω => 2 * ‖F ω‖)
  have hg : Integrable g := (hF.norm.const_mul 2).indicator hs
  have hle : ‖∫ ω : ℝ, F ω * wave (t * ω) - F ω * Z ω‖ ≤ ∫ ω, g ω := by
    refine norm_integral_le_of_norm_le hg ?_
    filter_upwards [hz] with ω hω
    by_cases h : ω ∈ s
    · rw [show g ω = 2 * ‖F ω‖ from indicator_of_mem h _, ← mul_sub, norm_mul]
      have hsub := norm_sub_le (wave (t * ω)) (Z ω)
      rw [wave_norm, hω.1, one_add_one_eq_two] at hsub
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left hsub (norm_nonneg _)
    · have hle' : |ω| ≤ 2 * π * W := le_of_not_gt h
      simp [g, h, hω.2 hle']
  change ‖(1 / (2 * π) : ℂ) * (∫ ω, F ω * wave (t * ω)) - _‖ ≤ _
  rw [← mul_sub, ← integral_sub (integrable_mul_wave hF t) hZ, norm_mul, norm_div, norm_one,
      norm_mul, Complex.norm_two, Complex.norm_of_nonneg pi_pos.le]
  refine (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 1 / (2 * π))).trans_eq ?_
  unfold g
  rw [integral_indicator hs, integral_const_mul, ← mul_assoc]
  congr 1
  ring

theorem brown_of_kernel (hb : ∀ a : ℝ, ∃ C : ℝ, ∀ x N, ‖kernel a x N‖ ≤ C)
    (hc : ∀ a : ℝ, ∀ᵐ x : ℝ, ∃ z : ℂ, Tendsto (kernel a x) atTop (𝓝 z) ∧ ‖z‖ = 1 ∧
      (|x| < π → z = wave (a * x))) : Brown1967.v1.theorem_1 := by
  intro F W hF hW t
  obtain ⟨C, hC⟩ := hb (2 * W * t)
  obtain ⟨Z, hz⟩ := rescale_limit (t := t) hW (hc _)
  let G (N : ℕ) (ω : ℝ) := F ω * kernel (2 * W * t) (ω / (2 * W)) N
  have hm (N : ℕ) : AEStronglyMeasurable (G N) := by
    have hcont : Continuous (fun ω => kernel (2 * W * t) (ω / (2 * W)) N) := by
      unfold kernel wave
      fun_prop
    exact hF.aestronglyMeasurable.mul hcont.aestronglyMeasurable
  have hlim : ∀ᵐ ω : ℝ, Tendsto (fun N => G N ω) atTop (𝓝 (F ω * Z ω)) := by
    filter_upwards [hz] with ω hω using hω.1.const_mul (F ω)
  refine ⟨(1 / (2 * π) : ℂ) * ∫ ω, F ω * Z ω, ?_, ?_⟩
  · have hbnd (N : ℕ) : ∀ᵐ ω : ℝ, ‖G N ω‖ ≤ ‖F ω‖ * C := by
      filter_upwards with ω
      unfold G
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC _ N) (norm_nonneg _)
    have hconv := tendsto_integral_of_dominated_convergence _ hm (hF.norm.mul_const C) hbnd hlim
    refine (hconv.const_mul (1 / (2 * π) : ℂ)).congr' ?_
    exact Eventually.of_forall fun N => (samplingPartialSum_eq hF hW t N).symm
  · refine tail_bound hF ?_ (hz.mono fun _ h => h.2)
    refine hF.norm.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hlim) ?_
    filter_upwards [hz] with ω hω
    simp [hω.2.1]

end Brown1967.Sampling
