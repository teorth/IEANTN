import LeanLab.RamareSaouter2003.ZeroTerm594
import LeanLab.RamareSaouter2003.CorrectedLemma4_290

/-!
P0099 pp. 15 and 16, Lemma 4, applied before display 13 on p. 19.
Ramare 2023 Lemma 1.1 supplies the corrected negative constant.
The single-scale formula, zero-series subtraction and logarithmic subtraction
are separate tasks. The final difference has no split height.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/

namespace LeanLab.RamareSaouter2003.Decomp359d

open Real Chebyshev Smooth Thm4Assembly L3Zeta Decomp290c

/-- LEAF. P0099 p. 19 before display 13.
The corrected log 2pi constants cancel in the difference of integrals.
This leaf is solely an identity of real logarithmic integrals. -/
theorem log_integral_difference (m : ℕ) (X u : ℝ) (hm : 2 ≤ m)
    (hX : 10 ^ 12 ≤ X) (hu : 0 < u) (hmu : (m : ℝ) * u ≤ 0.0001) :
    (∫ t in (0 : ℝ)..1,
      (Real.log (2 * π) + (1 / 2) *
        Real.log (1 - 1 / (X * Real.exp u * (1 + m * u * t)) ^ 2)) * fm m t) -
    (∫ t in (0 : ℝ)..1,
      (Real.log (2 * π) + (1 / 2) *
        Real.log (1 - 1 / (X * (1 + m * u * t)) ^ 2)) * fm m t) =
    ∫ t in (0 : ℝ)..1,
      (1 / 2) * (Real.log (1 - 1 / (Real.exp u * ((1 + m * u * t) * X)) ^ 2) -
        Real.log (1 - 1 / ((1 + m * u * t) * X) ^ 2)) * fm m t := by
  have hδ : 0 ≤ (m : ℝ) * u := by positivity
  have hint (A : ℝ) (hA : 2 ≤ A) : IntervalIntegrable (fun t : ℝ =>
      (Real.log (2 * π) + (1 / 2) *
        Real.log (1 - 1 / (A * (1 + m * u * t)) ^ 2)) * fm m t)
      MeasureTheory.volume 0 1 := by
    have hZ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 2 ≤ A * (1 + m * u * t) := by
      have hp : 0 ≤ (m : ℝ) * u * t := mul_nonneg hδ ht.1
      nlinarith
    have hZ0 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < A * (1 + m * u * t) := by
      linarith [hZ t ht]
    have harg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        0 < 1 - 1 / (A * (1 + m * u * t)) ^ 2 := by
      have hz := hZ t ht
      have hsq : 1 < (A * (1 + m * u * t)) ^ 2 := by nlinarith
      have hd := (div_lt_one (by positivity : 0 < (A * (1 + m * u * t)) ^ 2)).mpr hsq
      linarith
    have hc : ContinuousOn (fun t : ℝ => Real.log (1 - 1 / (A * (1 + m * u * t)) ^ 2))
        (Set.Icc 0 1) := by
      apply ContinuousOn.log
      · apply ContinuousOn.sub continuousOn_const
        exact ContinuousOn.div continuousOn_const (by fun_prop)
          (fun t ht => pow_ne_zero _ (hZ0 t ht).ne')
      · intro t ht
        exact (harg t ht).ne'
    exact ((continuousOn_const.add (hc.const_mul (1 / 2 : ℝ))).mul
      (continuous_fm m).continuousOn).intervalIntegrable_of_Icc zero_le_one
  have hX2 : 2 ≤ X := by linarith
  have hXE : 2 ≤ X * Real.exp u := by
    have he := Real.one_le_exp hu.le
    nlinarith
  rw [← intervalIntegral.integral_sub (hint (X * Real.exp u) hXE) (hint X hX2)]
  apply intervalIntegral.integral_congr
  intro t _
  have hup : X * Real.exp u * (1 + m * u * t) =
      Real.exp u * ((1 + m * u * t) * X) := by ring
  have hbot : X * (1 + m * u * t) = (1 + m * u * t) * X := by ring
  dsimp only
  rw [hup, hbot]
  ring

end LeanLab.RamareSaouter2003.Decomp359d

#print axioms LeanLab.RamareSaouter2003.Decomp359d.log_integral_difference
