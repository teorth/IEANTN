/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Shultsev
-/
import IEANTN.Nodes.Ingham1940.v1.Conclusions
import IEANTN.Nodes.GuthMaynard2024.v1.Conclusions

/-!
# Bridge: `GuthMaynard2024.v1.zero_density_30_13` from Ingham (1940) and Guth–Maynard Theorem 1.2

Proves that Ingham's `(log T)^5` zero-density bound (`Ingham1940.v1.zero_density`) and
Guth–Maynard's `15(1 - σ)/(3 + 5σ)` zero-density bound (`GuthMaynard2024.v1.zero_density`)
together imply the uniform `30/13` zero-density bound (`GuthMaynard2024.v1.zero_density_30_13`):

* For `T ≥ 2` and `ε > 0`, `log(T^{ε/5}) ≤ T^{ε/5} - 1 ≤ T^{ε/5}` gives
  `(log T)^5 ≤ (5 / ε)^5 T^ε`, absorbing Ingham's logarithmic power into `T^ε`.
* For `σ ∈ [1/2, 7/10]`, `3(1 - σ)/(2 - σ) ≤ 30(1 - σ)/13`.
* For `σ ∈ (7/10, 1)`, `15(1 - σ)/(3 + 5σ) ≤ 30(1 - σ)/13`.
-/

namespace IEANTN.Bridges.GuthMaynard2024

/-- Elementary absorption `(Real.log T) ^ 5 ≤ (5 / ε) ^ 5 * T ^ ε` for all `T ≥ 1` and `ε > 0`. -/
private lemma log_pow_five_le_rpow {T ε : ℝ} (hT1 : 1 ≤ T) (hε : 0 < ε) :
    (Real.log T) ^ 5 ≤ (5 / ε) ^ 5 * T ^ ε := by
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hlog_le : Real.log T ≤ (5 / ε) * T ^ (ε / 5) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hT0 (ε / 5))
    rw [Real.log_rpow hT0] at h1
    have h2 : (ε / 5) * Real.log T ≤ T ^ (ε / 5) := by linarith
    have h5ε : 0 < 5 / ε := div_pos (by norm_num) hε
    calc
      Real.log T = (5 / ε) * ((ε / 5) * Real.log T) := by field_simp
      _ ≤ (5 / ε) * T ^ (ε / 5) := mul_le_mul_of_nonneg_left h2 (le_of_lt h5ε)
  calc
    (Real.log T) ^ 5 ≤ ((5 / ε) * T ^ (ε / 5)) ^ 5 := pow_le_pow_left₀ hlog_nn hlog_le 5
    _ = (5 / ε) ^ 5 * (T ^ (ε / 5)) ^ (5 : ℕ) := mul_pow _ _ 5
    _ = (5 / ε) ^ 5 * T ^ ε := by
      rw [← Real.rpow_natCast (T ^ (ε / 5)) 5, ← Real.rpow_mul (le_of_lt hT0)]
      norm_num

/-- Combining `Ingham1940.v1.zero_density` (`σ ≤ 7/10`) with `GuthMaynard2024.v1.zero_density`
(`σ > 7/10`) yields `GuthMaynard2024.v1.zero_density_30_13`. -/
theorem zero_density_30_13_of_ingham_and_guth_maynard
    (hIngham : Ingham1940.v1.zero_density)
    (hGM : GuthMaynard2024.v1.zero_density) :
    GuthMaynard2024.v1.zero_density_30_13 := by
  intro ε hε
  obtain ⟨CI, hCI, hI⟩ := hIngham
  obtain ⟨CG, hCG, hG⟩ := hGM ε hε
  let CI' : ℝ := CI * (5 / ε) ^ 5
  have hCI' : 0 < CI' := by positivity
  refine ⟨max CI' CG, lt_max_of_lt_left hCI', fun σ T hσ12 hσ1 hT2 ↦ ?_⟩
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  rcases le_or_gt σ (7 / 10) with hle | hgt
  · have hlog : (Real.log T) ^ 5 ≤ (5 / ε) ^ 5 * T ^ ε := log_pow_five_le_rpow hT1 hε
    have hexp : 3 * (1 - σ) / (2 - σ) + ε ≤ 30 * (1 - σ) / 13 + ε := by
      have hpos : (0 : ℝ) < 2 - σ := by linarith
      rw [add_le_add_iff_right, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 13)]
      nlinarith
    calc
      IEANTN.zetaN' σ T
          ≤ CI * T ^ (3 * (1 - σ) / (2 - σ)) * (Real.log T) ^ 5 := hI σ T hσ12 hσ1 hT2
      _ ≤ CI * T ^ (3 * (1 - σ) / (2 - σ)) * ((5 / ε) ^ 5 * T ^ ε) := by
          gcongr
      _ = CI' * (T ^ (3 * (1 - σ) / (2 - σ)) * T ^ ε) := by
          dsimp [CI']; ring
      _ = CI' * T ^ (3 * (1 - σ) / (2 - σ) + ε) := by
          rw [← Real.rpow_add hT0]
      _ ≤ max CI' CG * T ^ (30 * (1 - σ) / 13 + ε) :=
          mul_le_mul (le_max_left CI' CG) (Real.rpow_le_rpow_of_exponent_le hT1 hexp)
            (by positivity) (by positivity)
  · have hexp : 15 * (1 - σ) / (3 + 5 * σ) + ε ≤ 30 * (1 - σ) / 13 + ε := by
      have hpos : (0 : ℝ) < 3 + 5 * σ := by linarith
      rw [add_le_add_iff_right, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 13)]
      nlinarith
    exact (hG σ T hσ12 hσ1 hT2).trans
      (mul_le_mul (le_max_right CI' CG) (Real.rpow_le_rpow_of_exponent_le hT1 hexp)
        (by positivity) (by positivity))

end IEANTN.Bridges.GuthMaynard2024
