/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenzhuo Zhao
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import IEANTN.Nodes.Buthe.v1.Conclusions
import IEANTN.Nodes.PlattTrudgian2021.v1.Conclusions
import Table8Tail

/-!
# Global Upper Bounds on `θ(y)` for `BKLNW.v2`

Combines:
- `Buthe.v1.theorem_2_theta_lower` on `(0, 10^19]`,
- `BKLNWNumerics.v1.table8_psi_bound` (rows `b = 40..24000`, monotone `ε ≤ 1.93378e-8`) on `(10^19, exp 25000]`,
- `PlattTrudgian2021.v1.theorem_1_numerical` (row `X = 2000`, `ε₀ = 8.35e-10`, valid for `y ≥ exp 2000`) on `(exp 25000, ∞)`

to obtain both `θ(y) < y` on `(0, 10^19]` and `θ(y) ≤ (1 + 1.93378e-8) * y` for all `y > 0`.
-/

namespace BKLNW.v2.Solution

open IEANTN

theorem theta_lt_self_of_le_1e19
    (hbuthe : Buthe.v1.theorem_2_theta_lower)
    {y : ℝ} (hy0 : 0 < y) (hy19 : y ≤ (10 : ℝ) ^ (19 : ℕ)) :
    Chebyshev.theta y < y := by
  by_cases hy1 : y < 1
  · rw [Chebyshev.theta_eq_zero_of_lt_two (by linarith)]
    exact hy0
  · have h := hbuthe y (le_of_not_gt hy1) hy19
    have hsq : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
    linarith

private lemma exp_40_le_ten_pow_19 : Real.exp 40 ≤ (10 : ℝ) ^ (19 : ℕ) := by
  have he : Real.exp 1 ≤ 2.8 := by linarith [Real.exp_one_lt_d9]
  calc Real.exp 40
      = Real.exp (40 * 1) := by norm_num
    _ = Real.exp 1 ^ 40 := Real.exp_nat_mul 1 40
    _ ≤ (2.8 : ℝ) ^ 40 := pow_le_pow_left₀ (Real.exp_pos 1).le he 40
    _ ≤ (10 : ℝ) ^ (19 : ℕ) := by norm_num

private lemma mem_pt_table1_2000 :
    ((2000 : ℝ), 411.4, 1.52, 1.89, 8.35e-10) ∈ PlattTrudgian2021.v1.table1 := by
  simp [PlattTrudgian2021.v1.table1]

theorem theta_le_one_add_alpha
    (hbuthe : Buthe.v1.theorem_2_theta_lower)
    (htable8 : BKLNWNumerics.v1.table8_psi_bound)
    (hpt : PlattTrudgian2021.v1.theorem_1_numerical)
    {y : ℝ} (hy0 : 0 < y) :
    Chebyshev.theta y ≤ (1 + 1.93378e-8) * y := by
  by_cases hy19 : y ≤ (10 : ℝ) ^ (19 : ℕ)
  · have hlt := theta_lt_self_of_le_1e19 hbuthe hy0 hy19
    nlinarith
  · have hy19' : (10 : ℝ) ^ (19 : ℕ) < y := not_le.mp hy19
    by_cases hy25 : y ≤ Real.exp 25000
    · have h40 : Real.exp 40 ≤ y := exp_40_le_ten_pow_19.trans hy19'.le
      have hpsi := psi_bound_from_table8_40 htable8 y h40 hy25
      have hth := Chebyshev.theta_le_psi y
      have habs := le_abs_self (Chebyshev.psi y - y)
      linarith
    · have hy25' : Real.exp 25000 < y := not_le.mp hy25
      have hnum := hpt 2000 411.4 1.52 1.89 8.35e-10 mem_pt_table1_2000
      have hy2000 : Real.exp 2000 ≤ y :=
        (Real.exp_le_exp.mpr (by norm_num : (2000 : ℝ) ≤ 25000)).trans hy25'.le
      have hE : |Chebyshev.psi y - y| / y ≤ 8.35e-10 := hnum y hy2000
      have hpsi : |Chebyshev.psi y - y| ≤ 8.35e-10 * y := (div_le_iff₀ hy0).mp hE
      have hth := Chebyshev.theta_le_psi y
      have habs := le_abs_self (Chebyshev.psi y - y)
      nlinarith

end BKLNW.v2.Solution
