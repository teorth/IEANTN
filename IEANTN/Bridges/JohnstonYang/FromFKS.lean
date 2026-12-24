/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.FKS.v3.Conclusions
import IEANTN.Nodes.JohnstonYang.v1.Conclusions
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bridge: `FKS.v3.psi_bound_all_x` → `JohnstonYang.v1.theorem_1_1`

Fiori, Kadiri and Swidinsky's `Eψ x < 9.22022 L^{3/2} exp(−0.8476836 √L)` for `x > 2`, with
`L = log x`, implies Johnston and Yang's `Eψ x ≤ 9.39 L^{1.515} exp(−0.8274 √L)` for `x ≥ 2`.
The ratio of the right sides is `(9.39 / 9.22022) · L^{0.015} · exp(0.0202836 √L)`. The last factor
is at least `1`, and `L ≥ log 2 > 1/2` gives `L^{0.015} ≥ 1 + 0.015 log L ≥ 0.9896`, so the ratio
is at least `1.0078`.

At `x = 2` itself, which `FKS` leaves out, `ψ 2 = log 2`, so `Eψ 2 = 0.653`, and the right side is
at least `9.39 (log 2)² e^{−1} > 1.6`.

Not designated: `JohnstonYang.v1.theorem_1_1` stays on the paper. This bridge records that the
headline also follows from an independent and receipted result.
-/

namespace IEANTN.Bridges.JohnstonYang

open IEANTN Real

/-- `ψ 2 = log 2`. -/
lemma psi_two : Chebyshev.psi 2 = log 2 := by
  have h := Chebyshev.psi_eq_log_lcmUpto 2
  have hl : Nat.lcmUpto 2 = 2 := by decide
  rw [hl] at h
  exact_mod_cast h

/-- `FKS.v3.psi_bound_all_x` implies `JohnstonYang.v1.theorem_1_1`. -/
theorem bridge_fks_to_theorem_1_1 (h : FKS.v3.psi_bound_all_x) :
    JohnstonYang.v1.theorem_1_1 := by
  intro x hx
  simp only [admissibleBound, div_one]
  have hl2 := log_two_gt_d9
  have hl2' := log_two_lt_d9
  have hL2 : log 2 ≤ log x := log_le_log (by norm_num) hx
  have hL : 0 < log x := by linarith
  have hs0 : 0 ≤ log x ^ ((1 : ℝ) / 2) := rpow_nonneg hL.le _
  rcases hx.lt_or_eq with hx2 | rfl
  · have hf := h x hx2
    rw [sqrt_eq_rpow] at hf
    -- `L^{0.015} ≥ 1 + 0.015 log L ≥ 0.9896`
    have hlogL : -log 2 ≤ log (log x) := by
      have := log_le_log (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : (1 : ℝ) / 2 ≤ log x)
      rwa [one_div, log_inv] at this
    have hpow : (0.9896 : ℝ) ≤ log x ^ (0.015 : ℝ) := by
      rw [rpow_def_of_pos hL]
      have := add_one_le_exp (log (log x) * 0.015)
      nlinarith
    have hsplit : log x ^ (1.515 : ℝ) = log x ^ ((3 : ℝ) / 2) * log x ^ (0.015 : ℝ) := by
      rw [← rpow_add hL]; norm_num
    have hexp : exp (-0.8476836 * log x ^ ((1 : ℝ) / 2)) ≤
        exp (-0.8274 * log x ^ ((1 : ℝ) / 2)) :=
      exp_le_exp.mpr (by nlinarith)
    have hA : 0 ≤ log x ^ ((3 : ℝ) / 2) := rpow_nonneg hL.le _
    have hE := exp_pos (-0.8476836 * log x ^ ((1 : ℝ) / 2))
    rw [hsplit]
    have hP : 0 ≤ log x ^ ((3 : ℝ) / 2) * exp (-0.8476836 * log x ^ ((1 : ℝ) / 2)) :=
      mul_nonneg hA hE.le
    calc Eψ x ≤ 9.22022 * log x ^ ((3 : ℝ) / 2) * exp (-0.8476836 * log x ^ ((1 : ℝ) / 2)) :=
          hf.le
      _ ≤ 9.39 * (log x ^ ((3 : ℝ) / 2) * log x ^ (0.015 : ℝ)) *
            exp (-0.8476836 * log x ^ ((1 : ℝ) / 2)) := by nlinarith
      _ ≤ 9.39 * (log x ^ ((3 : ℝ) / 2) * log x ^ (0.015 : ℝ)) *
            exp (-0.8274 * log x ^ ((1 : ℝ) / 2)) := by
          gcongr
  · -- `x = 2`
    have hE : Eψ 2 ≤ 0.66 := by
      rw [Eψ, psi_two, abs_of_neg (by linarith)]
      linarith
    have hlt1 : log 2 < 1 := by linarith
    have hpow : (log 2) ^ (2 : ℝ) ≤ log 2 ^ (1.515 : ℝ) :=
      rpow_le_rpow_of_exponent_ge (by linarith) hlt1.le (by norm_num)
    rw [rpow_two] at hpow
    have hs1 : log 2 ^ ((1 : ℝ) / 2) ≤ 1 := rpow_le_one (by linarith) hlt1.le (by norm_num)
    have hexp : exp (-1) ≤ exp (-0.8274 * log 2 ^ ((1 : ℝ) / 2)) :=
      exp_le_exp.mpr (by nlinarith)
    have he : (0.3678 : ℝ) ≤ exp (-1) := by
      rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos 1)]
      linarith [exp_one_lt_d9]
    have hsq : (0.476 : ℝ) ≤ log 2 ^ 2 := by nlinarith
    calc Eψ 2 ≤ 9.39 * 0.476 * 0.3678 := by linarith
      _ ≤ 9.39 * log 2 ^ (1.515 : ℝ) * exp (-0.8274 * log 2 ^ ((1 : ℝ) / 2)) := by
          gcongr
          · linarith
          · linarith

end IEANTN.Bridges.JohnstonYang
