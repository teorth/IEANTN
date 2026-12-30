/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.MT.v3.Conclusions
import IEANTN.Nodes.Trudgian2016.v1.Conclusions
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bridge: `MT.v3.corollary_1` → `Trudgian2016.v1.theorem_1_theta`

Mossinghoff and Trudgian's Corollary 1 gives the same bound for `Eθ` as Trudgian's Theorem 1
with `R = 6.315` instead of `6.455`. For `x ≥ 149` both values of `t = √(log x / R)` lie to
the right of the maximum of `√t exp(−t)`, so increasing `R` weakens the bound.
-/

namespace IEANTN.Bridges.Trudgian2016

open Real

private lemma sqrt_mul_exp_neg_antitone :
    AntitoneOn (fun t : ℝ ↦ √t * exp (-t)) (Set.Ici (1 / 2)) := by
  intro a ha b _ hab
  have ha' : 1 / 2 ≤ a := ha
  have ha₀ : 0 ≤ a := by linarith
  -- Squaring reduces the comparison to b ≤ a exp(2(b - a)).
  have h : √b ≤ √a * exp (b - a) := by
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt ha₀, sq, ← exp_add]
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (b - a + (b - a))) ha₀]
  calc
    √b * exp (-b) ≤ √a * exp (b - a) * exp (-b) :=
      mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ = √a * exp (-a) := by rw [mul_assoc, ← exp_add, show b - a + -b = -a by ring]

/-- Relax `R` from `6.315` to `6.455` without changing the threshold `149`. -/
theorem theorem_1_theta_of_mt (h : MT.v3.corollary_1) : Trudgian2016.v1.theorem_1_theta := by
  intro x hx
  have hlog : 2 ≤ log x := by
    rw [le_log_iff_exp_le (by linarith), show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    exact le_trans (by nlinarith [exp_one_lt_three, exp_pos 1] : exp 1 * exp 1 ≤ 149) hx
  have ht : 1 / 2 ≤ √(log x / (1291 / 200)) := by
    apply le_sqrt_of_sq_le
    linarith
  have hle : log x / (1291 / 200) ≤ log x / (1263 / 200) := by linarith
  have hquarter (u : ℝ) (hu : 0 ≤ u) : u ^ (1 / 4 : ℝ) = √(√u) := by
    rw [sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul hu]
    norm_num
  refine (h x hx).trans ?_
  have hpos : 0 ≤ log x := by linarith
  simp (disch := positivity) only [admissibleBound, hquarter, ← sqrt_eq_rpow, neg_mul, one_mul,
    mul_assoc]
  have hmono := sqrt_le_sqrt hle
  exact mul_le_mul_of_nonneg_left (sqrt_mul_exp_neg_antitone ht (ht.trans hmono) hmono)
    (sqrt_nonneg _)

end IEANTN.Bridges.Trudgian2016
