/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Interval
import PartialRH
import IEANTN.Nodes.Buthe2016.v1.Conclusions

/-!
# The jump at 97 and the failure of (7.1)

On `[96.9, 97)` the right-hand side is at most `1.8` while `li x - π* x` exceeds `1.9`.
We need only the integer certificate at 96 and one additional quadrature step. This
counterexample on a whole interval rules out *every* smaller starting point for a ray.
-/

namespace Buthe2016Repair.v1

open IEANTN Real ButheNumericsRiemannPi.v1.Dev

private theorem log97 : log 97 ≤ 4.58 := by
  have h := (logRat_spec (a := 97) (b := 1) (by decide) (by decide) (by decide)).2
  rw [show (logRat 97 1).2 = 4574711027 by decide +kernel] at h
  norm_num [SCALE] at h
  linarith

theorem discrepancy {x : ℝ} (hx : 96.9 ≤ x) (hu : x < 97) :
    1.9 < li x - riemannPrimeCounting x := by
  obtain ⟨_, _, hli, _, _, _, hp, _⟩ := st96_valid rfl
  have hmid := midpoint_le_integral (a := 96) (b := 96.9) (by norm_num) (by norm_num)
    ((log_le_log (by norm_num) (by norm_num : ((96 : ℝ) + 96.9) / 2 ≤ 97)).trans log97)
  rw [← li_sub_li (by norm_num) (by norm_num)] at hmid
  rw [riemannPrimeCounting_eq_of_floor (n := 96) (by norm_num; linarith) (by norm_num; exact hu),
    pistarScaled_spec (by decide), ← hp]
  norm_num [st96, LCM11, SCALE] at hli ⊢
  linarith only [hli, hmid, li_mono (by norm_num) hx]

private theorem rhs_bound {x : ℝ} (hx : 96.9 ≤ x) (hu : x < 97) :
    √x * log x / (8 * π) ≤ 1.8 := by
  have hs : √x ≤ 9.85 := sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hl := (log_le_log (by linarith) hu.le).trans log97
  rw [div_le_iff₀ (by positivity)]
  exact (mul_le_mul hs hl (log_nonneg (by linarith)) (by norm_num)).trans
    (by linarith [Real.pi_gt_d2])

/-- At the right endpoint of the bracket for the crossing, `li` has pulled too far ahead. -/
theorem ivt_right : √(96.9) * log 96.9 / (8 * π) < li 96.9 - riemannPrimeCounting 96 := by
  have he : riemannPrimeCounting 96.9 = riemannPrimeCounting 96 :=
    riemannPrimeCounting_eq_of_floor (n := 96) (by norm_num) (by norm_num) |>.trans
      (riemannPrimeCounting_eq_of_floor (n := 96) (by norm_num) (by norm_num)).symm
  rw [← he]
  exact (rhs_bound le_rfl (by norm_num)).trans_lt
    ((show (1.8 : ℝ) < 1.9 by norm_num).trans (discrepancy le_rfl (by norm_num)))

/-- The estimate fails throughout a left neighborhood of 97 within Büthe's range. -/
theorem failure (x : ℝ) (hx : 96.9 ≤ x) (hu : x < 97) :
    Buthe2016.v1.withinRange 1000 x ∧
    √x * log x / (8 * π) < |riemannPrimeCounting x - li x| := by
  have hl : 1 ≤ log x := by
    have h := (st96_valid rfl).1
    norm_num [st96, SCALE] at h
    exact le_trans (by linarith : (1 : ℝ) ≤ log 96) (log_le_log (by norm_num) (by linarith))
  constructor
  · have hs : √(x / log x) ≤ 10 := by
      refine sqrt_le_iff.mpr ⟨by norm_num, (div_le_self (by linarith) hl).trans ?_⟩
      linarith
    unfold Buthe2016.v1.withinRange
    linarith
  · rw [abs_sub_comm]
    exact (rhs_bound hx hu).trans_lt ((show (1.8 : ℝ) < 1.9 by norm_num).trans
      ((discrepancy hx hu).trans_le (le_abs_self _)))

/-- No smaller real threshold works, even if its endpoint is excluded. -/
theorem sharp (a : ℝ) (ha : a < 97) :
    ∃ x : ℝ, a < x ∧ x < 97 ∧ Buthe2016.v1.withinRange 1000 x ∧
      √x * log x / (8 * π) < |riemannPrimeCounting x - li x| := by
  obtain ⟨x, hx, hu⟩ := exists_between (max_lt ha (by norm_num : (96.9 : ℝ) < 97))
  exact ⟨x, (le_max_left _ _).trans_lt hx, hu, failure x ((le_max_right _ _).trans hx.le) hu⟩

/-- Refute (7.1) as stated at `x = 96.9`, using only the first located block of zeroes. -/
theorem refuted (h : ZetaZeroLocations.v1.located_0_1000) :
    ¬ Buthe2016.v1.theorem_2_li_minus_riemann_pi := by
  obtain ⟨hr, hf⟩ := failure 96.9 le_rfl (by norm_num)
  exact fun hB ↦ hf.not_ge (hB 1000 (partialRH h) 96.9 (by norm_num) hr)

end Buthe2016Repair.v1
