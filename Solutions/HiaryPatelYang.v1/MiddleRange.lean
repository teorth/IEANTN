/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant, Wenzhuo Zhao
-/
import Hiary.ApproxFuncEq
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The middle range of the Hiary–Patel–Yang estimate

Adapted from Wenzhuo Zhao's `Solutions/Hiary2016.v1/Hiary/ZetaRange2.lean`.
With `N ≥ 25` we can absorb both errors in the saving from the first term of the sum.
The sharper constant then follows by concavity of `log` between 2 and 4.
-/

namespace HiaryPatelYang.v1

open Real

private lemma dirichlet_sum_le (t : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 / 2 : ℂ) - t * Complex.I)‖ ≤
      2 * √(N : ℝ) - 1 := by
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (√(n : ℝ))⁻¹ := by
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n hn => ?_)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        rw [Finset.mem_Icc] at hn
        exact_mod_cast (by omega : 0 < n)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        show (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I).re = -(1 / 2 : ℝ) by simp,
        Real.rpow_neg hn_pos.le, Real.sqrt_eq_rpow]
    _ ≤ 2 * √(N : ℝ) - 1 := by
      induction N, hN using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
        push_cast
        have hstep : (√((k : ℝ) + 1))⁻¹ ≤ 2 * (√((k : ℝ) + 1) - √(k : ℝ)) := by
          rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
          nlinarith [sq_nonneg (√((k : ℝ) + 1) - √(k : ℝ)),
            Real.sq_sqrt (Nat.cast_nonneg k), Real.sq_sqrt (by positivity : 0 ≤ (k : ℝ) + 1)]
        linarith

private lemma zeta_le_four_sqrt {t : ℝ} (ht : 4096 ≤ t) :
    let N := ⌊√(t / (2 * π))⌋₊
    ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤ 4 * √(N : ℝ) := by
  have ht0 : 0 < t := by linarith
  have hafe := Hiary.approx_func_eq_half_line (by linarith : 114 ≤ t)
  dsimp only at hafe
  intro N
  have hN : 25 ≤ N := by
    refine Nat.le_floor ?_
    rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
    norm_num
    linarith [Real.pi_lt_d4]
  have hN' : (25 : ℝ) ≤ N := by exact_mod_cast hN
  have hfirst : (if t ≤ 2 * π * ((N : ℝ) + 11 / 20) ^ 2 then (17 / 4 : ℝ) else 23 / 5) /
      √(N : ℝ) ≤ 1 := by
    have h : (5 : ℝ) ≤ √(N : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
    rw [div_le_iff₀ (by linarith : 0 < √(N : ℝ))]
    split_ifs <;> linarith
  have hsecond : (1 + Real.log ((N : ℝ) - 1)) / (π * √((N : ℝ) + 1)) ≤ 1 := by
    have hx : 0 < (N : ℝ) - 1 := by linarith
    have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
    rw [Real.log_sqrt hx.le] at hlog
    rw [div_le_iff₀ (by positivity)]
    have hpi := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (Real.sqrt_nonneg ((N : ℝ) + 1))
    linarith [Real.sqrt_nonneg ((N : ℝ) + 1),
      Real.sqrt_le_sqrt (by linarith : (N : ℝ) - 1 ≤ (N : ℝ) + 1)]
  linarith only [hafe, dirichlet_sum_le t (by omega : 1 ≤ N), hfirst, hsecond]

private lemma linear_le_log {u : ℝ} (hlo : 2 ≤ u) (hhi : u ≤ 4) :
    (4 / 1.583 : ℝ) * u ≤ 7.416 * Real.log u := by
  have hc := strictConcaveOn_log_Ioi.concaveOn.2
    (show (0 : ℝ) < 2 by norm_num) (show (0 : ℝ) < 4 by norm_num)
    (show 0 ≤ (4 - u) / 2 by linarith) (show 0 ≤ (u - 2) / 2 by linarith) (by ring)
  simp only [smul_eq_mul] at hc
  rw [show (4 - u) / 2 * 2 + (u - 2) / 2 * 4 = u by ring,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hc
  push_cast at hc
  have hchord : u * Real.log 2 / 2 ≤ Real.log u := by linarith
  linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by linarith : 0 ≤ u)]

/-- The `0.618` bound on the closed interval `[2^12, 4^12]`. -/
theorem zeta_bound_middle {t : ℝ} (ht1 : 4096 ≤ t) (ht2 : t ≤ 16777216) :
    ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤ 0.618 * t ^ ((1 : ℝ) / 6) * Real.log t := by
  have ht0 : 0 < t := by linarith
  let N := ⌊√(t / (2 * π))⌋₊
  have hN_sq : (N : ℝ) ^ 2 ≤ t / (2 * π) := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg N) (Nat.floor_le (Real.sqrt_nonneg _)) 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  let u := t ^ ((1 : ℝ) / 12)
  have hu12 : u ^ 12 = t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
  have hu2 : u ^ 2 = t ^ ((1 : ℝ) / 6) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
  have hu_lo : 2 ≤ u :=
    le_of_pow_le_pow_left₀ (by norm_num : 12 ≠ 0) (Real.rpow_nonneg ht0.le _)
      (by rw [hu12]; norm_num; exact ht1)
  have hu_hi : u ≤ 4 :=
    le_of_pow_le_pow_left₀ (by norm_num : 12 ≠ 0) (by norm_num)
      (by rw [hu12]; norm_num; exact ht2)
  have hsqrt_le : √(N : ℝ) ≤ u ^ 3 / 1.583 := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
    rw [show (√(N : ℝ)) ^ 4 = ((√(N : ℝ)) ^ 2) ^ 2 by ring, Real.sq_sqrt (Nat.cast_nonneg N)]
    calc (N : ℝ) ^ 2 ≤ t / (2 * π) := hN_sq
      _ ≤ t / (1.583 : ℝ) ^ 4 :=
        div_le_div_of_nonneg_left ht0.le (by positivity) (by norm_num; linarith [Real.pi_gt_d4])
      _ = (u ^ 3 / 1.583) ^ 4 := by rw [← hu12]; ring
  have hlogt : Real.log t = 12 * Real.log u := by rw [← hu12, Real.log_pow]; push_cast; rfl
  calc ‖riemannZeta (1 / 2 + t * Complex.I)‖
      ≤ 4 * √(N : ℝ) := zeta_le_four_sqrt ht1
    _ ≤ 4 * (u ^ 3 / 1.583) := by linarith
    _ = u ^ 2 * ((4 / 1.583 : ℝ) * u) := by ring
    _ ≤ u ^ 2 * (7.416 * Real.log u) :=
      mul_le_mul_of_nonneg_left (linear_le_log hu_lo hu_hi) (sq_nonneg u)
    _ = 0.618 * t ^ ((1 : ℝ) / 6) * Real.log t := by rw [← hu2, hlogt]; ring

end HiaryPatelYang.v1
