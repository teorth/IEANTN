/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import LogBounds
import IEANTN.Nodes.Buthe.v4.Conclusions

/-! # The middle range of (5.6*) -/

namespace Schoenfeld1976.v3

open Real Chebyshev LogBounds

/-- A tangent bound at `√1300000` controls `log x / √x` from above. -/
private theorem ratio {x : ℝ} (hx : 1300000 ≤ x) :
    1.94 * log x < 0.0239922 * √x := by
  have h0 : 0 < x := by linarith
  have hn : log 1300000 ≤ 14.08 := by
    have h := log_le_logUbScaled (k := 20) (n := 1300000) (by decide)
    have hc : logUbScaled 20 1300000 ≤ 14080000 := by decide +kernel
    norm_num [SCALE] at h
    have hc' : (logUbScaled 20 1300000 : ℝ) ≤ 14080000 := by exact_mod_cast hc
    linarith
  have hbase : (1140 : ℝ) ≤ √1300000 := by
    rw [le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have h := Real.log_le_sub_one_of_pos (show 0 < √x / √1300000 by positivity)
  rw [log_div (by positivity) (by positivity), log_sqrt h0.le, log_sqrt (by norm_num)] at h
  have h1 := div_le_div_of_nonneg_left (sqrt_nonneg x) (by norm_num : (0 : ℝ) < 1140) hbase
  linarith [hbase.trans (sqrt_le_sqrt hx)]

theorem middle (buthe : Buthe.v4.theorem_2_theta) {x : ℝ}
    (hx : 1300000 ≤ x) (hu : x < exp 22) :
    x - theta x < 0.0239922 * x / log x := by
  have hub : x ≤ 10 ^ (19 : ℕ) := by
    have he : exp 1 ≤ 3 := by linarith [exp_one_lt_d9]
    have he' := pow_le_pow_left₀ (exp_pos 1).le he 22
    rw [← exp_nat_mul] at he'
    norm_num at he'
    linarith
  refine (buthe x (by linarith) hub).trans_lt ?_
  have hx0 : 0 < x := by linarith
  rw [lt_div_iff₀ (log_pos (by linarith))]
  have h := mul_lt_mul_of_pos_right (ratio hx) (sqrt_pos.mpr hx0)
  rw [mul_assoc 0.0239922, mul_self_sqrt hx0.le] at h
  linarith

end Schoenfeld1976.v3
