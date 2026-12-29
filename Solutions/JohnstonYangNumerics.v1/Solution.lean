/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.JohnstonYang.v1.Conclusions
import IEANTN.Nodes.JohnstonYangNumerics.v1.Conclusions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Solution: `JohnstonYangNumerics.v1`

Put `u = √(log x)`. A tangent inequality bounds the logarithm of each classical
estimate by its value at `max (√X) (2B/C)`. Check this value against the numerical
column in logarithmic form so that even the smallest decimal needs no large powers.
-/

open Real IEANTN

namespace JohnstonYangNumerics.v1

/-- A dyadic shift `n - d` leaves a factor `(1+t)/(1-t)` with `0 ≤ t ≤ 1/3`.
Use eleven terms for its logarithm and round both occurrences of log 2 outwards. -/
private lemma logUpper {y L : ℝ} (n d : ℕ) (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1)
    (he : y * 2 ^ d = (1 + t) / (1 - t) * 2 ^ n)
    (hb : 2 * ((∑ i ∈ Finset.range 11, t ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) +
      t ^ 23 / (1 - t ^ 2)) + n * 0.6931471808 - d * 0.6931471803 ≤ L) :
    log y ≤ L := by
  have hp : 0 < (1 + t) / (1 - t) := div_pos (by positivity) (sub_pos.mpr ht')
  have hy : y ≠ 0 := fun h => by simp [h, hp.ne'] at he
  have h := congrArg log he
  rw [log_mul hy (by positivity), log_mul hp.ne' (by positivity), log_pow, log_pow] at h
  linarith only [h, hb, log_div_le_sum_range_add ht ht' 11,
    mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) d)]

private lemma logTen : log 10 ≤ 2.302585094 := by
  apply logUpper 3 0 (1/9) <;> norm_num [Finset.sum_range_succ]

/-- At `v = 2B/C` the tangent is horizontal. At a larger left endpoint `v ≤ u`,
the slope is nonpositive, so the same upper bound holds. -/
private lemma tangent {B C u v : ℝ} (hB : 0 < B) (hu : 0 < u) (hv : 0 < v)
    (h : 2 * B = C * v ∨ (2 * B ≤ C * v ∧ v ≤ u)) :
    2 * B * log u - C * u ≤ 2 * B * log v - C * v := by
  have ht := log_le_sub_one_of_pos (div_pos hu hv)
  rw [log_div hu.ne' hv.ne', le_sub_iff_add_le, le_div_iff₀ hv] at ht
  apply le_of_mul_le_mul_right _ hv
  have h' : (2 * B - C * v) * (u - v) ≤ 0 := by
    rcases h with h | ⟨h, huv⟩
    · rw [h, sub_self, zero_mul]
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr huv)
  linarith only [h', mul_le_mul_of_nonneg_left ht hB.le]

private lemma atPeak {X A B C ε v : ℝ} (hX : 0 < X) (hA : 0 < A) (hB : 0 < B)
    (hε : 0 < ε) (hv : 0 < v) (hp : 2 * B = C * v ∨ (2 * B ≤ C * v ∧ v ≤ √X))
    (hc : log A + 2 * B * log v - C * v ≤ log ε) :
    HasNumericalBound (admissibleBound A B C 1) ε (exp X) := by
  intro x hx
  have hx' : X ≤ log x := by
    simpa only [log_exp] using log_le_log (exp_pos X) hx
  have hl := hX.trans_le hx'
  have ht := tangent hB (sqrt_pos.2 hl) hv (hp.imp_right fun h =>
    ⟨h.1, h.2.trans (sqrt_le_sqrt hx')⟩)
  rw [log_sqrt hl.le] at ht
  rw [admissibleBound, div_one, ← sqrt_eq_rpow, rpow_def_of_pos hl]
  apply (log_le_log_iff (by positivity) hε).mp
  rw [log_mul (by positivity) (by positivity), log_mul hA.ne' (by positivity), log_exp, log_exp]
  linarith only [hc, ht]

/-- Split off the two mantissa digits before applying `log_pow`. In particular, there
is no need to normalize a denominator such as `10 ^ 47337`. -/
private lemma decimal (m k : ℕ) : (OfScientific.ofScientific m true (k + 2) : ℝ) =
    (m / 100 : ℝ) / 10 ^ k := by
  rw [NNRatCast.ofScientific_eq_ite, ite_eq_left rfl, NNRat.cast_divNat, Nat.cast_pow, pow_add]
  norm_num
  ring

/-- For every row after the first, certify the location and value of the maximum using
only a lower bound `s` for `√X` and upper bounds `a, b` for the two logarithms. -/
private lemma endpoint {X A B C : ℝ} (m k : ℕ) (s a b : ℝ)
    (ha : log (A / (m / 100 : ℝ)) ≤ a) (hb : log X ≤ b)
    (hX : 0 < X) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hm : 0 < (m / 100 : ℝ))
    (hs : s ^ 2 ≤ X) (hp : 2 * B ≤ C * s)
    (hc : a + B * b + k * 2.302585094 < C * s) :
    HasNumericalBound (admissibleBound A B C 1)
      (OfScientific.ofScientific m true (k + 2)) (exp X) := by
  rw [decimal]
  have hcs := mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le hs) hC.le
  apply atPeak hX hA hB (by positivity) (sqrt_pos.2 hX) (.inr ⟨hp.trans hcs, le_rfl⟩)
  rw [log_div hA.ne' hm.ne'] at ha
  rw [log_sqrt hX.le, log_div hm.ne' (by positivity), log_pow]
  linarith only [ha, mul_le_mul_of_nonneg_left hb hB.le, hc, hcs,
    mul_le_mul_of_nonneg_left logTen (Nat.cast_nonneg (α := ℝ) k)]

private lemma first :
    HasNumericalBound (admissibleBound 9.39 1.515 0.8274 1) 23.17 (exp (log 2)) := by
  have ha : log (9.39 / 23.17) ≤ -0.903213 := by
    apply logUpper 0 2 (1439/6073) <;> norm_num [Finset.sum_range_succ]
  have hv : log (3.03 / 0.8274) ≤ 1.298030 := by
    apply logUpper 1 0 (573/1952) <;> norm_num [Finset.sum_range_succ]
  rw [log_div (by norm_num) (by norm_num)] at ha
  apply atPeak (v := 3.03 / 0.8274) (log_pos (by norm_num)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (.inl (by norm_num))
  linarith only [ha, hv]

private def Checked (r : ℝ × ℝ × ℝ × ℝ × ℝ) : Prop :=
  let (X, A, B, C, ε) := r
  HasNumericalBound (admissibleBound A B C 1) ε (exp X)

-- Each endpoint certificate lists the mantissa as an integer, its decimal exponent,
-- a lower bound for √X, and the two logarithm bounds. All are checked over ℝ.
set_option maxHeartbeats 4000000 in
private lemma checkTable (r) (h : r ∈ JohnstonYang.v1.table1) : Checked r := by
  simp only [JohnstonYang.v1.table1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · exact first
  · apply endpoint 314 14 54.772255 1.037324 8.006368
    · apply logUpper 1 0 (129/757) <;> norm_num [Finset.sum_range_succ]
    · apply logUpper 11 0 (119/631) <;> norm_num [Finset.sum_range_succ]
    all_goals norm_num
  · apply endpoint 343 17 63.245553 0.865458 8.29405
    · apply logUpper 1 0 (129/1501) <;> norm_num [Finset.sum_range_succ]
    · apply logUpper 11 0 (61/189) <;> norm_num [Finset.sum_range_succ]
    all_goals norm_num
  · apply endpoint 814 20 70.710678 (-0.062084) 8.517194
    · apply logUpper 0 1 (179/586) <;> norm_num [Finset.sum_range_succ]
    · apply logUpper 12 0 (113/1137) <;> norm_num [Finset.sum_range_succ]
    all_goals norm_num
  · apply endpoint 335 22 77.459666 0.767895 8.699515
    · apply logUpper 1 0 (13/348) <;> norm_num [Finset.sum_range_succ]
    · apply logUpper 12 0 (119/631) <;> norm_num [Finset.sum_range_succ]
    all_goals norm_num
  · apply endpoint 214 24 83.666002 1.183675 8.853666
    · apply logUpper 1 0 (271/1127) <;> norm_num [Finset.sum_range_succ]
    · apply logUpper 12 0 (363/1387) <;> norm_num [Finset.sum_range_succ]
    all_goals norm_num
  · apply endpoint 189 26 89.442719 1.277401 8.987197
    · apply logUpper 1 0 (25/88) <;> norm_num [Finset.sum_range_succ]
    · apply logUpper 12 0 (61/189) <;> norm_num [Finset.sum_range_succ]
    all_goals norm_num
  · apply endpoint 222 28 94.868329 1.086528 9.10498
    · apply logUpper 1 0 (107/551) <;> norm_num [Finset.sum_range_succ]
    · apply logUpper 13 0 (101/2149) <;> norm_num [Finset.sum_range_succ]
    all_goals norm_num
  · apply endpoint 327 30 100 0.720299 9.210341
    · apply logUpper 1 0 (3/221) <;> norm_num [Finset.sum_range_succ]
    · apply logUpper 13 0 (113/1137) <;> norm_num [Finset.sum_range_succ]
    all_goals norm_num
  · apply endpoint 912 111 316.227766 0.930661 11.512926
    · apply logUpper 1 0 (163/1379) <;> norm_num [Finset.sum_range_succ]
    · apply logUpper 16 0 (1077/5173) <;> norm_num [Finset.sum_range_succ]
    all_goals norm_num
  · apply endpoint 312 438 1000 2.514642 13.815511
    · apply logUpper 3 0 (1361/6353) <;> norm_num [Finset.sum_range_succ]
    · apply logUpper 19 0 (7433/23817) <;> norm_num [Finset.sum_range_succ]
    all_goals norm_num
  · apply endpoint 662 1459 3162.27766 1.868777 16.118096
    · apply logUpper 2 0 (821/3469) <;> norm_num [Finset.sum_range_succ]
    · apply logUpper 23 0 (12589/143661) <;> norm_num [Finset.sum_range_succ]
    all_goals norm_num
  · apply endpoint 218 4694 10000 3.01414 18.420681
    · apply logUpper 4 0 (953/7929) <;> norm_num [Finset.sum_range_succ]
    · apply logUpper 26 0 (128481/652769) <;> norm_num [Finset.sum_range_succ]
    all_goals norm_num
  · apply endpoint 586 14936 31622.776601 2.037847 20.723266
    · apply logUpper 2 0 (2153/6841) <;> norm_num [Finset.sum_range_succ]
    · apply logUpper 29 0 (904549/3001701) <;> norm_num [Finset.sum_range_succ]
    all_goals norm_num
  · apply endpoint 345 47335 100000 2.572059 23.025851
    · apply logUpper 3 0 (1757/7277) <;> norm_num [Finset.sum_range_succ]
    · apply logUpper 33 0 (1377017/18154233) <;> norm_num [Finset.sum_range_succ]
    all_goals norm_num

end JohnstonYangNumerics.v1

theorem JohnstonYangNumerics.v1.challenge_theorem_1_1_table_numerical
    (johnstonyang_v1_theorem_1_1_table_classical : JohnstonYang.v1.theorem_1_1_table_classical) :
    JohnstonYangNumerics.v1.theorem_1_1_table_numerical := by
  intro X A B C ε hr x hx
  exact (johnstonyang_v1_theorem_1_1_table_classical X A B C ε hr x hx).trans
    (JohnstonYangNumerics.v1.checkTable _ hr x hx)
