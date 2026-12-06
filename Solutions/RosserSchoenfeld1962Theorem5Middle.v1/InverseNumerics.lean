/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

open Real Finset Filter
open scoped Topology

namespace ZeroInverseSquare

lemma log_lower {x : ℝ} (hx : 1 ≤ x) : 2 * (x - 1) / (x + 1) ≤ log x := by
  let z := (x - 1) / (x + 1)
  have hz0 : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have hz1 : z < 1 := by dsimp [z]; apply (div_lt_one (by linarith)).mpr; linarith
  have heq : (1 + z) / (1 - z) = x := by dsimp [z]; field_simp; ring
  have h := sum_range_le_log_div hz0 hz1 1
  rw [heq] at h
  norm_num at h
  dsimp [z] at h
  rw [mul_div_assoc]
  linarith

noncomputable def gammaUpper (n : ℕ) : ℝ :=
  harmonic (n + 1) - log (n + 1 : ℕ) - 1 / (2 * ((n + 2 : ℕ) : ℝ))

lemma gammaUpper_antitone : Antitone gammaUpper := by
  apply antitone_nat_of_succ_le
  intro n
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hn2 : (0 : ℝ) < n + 2 := by positivity
  have hn3 : (0 : ℝ) < n + 3 := by positivity
  have hq : 1 ≤ ((n : ℝ) + 2) / (n + 1) := (le_div_iff₀ hn).mpr (by linarith)
  have hlog := log_lower hq
  rw [log_div hn2.ne' hn.ne'] at hlog
  have he : 2 * (((n : ℝ) + 2) / (n + 1) - 1) /
      (((n : ℝ) + 2) / (n + 1) + 1) = 2 / (2 * n + 3) := by
    field_simp
    ring
  rw [he] at hlog
  have hstep : 1 / ((n : ℝ) + 2) + 1 / (2 * (n + 2)) - 1 / (2 * (n + 3)) ≤
      2 / (2 * n + 3) := by
    have heq : 2 / (2 * (n : ℝ) + 3) -
        (1 / (n + 2) + 1 / (2 * (n + 2)) - 1 / (2 * (n + 3))) =
        3 / (2 * (n + 2) * (n + 3) * (2 * n + 3)) := by
      field_simp
      ring
    have : 0 ≤ 3 / (2 * ((n : ℝ) + 2) * (n + 3) * (2 * n + 3)) := by positivity
    linarith
  simp only [gammaUpper, harmonic_succ, Rat.cast_add, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat]
  push_cast
  rw [show (n : ℝ) + 1 + 1 = n + 2 by ring,
    show (n : ℝ) + 1 + 2 = n + 3 by ring]
  simp only [one_div] at hstep ⊢
  linarith

lemma gammaUpper_tendsto : Tendsto gammaUpper atTop (𝓝 eulerMascheroniConstant) := by
  unfold gammaUpper
  have hh := tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
  have hn : Tendsto (fun n : ℕ => (n + 2 : ℕ) : ℕ → ℝ) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hi : Tendsto (fun n : ℕ => (1 : ℝ) / (2 * ((n + 2 : ℕ) : ℝ))) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (hn.const_mul_atTop (by norm_num))
  simpa only [Function.comp_apply, sub_zero] using hh.sub hi

lemma gamma_upper_bound (n : ℕ) (hn : 1 ≤ n) :
    eulerMascheroniConstant ≤ harmonic n - log n - 1 / (2 * ((n + 1 : ℕ) : ℝ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact gammaUpper_antitone.le_of_tendsto gammaUpper_tendsto k

-- The scaled logarithm argument is the lower half of the already checked
-- ConstantLogBounds.lean proof; the existing file is preserved unchanged.
def logSeries {K : Type*} [Field K] (z : K) (m : ℕ) : K :=
  ∑ i ∈ range m, z ^ (2 * i + 1) / (2 * i + 1)

lemma log_lower_scaled (x : ℝ) (k m : ℕ) (L : ℝ) (hx : (2 : ℝ) ^ k ≤ x)
    (hL : L ≤ k * (6931471803 / 10000000000) +
      2 * logSeries ((x - 2 ^ k) / (x + 2 ^ k)) m) : L ≤ log x := by
  have hs : (0 : ℝ) < 2 ^ k := by positivity
  have hx0 : 0 < x := hs.trans_le hx
  let z := (x - 2 ^ k) / (x + 2 ^ k)
  have hz0 : 0 ≤ z := div_nonneg (sub_nonneg.mpr hx) (by positivity)
  have hz1 : z < 1 := by dsimp [z]; apply (div_lt_one (by positivity)).mpr; linarith
  have heq : (1 + z) / (1 - z) = x / 2 ^ k := by dsimp [z]; field_simp; ring
  have hlo := sum_range_le_log_div hz0 hz1 m
  rw [heq, log_div hx0.ne' hs.ne', log_pow] at hlo
  have h2lo := mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  change logSeries z m ≤ _ at hlo
  dsimp [z] at *
  linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
lemma euler_upper_numeric : eulerMascheroniConstant < (57726 : ℝ) / 100000 := by
  have hq : harmonic 100 ≤ (5187377518 : ℚ) / 1000000000 := by decide +kernel
  have hh := (Rat.cast_le (K := ℝ)).mpr hq
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hh
  have hl := log_lower_scaled 100 6 7 (460517018 / 100000000)
    (by norm_num) (by norm_num [logSeries, sum_range_succ])
  have hg := gamma_upper_bound 100 (by norm_num)
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd] at hg
  linarith

lemma log_four_pi_lower : (253102 : ℝ) / 100000 < log (4 * Real.pi) := by
  have hl := log_lower_scaled (4 * 3.141592) 3 7 (253102 / 100000)
    (by norm_num) (by norm_num [logSeries, sum_range_succ])
  exact hl.trans_lt (log_lt_log (by norm_num) (by linarith [pi_gt_d6]))

lemma mass_constant_upper : 2 + eulerMascheroniConstant - log (4 * Real.pi) < (4624 : ℝ) / 100000 := by
  linarith [euler_upper_numeric, log_four_pi_lower]

end ZeroInverseSquare
