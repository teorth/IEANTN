/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.PrimeCounting
import IEANTN.Nodes.RosserSchoenfeld1962Theorem5.v1.Conclusions

/-!
# Examples for `RosserSchoenfeld1962Theorem5.v1`

Subtracting the upper bound at `x` from the lower bound at `2x` cancels the shared `B`.
Each prime in `(x, 2x]` contributes at most `1/x` to the resulting sum.
-/

namespace RosserSchoenfeld1962Theorem5.v1.Examples

open Real Finset

private lemma reciprocalSum_sub_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    primeReciprocalSum y - primeReciprocalSum x ≤
      ((Nat.primeCounting ⌊y⌋₊ - Nat.primeCounting ⌊x⌋₊ : ℕ) : ℝ) / x := by
  have hsub := Nat.primesLE_mono (Nat.floor_mono hxy)
  have hsum := sum_le_card_nsmul (Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊)
    (fun p => 1 / (p : ℝ)) (1 / x) (by
      intro p hp
      obtain ⟨hpy, hpx⟩ := mem_sdiff.mp hp
      apply one_div_le_one_div_of_le hx
      exact (Nat.lt_of_floor_lt (lt_of_not_ge fun h =>
        hpx (Nat.mem_primesLE.mpr ⟨h, Nat.prime_of_mem_primesLE hpy⟩))).le)
  rw [sum_sdiff_eq_sub hsub, card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting, nsmul_eq_mul, ← mul_div_assoc, mul_one] at hsum
  simpa only [Nat.primesLE_eq_filter_Icc_zero, ← Nat.bot_eq_zero, Icc_bot,
    primeReciprocalSum] using hsum

variable (h : theorem5_from_inputs) (B : ℝ) (h20 : theorem20 B) (h13 : lemma13 B)
  (hsmall : ∀ x : ℝ, 286 ≤ x → x < 681 →
    primeReciprocalSum x < log (log x) + B + 1 / (2 * log x ^ 2))

include h h20 h13 hsmall

/-- A uniform lower bound for the number of primes in `(x, 2x]`. -/
private lemma dyadic_count (x : ℝ) (hx : 286 ≤ x) :
    0.45 * x / log x < ((Nat.primeCounting ⌊2 * x⌋₊ - Nat.primeCounting ⌊x⌋₊ : ℕ) : ℝ) := by
  have hx0 : 0 < x := by linarith
  obtain ⟨hlo, hhi⟩ := h B h20 h13 hsmall
  have hL : 5.54 ≤ log x := by
    have hpow := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 8) (by linarith : 2 ^ 8 ≤ x)
    rw [log_pow] at hpow
    push_cast at hpow
    linarith [log_two_gt_d9]
  have hL' : log x + 0.693 ≤ log (2 * x) := by
    rw [log_mul (by norm_num) hx0.ne']
    linarith [log_two_gt_d9]
  have hL0 : 0 < log x := by linarith
  have hL0' : 0 < log (2 * x) := by linarith
  -- In units of `1 / log x`, the main term pays for both errors: `0.613 - 0.091 - 0.072 = 0.45`.
  have hmain : 0.613 / log x ≤ log (log (2 * x)) - log (log x) := by
    rw [← log_div hL0'.ne' hL0.ne']
    refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity))
    rw [inv_div]
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ log x - 0.613 by linarith) (sub_nonneg.mpr hL')]
  have he₁ : 1 / (2 * log x ^ 2) ≤ 0.091 / log x := by
    field_simp
    linarith
  have he₂ : 1 / (2 * log (2 * x) ^ 2) ≤ 0.072 / log x := by
    field_simp
    nlinarith [sq_nonneg (log x - 5.54), pow_le_pow_left₀ (by positivity) hL' 2]
  rw [mul_comm, mul_div_assoc, ← lt_div_iff₀' hx0]
  refine lt_of_lt_of_le ?_ (reciprocalSum_sub_le hx0 (by linarith))
  specialize hlo (2 * x) (by linarith)
  specialize hhi x hx
  simp only [div_eq_mul_inv] at hmain he₁ he₂ hlo hhi ⊢
  linarith

/-- The upper estimate starts at `286` itself, giving at least 23 primes in `(286, 572]`. -/
example : 23 ≤ Nat.primeCounting 572 - Nat.primeCounting 286 := by
  have hc := dyadic_count h B h20 h13 hsmall 286 le_rfl
  rw [show ⌊2 * (286 : ℝ)⌋₊ = 572 by norm_num, show ⌊(286 : ℝ)⌋₊ = 286 by norm_num] at hc
  have hlog : log 286 < 5.7 := by
    have hu := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 286 / 2 ^ 8)
    rw [log_div (by norm_num) (by norm_num), log_pow] at hu
    push_cast at hu
    linarith [log_two_lt_d9]
  have h22 : (22 : ℝ) < 0.45 * 286 / log 286 := by
    rw [lt_div_iff₀ (log_pos (by norm_num))]
    linarith
  change 22 < _
  exact_mod_cast h22.trans hc

end RosserSchoenfeld1962Theorem5.v1.Examples
