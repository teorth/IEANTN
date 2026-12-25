/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Shultsev
-/
import IEANTN.Vocabulary.PrimeCounting
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Small-Range Brun–Titchmarsh Inequality (`1 < y ≤ 1500`) and Logarithm Bounds

This module proves:
1. Rational upper bounds on natural logarithms derived from Mathlib's `Real.exp_one_gt_d9` and
   twelve-term Taylor lower bounds for `Real.exp`, used across both the small-range and large-range
   Brun–Titchmarsh arguments.
2. Exact reduction of `IEANTN.primeCounting (x + y) - IEANTN.primeCounting x` for `x > 0`, `y > 1`
   to the cardinality of primes in `Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊`.
3. Periodic mod-`30` wheel bounds (`2 · 3 · 5 = 30`, `φ(30) = 8`) on primes in integer intervals,
   discharging the Brun–Titchmarsh inequality `π(x + y) - π(x) < 2 y / log y` for all `x > 0` and
   `1 < y ≤ 1500`.
-/

namespace MontgomeryVaughan1973.v1.WheelSmallY

open Real Finset IEANTN

/-! ### Taylor lower bounds for `exp` and rational upper bounds for `log` -/

/-- Twelve Taylor terms give a lower bound for `exp x` when `x ≥ 0`. -/
theorem exp_ge_taylor {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040
        + x ^ 8 / 40320 + x ^ 9 / 362880 + x ^ 10 / 3628800 + x ^ 11 / 39916800 ≤ exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 12
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

/-- Lower bound for `exp (m + f)` combining `Real.exp_one_gt_d9` with twelve Taylor terms. -/
theorem exp_lb (m : ℕ) {f : ℝ} (hf : 0 ≤ f) :
    (2.7182818283 : ℝ) ^ m * (1 + f + f ^ 2 / 2 + f ^ 3 / 6 + f ^ 4 / 24 + f ^ 5 / 120
        + f ^ 6 / 720 + f ^ 7 / 5040 + f ^ 8 / 40320 + f ^ 9 / 362880 + f ^ 10 / 3628800
        + f ^ 11 / 39916800) ≤ exp ((m : ℝ) + f) := by
  rw [Real.exp_add, ← Real.exp_one_pow]
  have hm : (2.7182818283 : ℝ) ^ m ≤ exp 1 ^ m :=
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le m
  exact mul_le_mul hm (exp_ge_taylor hf) (by positivity) (by positivity)

theorem log_ten_lt : log 10 < 2.302586 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num),
    show (2.302586 : ℝ) = ((2 : ℕ) : ℝ) + 0.302586 by norm_num]
  exact lt_of_lt_of_le (by norm_num) (exp_lb 2 (by norm_num))

/-- Helper bounding `log (X * 10 ^ k)` via `log X` and `log 10 < 2.302586`. -/
theorem log_mul_pow_ten_lt {X c rem : ℝ} (hX : 0 < X) (k : ℕ)
    (hlogX : log X < rem) (hsum : rem + (k : ℝ) * 2.302586 ≤ c) :
    log (X * (10 : ℝ) ^ k) < c := by
  rw [Real.log_mul hX.ne' (by positivity), Real.log_pow]
  have hk : (k : ℝ) * log 10 ≤ (k : ℝ) * 2.302586 :=
    mul_le_mul_of_nonneg_left log_ten_lt.le (Nat.cast_nonneg k)
  linarith

theorem log_6_lt : log 6 < 1.80 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num), show (1.80 : ℝ) = ((1 : ℕ) : ℝ) + 0.80 by norm_num]
  exact lt_of_lt_of_le (by norm_num) (exp_lb 1 (by norm_num))

theorem log_9_lt : log 9 < 2.20 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num), show (2.20 : ℝ) = ((2 : ℕ) : ℝ) + 0.20 by norm_num]
  exact lt_of_lt_of_le (by norm_num) (exp_lb 2 (by norm_num))

theorem log_11_lt : log 11 < 2.40 := by
  rw [show (11 : ℝ) = 1.1 * (10 : ℝ) ^ 1 by norm_num]
  refine log_mul_pow_ten_lt (by norm_num) 1 (rem := 0.097414) ?_ (by norm_num)
  rw [Real.log_lt_iff_lt_exp (by norm_num), show (0.097414 : ℝ) = ((0 : ℕ) : ℝ) + 0.097414 by norm_num]
  exact lt_of_lt_of_le (by norm_num) (exp_lb 0 (by norm_num))

theorem log_16_lt : log 16 < 2.78 := by
  rw [show (16 : ℝ) = 1.6 * (10 : ℝ) ^ 1 by norm_num]
  refine log_mul_pow_ten_lt (by norm_num) 1 (rem := 0.477414) ?_ (by norm_num)
  rw [Real.log_lt_iff_lt_exp (by norm_num), show (0.477414 : ℝ) = ((0 : ℕ) : ℝ) + 0.477414 by norm_num]
  exact lt_of_lt_of_le (by norm_num) (exp_lb 0 (by norm_num))

theorem log_33_lt : log 33 < 3.50 := by
  rw [show (33 : ℝ) = 3.3 * (10 : ℝ) ^ 1 by norm_num]
  refine log_mul_pow_ten_lt (by norm_num) 1 (rem := 1.197414) ?_ (by norm_num)
  rw [Real.log_lt_iff_lt_exp (by norm_num), show (1.197414 : ℝ) = ((1 : ℕ) : ℝ) + 0.197414 by norm_num]
  exact lt_of_lt_of_le (by norm_num) (exp_lb 1 (by norm_num))

theorem log_120_lt : log 120 < 4.79 := by
  rw [show (120 : ℝ) = 1.2 * (10 : ℝ) ^ 2 by norm_num]
  refine log_mul_pow_ten_lt (by norm_num) 2 (rem := 0.184828) ?_ (by norm_num)
  rw [Real.log_lt_iff_lt_exp (by norm_num), show (0.184828 : ℝ) = ((0 : ℕ) : ℝ) + 0.184828 by norm_num]
  exact lt_of_lt_of_le (by norm_num) (exp_lb 0 (by norm_num))

theorem log_660_lt : log 660 < 6.50 := by
  rw [show (660 : ℝ) = 6.6 * (10 : ℝ) ^ 2 by norm_num]
  refine log_mul_pow_ten_lt (by norm_num) 2 (rem := 1.894828) ?_ (by norm_num)
  rw [Real.log_lt_iff_lt_exp (by norm_num), show (1.894828 : ℝ) = ((1 : ℕ) : ℝ) + 0.894828 by norm_num]
  exact lt_of_lt_of_le (by norm_num) (exp_lb 1 (by norm_num))

theorem log_1400_lt : log 1400 < 7.25 := by
  rw [show (1400 : ℝ) = 1.4 * (10 : ℝ) ^ 3 by norm_num]
  refine log_mul_pow_ten_lt (by norm_num) 3 (rem := 0.342242) ?_ (by norm_num)
  rw [Real.log_lt_iff_lt_exp (by norm_num), show (0.342242 : ℝ) = ((0 : ℕ) : ℝ) + 0.342242 by norm_num]
  exact lt_of_lt_of_le (by norm_num) (exp_lb 0 (by norm_num))

theorem log_1500_lt : log 1500 < 7.32 := by
  rw [show (1500 : ℝ) = 1.5 * (10 : ℝ) ^ 3 by norm_num]
  refine log_mul_pow_ten_lt (by norm_num) 3 (rem := 0.412242) ?_ (by norm_num)
  rw [Real.log_lt_iff_lt_exp (by norm_num), show (0.412242 : ℝ) = ((0 : ℕ) : ℝ) + 0.412242 by norm_num]
  exact lt_of_lt_of_le (by norm_num) (exp_lb 0 (by norm_num))

/-! ### Logarithm bounds for the medium-range sieve subintervals `(1500, 1000000]` -/

theorem log_2190_lt : log 2190 < 7.6958 := by
  rw [show (2190 : ℝ) = 2.19 * (10 : ℝ) ^ 3 by norm_num]
  refine log_mul_pow_ten_lt (by norm_num) 3 (c := 7.6958) (rem := 0.788042) ?_ (by norm_num)
  rw [Real.log_lt_iff_lt_exp (by norm_num), show (0.788042 : ℝ) = ((0 : ℕ) : ℝ) + 0.788042 by norm_num]
  exact lt_of_lt_of_le (by norm_num) (exp_lb 0 (by norm_num))

theorem log_3420_lt : log 3420 < 8.1396 := by
  rw [show (3420 : ℝ) = 3.42 * (10 : ℝ) ^ 3 by norm_num]
  refine log_mul_pow_ten_lt (by norm_num) 3 (c := 8.1396) (rem := 1.231842) ?_ (by norm_num)
  rw [Real.log_lt_iff_lt_exp (by norm_num), show (1.231842 : ℝ) = ((1 : ℕ) : ℝ) + 0.231842 by norm_num]
  exact lt_of_lt_of_le (by norm_num) (exp_lb 1 (by norm_num))

theorem log_5900_lt : log 5900 < 8.6858 := by
  rw [show (5900 : ℝ) = 5.9 * (10 : ℝ) ^ 3 by norm_num]
  refine log_mul_pow_ten_lt (by norm_num) 3 (c := 8.6858) (rem := 1.778042) ?_ (by norm_num)
  rw [Real.log_lt_iff_lt_exp (by norm_num), show (1.778042 : ℝ) = ((1 : ℕ) : ℝ) + 0.778042 by norm_num]
  exact lt_of_lt_of_le (by norm_num) (exp_lb 1 (by norm_num))

theorem log_10350_lt : log 10350 < 9.2471 := by
  rw [show (10350 : ℝ) = 1.035 * (10 : ℝ) ^ 4 by norm_num]
  refine log_mul_pow_ten_lt (by norm_num) 4 (c := 9.2471) (rem := 0.036756) ?_ (by norm_num)
  rw [Real.log_lt_iff_lt_exp (by norm_num), show (0.036756 : ℝ) = ((0 : ℕ) : ℝ) + 0.036756 by norm_num]
  exact lt_of_lt_of_le (by norm_num) (exp_lb 0 (by norm_num))

theorem log_18300_lt : log 18300 < 9.8180 := by
  rw [show (18300 : ℝ) = 1.83 * (10 : ℝ) ^ 4 by norm_num]
  refine log_mul_pow_ten_lt (by norm_num) 4 (c := 9.8180) (rem := 0.607656) ?_ (by norm_num)
  rw [Real.log_lt_iff_lt_exp (by norm_num), show (0.607656 : ℝ) = ((0 : ℕ) : ℝ) + 0.607656 by norm_num]
  exact lt_of_lt_of_le (by norm_num) (exp_lb 0 (by norm_num))

theorem log_33100_lt : log 33100 < 10.4105 := by
  rw [show (33100 : ℝ) = 3.31 * (10 : ℝ) ^ 4 by norm_num]
  refine log_mul_pow_ten_lt (by norm_num) 4 (c := 10.4105) (rem := 1.200156) ?_ (by norm_num)
  rw [Real.log_lt_iff_lt_exp (by norm_num), show (1.200156 : ℝ) = ((1 : ℕ) : ℝ) + 0.200156 by norm_num]
  exact lt_of_lt_of_le (by norm_num) (exp_lb 1 (by norm_num))

theorem log_61900_lt : log 61900 < 11.0364 := by
  rw [show (61900 : ℝ) = 6.19 * (10 : ℝ) ^ 4 by norm_num]
  refine log_mul_pow_ten_lt (by norm_num) 4 (c := 11.0364) (rem := 1.826056) ?_ (by norm_num)
  rw [Real.log_lt_iff_lt_exp (by norm_num), show (1.826056 : ℝ) = ((1 : ℕ) : ℝ) + 0.826056 by norm_num]
  exact lt_of_lt_of_le (by norm_num) (exp_lb 1 (by norm_num))

theorem log_116000_lt : log 116000 < 11.6646 := by
  rw [show (116000 : ℝ) = 1.16 * (10 : ℝ) ^ 5 by norm_num]
  refine log_mul_pow_ten_lt (by norm_num) 5 (c := 11.6646) (rem := 0.151670) ?_ (by norm_num)
  rw [Real.log_lt_iff_lt_exp (by norm_num), show (0.151670 : ℝ) = ((0 : ℕ) : ℝ) + 0.151670 by norm_num]
  exact lt_of_lt_of_le (by norm_num) (exp_lb 0 (by norm_num))

theorem log_224000_lt : log 224000 < 12.3226 := by
  rw [show (224000 : ℝ) = 2.24 * (10 : ℝ) ^ 5 by norm_num]
  refine log_mul_pow_ten_lt (by norm_num) 5 (c := 12.3226) (rem := 0.809670) ?_ (by norm_num)
  rw [Real.log_lt_iff_lt_exp (by norm_num), show (0.809670 : ℝ) = ((0 : ℕ) : ℝ) + 0.809670 by norm_num]
  exact lt_of_lt_of_le (by norm_num) (exp_lb 0 (by norm_num))

theorem log_437000_lt : log 437000 < 12.9917 := by
  rw [show (437000 : ℝ) = 4.37 * (10 : ℝ) ^ 5 by norm_num]
  refine log_mul_pow_ten_lt (by norm_num) 5 (c := 12.9917) (rem := 1.478770) ?_ (by norm_num)
  rw [Real.log_lt_iff_lt_exp (by norm_num), show (1.478770 : ℝ) = ((1 : ℕ) : ℝ) + 0.478770 by norm_num]
  exact lt_of_lt_of_le (by norm_num) (exp_lb 1 (by norm_num))

theorem log_845000_lt : log 845000 < 13.6504 := by
  rw [show (845000 : ℝ) = 8.45 * (10 : ℝ) ^ 5 by norm_num]
  refine log_mul_pow_ten_lt (by norm_num) 5 (c := 13.6504) (rem := 2.137470) ?_ (by norm_num)
  rw [Real.log_lt_iff_lt_exp (by norm_num), show (2.137470 : ℝ) = ((2 : ℕ) : ℝ) + 0.137470 by norm_num]
  exact lt_of_lt_of_le (by norm_num) (exp_lb 2 (by norm_num))

theorem log_1000000_lt : log 1000000 < 13.816 := by
  rw [show (1000000 : ℝ) = (10 : ℝ) ^ 6 by norm_num, Real.log_pow]
  linarith [log_ten_lt]

theorem log_7_7_lt : log 7.7 < 2.042 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num), show (2.042 : ℝ) = ((2 : ℕ) : ℝ) + 0.042 by norm_num]
  exact lt_of_lt_of_le (by norm_num) (exp_lb 2 (by norm_num))

/-! ### Exact integer interval reduction for `IEANTN.primeCounting` -/

/-- For `M ≤ K`, `Nat.primeCounting K - Nat.primeCounting M` counts primes in `Finset.Ioc M K`,
and `Nat.primeCounting M ≤ Nat.primeCounting K`. -/
theorem nat_primeCounting_add (M N : ℕ) :
    Nat.primeCounting (M + N) =
      Nat.primeCounting M + ((Finset.Ioc M (M + N)).filter Nat.Prime).card := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_eq_filter_Ioc_zero, Nat.primesLE_eq_filter_Ioc_zero]
  have hunion : Finset.Ioc 0 (M + N) = Finset.Ioc 0 M ∪ Finset.Ioc M (M + N) := by
    ext k; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ioc 0 M) (Finset.Ioc M (M + N)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Ioc] at hk1 hk2
    omega
  rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint
    (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]

/-- Reduction of `IEANTN.primeCounting (x + y) - IEANTN.primeCounting x` to `Finset.Ioc M (M + N)`
with `(N : ℝ) < y + 1`. -/
theorem primeCounting_sub_eq_card_Ioc {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∃ M N : ℕ, M = ⌊x⌋₊ ∧ M + N = ⌊x + y⌋₊ ∧ (N : ℝ) < y + 1 ∧
      IEANTN.primeCounting (x + y) - IEANTN.primeCounting x =
        (((Finset.Ioc M (M + N)).filter Nat.Prime).card : ℝ) := by
  set M := ⌊x⌋₊
  set K := ⌊x + y⌋₊
  have hMK : M ≤ K := Nat.floor_mono (by linarith)
  refine ⟨M, K - M, rfl, Nat.add_sub_of_le hMK, ?_, ?_⟩
  · have hK : (K : ℝ) ≤ x + y := Nat.floor_le (by positivity)
    have hM : x < (M : ℝ) + 1 := Nat.lt_floor_add_one x
    rw [Nat.cast_sub hMK]
    linarith
  · simp only [IEANTN.primeCounting]
    have hadd := nat_primeCounting_add M (K - M)
    rw [Nat.add_sub_of_le hMK] at hadd
    have hcast : (Nat.primeCounting K : ℝ) =
        (Nat.primeCounting M : ℝ) + (((Finset.Ioc M K).filter Nat.Prime).card : ℝ) := by
      exact_mod_cast hadd
    rw [Nat.add_sub_of_le hMK]
    linarith

/-! ### Mod-30 periodic wheel bounds -/

private theorem coprime30_add_thirty (n : ℕ) : Nat.Coprime (n + 30) 30 ↔ Nat.Coprime n 30 := by
  simp

/-- Every contiguous block of `30` integers contains exactly `8` integers coprime to `30`. -/
theorem card_Ioc_coprime30_period (M : ℕ) :
    ((Finset.Ioc M (M + 30)).filter (Nat.Coprime · 30)).card = 8 := by
  induction M with
  | zero => decide
  | succ m ih =>
    have h1 : Finset.Ioc m (m + 31) = insert (m + 31) (Finset.Ioc m (m + 30)) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have h2 : Finset.Ioc m (m + 31) = insert (m + 1) (Finset.Ioc (m + 1) (m + 1 + 30)) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hn1 : m + 31 ∉ Finset.Ioc m (m + 30) := by rw [Finset.mem_Ioc]; omega
    have hn2 : m + 1 ∉ Finset.Ioc (m + 1) (m + 1 + 30) := by rw [Finset.mem_Ioc]; omega
    have hc1 := congrArg (fun S => (S.filter (Nat.Coprime · 30)).card) h1
    have hc2 := congrArg (fun S => (S.filter (Nat.Coprime · 30)).card) h2
    rw [hc1] at hc2
    simp only [Finset.filter_insert] at hc2
    have hiff : Nat.Coprime (m + 31) 30 ↔ Nat.Coprime (m + 1) 30 := by
      simpa [Nat.add_assoc] using coprime30_add_thirty (m + 1)
    by_cases hcop : Nat.Coprime (m + 1) 30
    · have hcop2 : Nat.Coprime (m + 31) 30 := hiff.mpr hcop
      have hite1 : (if (m + 31).Coprime 30 then insert (m + 31) ({x ∈ Finset.Ioc m (m + 30) | x.Coprime 30}) else {x ∈ Finset.Ioc m (m + 30) | x.Coprime 30}) = insert (m + 31) ({x ∈ Finset.Ioc m (m + 30) | x.Coprime 30}) := ite_eq_left_iff.mpr fun h => (h hcop2).elim
      have hite2 : (if (m + 1).Coprime 30 then insert (m + 1) ({x ∈ Finset.Ioc (m + 1) (m + 1 + 30) | x.Coprime 30}) else {x ∈ Finset.Ioc (m + 1) (m + 1 + 30) | x.Coprime 30}) = insert (m + 1) ({x ∈ Finset.Ioc (m + 1) (m + 1 + 30) | x.Coprime 30}) := ite_eq_left_iff.mpr fun h => (h hcop).elim
      rw [hite1, hite2, Finset.card_insert_of_notMem (fun h => hn1 (Finset.mem_of_mem_filter _ h)), Finset.card_insert_of_notMem (fun h => hn2 (Finset.mem_of_mem_filter _ h))] at hc2
      omega
    · have hcop2 : ¬ Nat.Coprime (m + 31) 30 := fun h => hcop (hiff.mp h)
      have hite1 : (if (m + 31).Coprime 30 then insert (m + 31) ({x ∈ Finset.Ioc m (m + 30) | x.Coprime 30}) else {x ∈ Finset.Ioc m (m + 30) | x.Coprime 30}) = {x ∈ Finset.Ioc m (m + 30) | x.Coprime 30} := ite_eq_right_iff.mpr fun h => (hcop2 h).elim
      have hite2 : (if (m + 1).Coprime 30 then insert (m + 1) ({x ∈ Finset.Ioc (m + 1) (m + 1 + 30) | x.Coprime 30}) else {x ∈ Finset.Ioc (m + 1) (m + 1 + 30) | x.Coprime 30}) = {x ∈ Finset.Ioc (m + 1) (m + 1 + 30) | x.Coprime 30} := ite_eq_right_iff.mpr fun h => (hcop h).elim
      rw [hite1, hite2] at hc2
      omega

/-- Shifting an `Ioc` window by `30` preserves the count of integers coprime to `30`. -/
theorem card_Ioc_coprime30_shift30 (M s : ℕ) :
    ((Finset.Ioc (M + 30) (M + 30 + s)).filter (Nat.Coprime · 30)).card =
      ((Finset.Ioc M (M + s)).filter (Nat.Coprime · 30)).card := by
  refine Finset.card_bij (fun n _ => n - 30) ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hsub : n - 30 + 30 = n := by omega
    exact (coprime30_add_thirty (n - 30)).mp (hsub ▸ hn.2)
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_Ioc] at ha hb
    omega
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hb
    refine ⟨b + 30, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨by omega, by omega⟩, (coprime30_add_thirty b).mpr hb.2⟩

theorem card_Ioc_coprime30_mod (M s : ℕ) :
    ((Finset.Ioc M (M + s)).filter (Nat.Coprime · 30)).card =
      ((Finset.Ioc (M % 30) (M % 30 + s)).filter (Nat.Coprime · 30)).card := by
  have haux : ∀ r q : ℕ,
      ((Finset.Ioc (r + 30 * q) (r + 30 * q + s)).filter (Nat.Coprime · 30)).card =
        ((Finset.Ioc r (r + s)).filter (Nat.Coprime · 30)).card := by
    intro r q
    induction q with
    | zero => simp
    | succ k ih =>
      rw [show r + 30 * (k + 1) = (r + 30 * k) + 30 by omega, card_Ioc_coprime30_shift30, ih]
  have hdiv : M % 30 + 30 * (M / 30) = M := Nat.mod_add_div M 30
  have h := haux (M % 30) (M / 30)
  rwa [hdiv] at h

private theorem fifteen_mul_card_Ioc_coprime30_fin :
    ∀ r : Fin 30, ∀ s : Fin 30,
      15 * ((Finset.Ioc r.1 (r.1 + s.1)).filter (Nat.Coprime · 30)).card ≤ 4 * s.1 + 24 := by
  decide

/-- Uniform mod-30 density bound: every interval `(M, M + N]` contains at most `(4 N + 24) / 15`
integers coprime to `30`. -/
theorem fifteen_mul_card_Ioc_coprime30_le (M N : ℕ) :
    15 * ((Finset.Ioc M (M + N)).filter (Nat.Coprime · 30)).card ≤ 4 * N + 24 := by
  have hdecomp : ∀ q r M0 : ℕ,
      ((Finset.Ioc M0 (M0 + (30 * q + r))).filter (Nat.Coprime · 30)).card =
        8 * q + ((Finset.Ioc (M0 + 30 * q) (M0 + 30 * q + r)).filter (Nat.Coprime · 30)).card := by
    intro q r M0
    induction q generalizing r with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.Ioc M0 (M0 + (30 * (k + 1) + r)) =
          Finset.Ioc M0 (M0 + (30 * k + 30)) ∪
            Finset.Ioc (M0 + 30 * k + 30) (M0 + (30 * (k + 1) + r)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ioc M0 (M0 + (30 * k + 30)))
          (Finset.Ioc (M0 + 30 * k + 30) (M0 + (30 * (k + 1) + r))) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Ioc] at hx1 hx2; omega
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        ih 30, card_Ioc_coprime30_period]
      have heq1 : M0 + 30 * k + 30 = M0 + 30 * (k + 1) := by omega
      have heq2 : M0 + (30 * (k + 1) + r) = M0 + 30 * (k + 1) + r := by omega
      rw [heq1, heq2]
      omega
  have hN : N = 30 * (N / 30) + N % 30 := (Nat.div_add_mod N 30).symm
  conv_lhs => rw [hN]
  rw [hdecomp (N / 30) (N % 30) M, card_Ioc_coprime30_mod, Nat.add_mul_mod_self_left]
  have hfin := fifteen_mul_card_Ioc_coprime30_fin ⟨M % 30, Nat.mod_lt M (by decide)⟩
    ⟨N % 30, Nat.mod_lt N (by decide)⟩
  dsimp only at hfin
  omega

/-- Every prime `p` either lies in `{2, 3, 5}` or is coprime to `30`. -/
theorem prime_mem_small_or_coprime30 {p : ℕ} (hp : p.Prime) :
    p ∈ ({2, 3, 5} : Finset ℕ) ∨ Nat.Coprime p 30 := by
  by_cases h : p ∈ ({2, 3, 5} : Finset ℕ)
  · exact Or.inl h
  · right
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    have h2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun hd =>
      h.1 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
    have h3 : Nat.Coprime p 3 := hp.coprime_iff_not_dvd.mpr fun hd =>
      h.2.1 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd)
    have h5 : Nat.Coprime p 5 := hp.coprime_iff_not_dvd.mpr fun hd =>
      h.2.2 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hd)
    exact (h2.mul_right h3).mul_right h5

/-- Global mod-30 wheel bound on primes in `(M, M + N]`, valid for all `M, N : ℕ`. -/
theorem fifteen_mul_prime_Ioc_card_le (M N : ℕ) :
    15 * ((Finset.Ioc M (M + N)).filter Nat.Prime).card ≤ 4 * N + 69 := by
  have hsub : (Finset.Ioc M (M + N)).filter Nat.Prime ⊆
      ({2, 3, 5} : Finset ℕ) ∪ (Finset.Ioc M (M + N)).filter (Nat.Coprime · 30) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_union] at hp ⊢
    rcases prime_mem_small_or_coprime30 hp.2 with hsmall | hcop
    · exact Or.inl hsmall
    · exact Or.inr ⟨hp.1, hcop⟩
  have h3 : ({2, 3, 5} : Finset ℕ).card = 3 := by decide
  have hcard : ((Finset.Ioc M (M + N)).filter Nat.Prime).card ≤
      3 + ((Finset.Ioc M (M + N)).filter (Nat.Coprime · 30)).card := by
    calc ((Finset.Ioc M (M + N)).filter Nat.Prime).card
        ≤ (({2, 3, 5} : Finset ℕ) ∪ (Finset.Ioc M (M + N)).filter (Nat.Coprime · 30)).card :=
          Finset.card_le_card hsub
      _ ≤ ({2, 3, 5} : Finset ℕ).card +
          ((Finset.Ioc M (M + N)).filter (Nat.Coprime · 30)).card := Finset.card_union_le _ _
      _ = 3 + ((Finset.Ioc M (M + N)).filter (Nat.Coprime · 30)).card := by rw [h3]
  have hcop := fifteen_mul_card_Ioc_coprime30_le M N
  omega

/-- Sharp mod-30 wheel bound on `Nat.primeCounting Q`: since `1` is coprime to `30` and not prime,
`15 * π(Q) ≤ 4 * Q + 54`. -/
theorem fifteen_mul_primeCounting_le (Q : ℕ) :
    15 * Nat.primeCounting Q ≤ 4 * Q + 54 := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp
  · have h := nat_primeCounting_add 0 Q
    simp only [Nat.zero_add, Nat.primeCounting_zero] at h
    rw [h]
    have hsub : (Finset.Ioc 0 Q).filter Nat.Prime ⊆
        ({2, 3, 5} : Finset ℕ) ∪ ((Finset.Ioc 0 Q).filter (Nat.Coprime · 30)).erase 1 := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_union, Finset.mem_erase] at hp ⊢
      rcases prime_mem_small_or_coprime30 hp.2 with hsmall | hcop
      · exact Or.inl hsmall
      · exact Or.inr ⟨hp.2.ne_one, hp.1, hcop⟩
    have h1_mem : 1 ∈ (Finset.Ioc 0 Q).filter (Nat.Coprime · 30) := by
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨by omega, hQ⟩, by decide⟩
    have h3 : ({2, 3, 5} : Finset ℕ).card = 3 := by decide
    have hcard : ((Finset.Ioc 0 Q).filter Nat.Prime).card ≤
        2 + ((Finset.Ioc 0 Q).filter (Nat.Coprime · 30)).card := by
      have herase := Finset.card_erase_of_mem h1_mem
      have hpos : 1 ≤ ((Finset.Ioc 0 Q).filter (Nat.Coprime · 30)).card :=
        Finset.card_pos.mpr ⟨1, h1_mem⟩
      calc ((Finset.Ioc 0 Q).filter Nat.Prime).card
          ≤ (({2, 3, 5} : Finset ℕ) ∪
              ((Finset.Ioc 0 Q).filter (Nat.Coprime · 30)).erase 1).card :=
            Finset.card_le_card hsub
        _ ≤ ({2, 3, 5} : Finset ℕ).card +
            (((Finset.Ioc 0 Q).filter (Nat.Coprime · 30)).erase 1).card :=
            Finset.card_union_le _ _
        _ = 2 + ((Finset.Ioc 0 Q).filter (Nat.Coprime · 30)).card := by omega
    have hcop : 15 * ((Finset.Ioc 0 Q).filter (Nat.Coprime · 30)).card ≤ 4 * Q + 24 := by
      simpa using fifteen_mul_card_Ioc_coprime30_le 0 Q
    omega

/-- For `M ≥ 5`, `{2, 3, 5}` is disjoint from `Ioc M (M + N)`, so `15 * card ≤ 4 * N + 24`. -/
theorem fifteen_mul_prime_Ioc_card_le_of_five_le {M : ℕ} (hM : 5 ≤ M) (N : ℕ) :
    15 * ((Finset.Ioc M (M + N)).filter Nat.Prime).card ≤ 4 * N + 24 := by
  have hsub : (Finset.Ioc M (M + N)).filter Nat.Prime ⊆
      (Finset.Ioc M (M + N)).filter (Nat.Coprime · 30) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    rcases prime_mem_small_or_coprime30 hp.2 with hsmall | hcop
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hsmall
      omega
    · exact ⟨hp.1, hcop⟩
  exact le_trans (Nat.mul_le_mul_left 15 (Finset.card_le_card hsub))
    (fifteen_mul_card_Ioc_coprime30_le M N)

private theorem prime_Ioc_card_le_four_fin :
    ∀ M : Fin 5, ∀ N : Fin 10,
      ((Finset.Ioc M.1 (M.1 + N.1)).filter Nat.Prime).card ≤ 4 := by
  decide

/-- Every integer interval `(M, M + N]` of length `N ≤ 9` contains at most `4` primes. -/
theorem prime_Ioc_card_le_four (M : ℕ) {N : ℕ} (hN : N ≤ 9) :
    ((Finset.Ioc M (M + N)).filter Nat.Prime).card ≤ 4 := by
  by_cases hM : M < 5
  · exact prime_Ioc_card_le_four_fin ⟨M, hM⟩ ⟨N, by omega⟩
  · have h15 := fifteen_mul_prime_Ioc_card_le_of_five_le (by omega : 5 ≤ M) N
    omega

/-! ### Proof of `π(x + y) - π(x) < 2 y / log y` for `1 < y ≤ 1500` -/

/-- Helper discharging `(4 * y + 73) / 15 < 2 * y / log y` on `[a, b]` from `log b < c_ub`. -/
private theorem wheel_subinterval_lt {y b c_ub : ℝ} (hy_pos : 1 < y)
    (hb : y ≤ b) (hlogb : log b < c_ub)
    (hslope : c_ub * (4 * y + 73) < 30 * y) :
    (4 * y + 73) / 15 < 2 * y / log y := by
  have hlogy_pos : 0 < log y := Real.log_pos hy_pos
  have hlogy_lt : log y < c_ub := lt_of_le_of_lt (Real.log_le_log (by linarith) hb) hlogb
  rw [div_lt_div_iff₀ (by norm_num) hlogy_pos]
  have hy4 : 0 < 4 * y + 73 := by linarith
  nlinarith

/-- **Small-range Brun–Titchmarsh inequality:** for `x > 0` and `1 < y ≤ 1500`,
`π(x + y) - π(x) < 2 y / log y`. -/
theorem brun_titchmarsh_le_1500 {x y : ℝ} (hx : 0 < x) (hy1 : 1 < y) (hy1500 : y ≤ 1500) :
    IEANTN.primeCounting (x + y) - IEANTN.primeCounting x < 2 * y / log y := by
  obtain ⟨M, N, _, _, hN_lt, hdiff⟩ := primeCounting_sub_eq_card_Ioc hx (by linarith)
  rw [hdiff]
  have hlogy_pos : 0 < log y := Real.log_pos hy1
  by_cases hy4 : y < 4
  · -- Regime 1: 1 < y < 4. Here N ≤ 4 and 2 y / log y ≥ 2 e > 5.43 > 4.
    have hN4 : N ≤ 4 := by
      by_contra h
      have h5 : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.not_le.mp h)
      linarith
    have hcard_le : ((Finset.Ioc M (M + N)).filter Nat.Prime).card ≤ 4 :=
      prime_Ioc_card_le_four M (by omega)
    have hlog_le : log y ≤ y / exp 1 := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < y) (Real.exp_pos 1))
      rw [Real.log_div (by linarith) (Real.exp_pos 1).ne', Real.log_exp] at h1
      linarith
    have hrhs : 2 * exp 1 ≤ 2 * y / log y := by
      rw [le_div_iff₀ hlogy_pos]
      have hexp_pos : 0 < exp 1 := Real.exp_pos 1
      have hmul : exp 1 * log y ≤ y := (le_div_iff₀' hexp_pos).mp hlog_le
      linarith
    have hexp1 := Real.exp_one_gt_d9
    have hcard_r : (((Finset.Ioc M (M + N)).filter Nat.Prime).card : ℝ) ≤ 4 := by
      exact_mod_cast hcard_le
    linarith
  · have hy4' : 4 ≤ y := not_lt.mp hy4
    by_cases hy9 : y ≤ 9
    · -- Regime 2: 4 ≤ y ≤ 9. Here (N : ℝ) < 10 so N ≤ 9, hence LHS ≤ 4.
      have hN9 : N ≤ 9 := by
        by_contra h
        have h10 : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.not_le.mp h)
        linarith
      have hcard_r : (((Finset.Ioc M (M + N)).filter Nat.Prime).card : ℝ) ≤ 4 := by
        exact_mod_cast prime_Ioc_card_le_four M hN9
      by_cases hy6 : y ≤ 6
      · have hlog_lt : log y < 1.80 :=
          lt_of_le_of_lt (Real.log_le_log (by linarith) hy6) log_6_lt
        have hrhs : (4 : ℝ) < 2 * y / log y := by
          rw [lt_div_iff₀ hlogy_pos]; linarith
        linarith
      · have hy6' : 6 < y := not_le.mp hy6
        have hlog_lt : log y < 2.20 :=
          lt_of_le_of_lt (Real.log_le_log (by linarith) hy9) log_9_lt
        have hrhs : (4 : ℝ) < 2 * y / log y := by
          rw [lt_div_iff₀ hlogy_pos]; linarith
        linarith
    · -- Regime 3: 9 < y ≤ 1500 via unified mod-30 wheel bound LHS < (4 y + 73) / 15.
      have hy9' : 9 < y := not_le.mp hy9
      have hwheel_nat : (15 : ℝ) * (((Finset.Ioc M (M + N)).filter Nat.Prime).card : ℝ) ≤
          4 * (N : ℝ) + 69 := by
        exact_mod_cast fifteen_mul_prime_Ioc_card_le M N
      have hlhs_lt : (((Finset.Ioc M (M + N)).filter Nat.Prime).card : ℝ) < (4 * y + 73) / 15 := by
        linarith
      refine lt_trans hlhs_lt ?_
      by_cases hy11 : y ≤ 11
      · exact wheel_subinterval_lt hy1 hy11 log_11_lt (by linarith)
      · have hy11' : 11 < y := not_le.mp hy11
        by_cases hy16 : y ≤ 16
        · exact wheel_subinterval_lt hy1 hy16 log_16_lt (by linarith)
        · have hy16' : 16 < y := not_le.mp hy16
          by_cases hy33 : y ≤ 33
          · exact wheel_subinterval_lt hy1 hy33 log_33_lt (by linarith)
          · have hy33' : 33 < y := not_le.mp hy33
            by_cases hy120 : y ≤ 120
            · exact wheel_subinterval_lt hy1 hy120 log_120_lt (by linarith)
            · have hy120' : 120 < y := not_le.mp hy120
              by_cases hy660 : y ≤ 660
              · exact wheel_subinterval_lt hy1 hy660 log_660_lt (by linarith)
              · have hy660' : 660 < y := not_le.mp hy660
                by_cases hy1400 : y ≤ 1400
                · exact wheel_subinterval_lt hy1 hy1400 log_1400_lt (by linarith)
                · have hy1400' : 1400 < y := not_le.mp hy1400
                  exact wheel_subinterval_lt hy1 hy1500 log_1500_lt (by linarith)

end MontgomeryVaughan1973.v1.WheelSmallY
