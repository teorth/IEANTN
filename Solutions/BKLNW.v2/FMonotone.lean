/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenzhuo Zhao
Adapted from PrimeNumberTheoremAnd (`PrimeNumberTheoremAnd/IEANTN/BKLNW/BKLNW.lean`, commit `471f10c8`, Apache-2.0).
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import IEANTN.Nodes.BKLNW.v2.Conclusions

/-!
# Monotonicity of `BKLNW.v2.f` on Dyadic Intervals

Ports the sorry-free, LeanCert-free monotonicity proof for `f(x) = ∑_{k=3}^{⌊log x / log 2⌋₊} x^{1/k - 1/3}`
from `PrimeNumberTheoremAnd` (Apache-2.0) to Lean `v4.34.0-rc2`, plus a strict upper bound
`f_lt_of_gt_two_pow` across all dyadic intervals above `2^n` (`n ≥ 9`).
-/

namespace BKLNW.v2.Solution

open Real Finset

/-- On each dyadic interval `[2^n, 2^(n+1))` (`n ≥ 4`), `BKLNW.v2.f` is strictly antitone. -/
theorem f_strictAntiOn_dyadic (n : ℕ) (hn : 4 ≤ n) :
    StrictAntiOn BKLNW.v2.f (Set.Ico ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1))) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hfloor : ∀ x ∈ Set.Ico ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)),
      ⌊Real.log x / Real.log 2⌋₊ = n := by
    intro x ⟨hlo, hhi⟩
    have hx1 : (1 : ℝ) ≤ x := (one_le_pow₀ one_le_two).trans hlo
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hdiv : 0 ≤ Real.log x / Real.log 2 := div_nonneg (Real.log_nonneg hx1) hlog2.le
    rw [Nat.floor_eq_iff hdiv, le_div_iff₀ hlog2, div_lt_iff₀ hlog2]
    refine ⟨?_, ?_⟩
    · calc (n : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ n) := (Real.log_pow 2 n).symm
        _ ≤ Real.log x := Real.log_le_log (by positivity) hlo
    · calc Real.log x < Real.log ((2 : ℝ) ^ (n + 1)) := Real.log_lt_log hxpos hhi
        _ = ((n + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (n + 1)
        _ = ((n : ℝ) + 1) * Real.log 2 := by push_cast; rfl
  intro a ha b hb hab
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 ^ n) ha.1
  simp only [BKLNW.v2.f, hfloor a ha, hfloor b hb]
  refine Finset.sum_lt_sum (fun k hk => ?_)
    ⟨4, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  · rcases eq_or_ne k 3 with rfl | hk3
    · norm_num
    · have hk' : 3 < k := by simp only [Finset.mem_Icc] at hk; omega
      have hexp : (1 : ℝ) / (k : ℝ) - 1 / 3 < 0 := by
        have hkR : (3 : ℝ) < (k : ℝ) := by exact_mod_cast hk'
        have : (1 : ℝ) / (k : ℝ) < 1 / 3 := one_div_lt_one_div_of_lt (by norm_num) hkR
        linarith
      exact (Real.rpow_lt_rpow_of_neg ha_pos hab hexp).le
  · exact Real.rpow_lt_rpow_of_neg ha_pos hab (by norm_num)

private noncomputable def u (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 4 n, (2 : ℝ) ^ ((n : ℝ) / (k : ℝ) - (n : ℝ) / 3)

private lemma f_two_pow_eq (n : ℕ) (hn : 3 ≤ n) :
    BKLNW.v2.f ((2 : ℝ) ^ n) = 1 + u n := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hfloor : ⌊Real.log ((2 : ℝ) ^ n) / Real.log 2⌋₊ = n := by
    rw [Real.log_pow, mul_div_cancel_right₀ _ hlog2, Nat.floor_natCast]
  rw [BKLNW.v2.f, u, hfloor, ← Finset.add_sum_Ioc_eq_sum_Icc hn, ← Finset.Icc_add_one_left_eq_Ioc]
  have h3 : ((2 : ℝ) ^ n) ^ ((1 : ℝ) / ((3 : ℕ) : ℝ) - 1 / 3) = 1 := by norm_num
  rw [h3]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

private noncomputable def summand (k n : ℕ) : ℝ :=
  (2 : ℝ) ^ (((n : ℝ) + 1) / (k : ℝ)) * ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / (k : ℝ)) - 1)

private lemma summand_factor_pos {k : ℕ} (hk : 3 < k) :
    0 < (2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / (k : ℝ)) - 1 :=
  sub_pos.mpr <| Real.one_lt_rpow one_lt_two <|
    sub_pos.mpr <| one_div_lt_one_div_of_lt (by norm_num) (by exact_mod_cast hk)

private lemma summand_pos {k : ℕ} (hk : 3 < k) (n : ℕ) : 0 < summand k n :=
  mul_pos (by positivity) (summand_factor_pos hk)

private lemma summand_mono {k : ℕ} (hk : 3 < k) : StrictMono (summand k) := by
  intro a b hab
  unfold summand
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hexp : ((a : ℝ) + 1) / (k : ℝ) < ((b : ℝ) + 1) / (k : ℝ) := by gcongr
  exact mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp)
    (summand_factor_pos hk)

private lemma sum_gt_aux (k : ℕ) (a b : ℝ) (hk : 3 < k) (hb1 : 0 ≤ b - 1)
    (ha : a ^ k ≤ 1024) (hb : b ^ (3 * k) ≤ (2 : ℝ) ^ (k - 3)) :
    a * (b - 1) ≤ summand k 9 := by
  have hkpos_nat : 0 < k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos_nat
  have ha_bound : a ≤ (2 : ℝ) ^ ((10 : ℝ) / (k : ℝ)) := by
    have h1 : a ≤ (1024 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
      by_contra! hlt
      have hpow : (1024 : ℝ) < a ^ k := by
        calc (1024 : ℝ)
            = ((1024 : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ k := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                one_div_mul_cancel hkpos.ne', Real.rpow_one]
          _ < a ^ k := pow_lt_pow_left₀ hlt (by positivity) hkpos_nat.ne'
      linarith
    have h2 : (1024 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) = (2 : ℝ) ^ ((10 : ℝ) / (k : ℝ)) := by
      have h1024 : (1024 : ℝ) = (2 : ℝ) ^ (10 : ℝ) := by norm_num
      rw [h1024, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    exact h1.trans_eq h2
  have hb_bound : b - 1 ≤ (2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / (k : ℝ)) - 1 := by
    have h3k_ne : 3 * k ≠ 0 := by omega
    have h1 : b ≤ ((2 : ℝ) ^ (k - 3)) ^ ((1 : ℝ) / ((3 * k : ℕ) : ℝ)) := by
      by_contra! hlt
      have hpow : (2 : ℝ) ^ (k - 3) < b ^ (3 * k) := by
        calc (2 : ℝ) ^ (k - 3)
            = (((2 : ℝ) ^ (k - 3)) ^ ((1 : ℝ) / ((3 * k : ℕ) : ℝ))) ^ (3 * k) := by
              rw [← Real.rpow_natCast _ (3 * k), ← Real.rpow_mul (by positivity),
                one_div_mul_cancel (by positivity), Real.rpow_one]
          _ < b ^ (3 * k) := pow_lt_pow_left₀ hlt (by positivity) h3k_ne
      linarith
    have h2 : ((2 : ℝ) ^ (k - 3)) ^ ((1 : ℝ) / ((3 * k : ℕ) : ℝ)) =
        (2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / (k : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) (k - 3), ← Real.rpow_mul (by norm_num)]
      congr 1
      rw [Nat.cast_sub hk.le]
      push_cast
      field_simp [hkpos.ne']
    linarith
  calc a * (b - 1)
      ≤ (2 : ℝ) ^ ((10 : ℝ) / (k : ℝ)) * ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / (k : ℝ)) - 1) :=
        mul_le_mul ha_bound hb_bound hb1 (by positivity)
    _ = summand k 9 := by
        unfold summand
        norm_num

private lemma sum_gt {n : ℕ} (hn : 9 ≤ n) : 2.12 < ∑ k ∈ Finset.Icc 4 n, summand k n := by
  have h4 := sum_gt_aux 4 5.65 1.05 (by omega) (by norm_num) (by norm_num) (by norm_num)
  have h5 := sum_gt_aux 5 4 1.09 (by omega) (by norm_num) (by norm_num) (by norm_num)
  have h6 := sum_gt_aux 6 3.17 1.12 (by omega) (by norm_num) (by norm_num) (by norm_num)
  have h7 := sum_gt_aux 7 2.69 1.14 (by omega) (by norm_num) (by norm_num) (by norm_num)
  have h8 := sum_gt_aux 8 2.37 1.155 (by omega) (by norm_num) (by norm_num) (by norm_num)
  have h9 := sum_gt_aux 9 2.16 1.1665 (by omega) (by norm_num) (by norm_num) (by norm_num)
  have h9_lt : (2.12 : ℝ) < ∑ k ∈ Finset.Icc 4 9, summand k 9 := by
    have hsum : ∑ k ∈ Finset.Icc 4 9, summand k 9 =
        summand 4 9 + summand 5 9 + summand 6 9 + summand 7 9 + summand 8 9 + summand 9 9 := by
      rw [Finset.sum_Icc_succ_top (by norm_num : 4 ≤ 9),
          Finset.sum_Icc_succ_top (by norm_num : 4 ≤ 8),
          Finset.sum_Icc_succ_top (by norm_num : 4 ≤ 7),
          Finset.sum_Icc_succ_top (by norm_num : 4 ≤ 6),
          Finset.sum_Icc_succ_top (by norm_num : 4 ≤ 5),
          Finset.Icc_self, Finset.sum_singleton]
    linarith
  calc (2.12 : ℝ)
      < ∑ k ∈ Finset.Icc 4 9, summand k 9 := h9_lt
    _ ≤ ∑ k ∈ Finset.Icc 4 n, summand k 9 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hn) fun k hk _ =>
          (summand_pos (by simp only [Finset.mem_Icc] at hk; omega) 9).le
    _ ≤ ∑ k ∈ Finset.Icc 4 n, summand k n :=
        Finset.sum_le_sum fun k hk =>
          (summand_mono (by simp only [Finset.mem_Icc] at hk; omega)).monotone hn

private lemma u_diff_factored {n : ℕ} (hn : 4 ≤ n) :
    u (n + 1) - u n =
      (2 : ℝ) ^ (-((n : ℝ) + 1) / 3) * (2 - ∑ k ∈ Finset.Icc 4 n, summand k n) := by
  have hstep1 : u (n + 1) - u n =
      (∑ k ∈ Finset.Icc 4 n,
        (2 : ℝ) ^ (((n : ℝ) + 1) / (k : ℝ) - ((n : ℝ) + 1) / 3) *
          (1 - (2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / (k : ℝ)))) +
        (2 : ℝ) ^ (1 - ((n : ℝ) + 1) / 3) := by
    rw [u, u, Finset.sum_Icc_succ_top (by omega : 4 ≤ n + 1)]
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [div_self hne, add_sub_right_comm, ← Finset.sum_sub_distrib]
    push_cast
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_sub, mul_one, ← Real.rpow_add two_pos]
    congr 2
    ring
  have htwo : (2 : ℝ) ^ (-((n : ℝ) + 1) / 3) * 2 = (2 : ℝ) ^ (1 - ((n : ℝ) + 1) / 3) := by
    conv_lhs => rhs; rw [← Real.rpow_one (2 : ℝ)]
    rw [← Real.rpow_add two_pos]
    congr 1; ring
  rw [hstep1, mul_sub, Finset.mul_sum, htwo, add_comm]
  conv_rhs => rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [summand, ← mul_assoc, ← Real.rpow_add two_pos]
  have hexp : -((n : ℝ) + 1) / 3 + ((n : ℝ) + 1) / (k : ℝ) =
      ((n : ℝ) + 1) / (k : ℝ) - ((n : ℝ) + 1) / 3 := by ring
  rw [hexp]
  ring

private lemma u_succ_lt (n : ℕ) (hn : 9 ≤ n) : u (n + 1) < u n := by
  have hfac := u_diff_factored (n := n) (by omega)
  have hsum := sum_gt hn
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (-((n : ℝ) + 1) / 3) := by positivity
  nlinarith

/-- `f(2^(n+1)) < f(2^n)` for every `n ≥ 9`. -/
theorem f_two_pow_succ_lt (n : ℕ) (hn : 9 ≤ n) :
    BKLNW.v2.f ((2 : ℝ) ^ (n + 1)) < BKLNW.v2.f ((2 : ℝ) ^ n) := by
  rw [f_two_pow_eq n (by omega), f_two_pow_eq (n + 1) (by omega)]
  linarith [u_succ_lt n hn]

private lemma f_two_pow_le_of_le {m n : ℕ} (hm : 9 ≤ m) (hmn : m ≤ n) :
    BKLNW.v2.f ((2 : ℝ) ^ n) ≤ BKLNW.v2.f ((2 : ℝ) ^ m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => simp
  | succ d ih =>
    have hmd : 9 ≤ m + d := by omega
    exact (f_two_pow_succ_lt (m + d) hmd).le.trans ih

private lemma two_pow_floor_le_and_lt {x : ℝ} (hx : 1 ≤ x) :
    (2 : ℝ) ^ ⌊Real.log x / Real.log 2⌋₊ ≤ x ∧
      x < (2 : ℝ) ^ (⌊Real.log x / Real.log 2⌋₊ + 1) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hdiv : 0 ≤ Real.log x / Real.log 2 := div_nonneg (Real.log_nonneg hx) hlog2.le
  have hkey : (2 : ℝ) ^ (Real.log x / Real.log 2) = x := by
    rw [Real.rpow_def_of_pos two_pos, mul_comm, div_mul_cancel₀ _ hlog2.ne', Real.exp_log hxpos]
  refine ⟨?_, ?_⟩
  · calc (2 : ℝ) ^ ⌊Real.log x / Real.log 2⌋₊
        = (2 : ℝ) ^ ((⌊Real.log x / Real.log 2⌋₊ : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
      _ ≤ (2 : ℝ) ^ (Real.log x / Real.log 2) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.floor_le hdiv)
      _ = x := hkey
  · calc x = (2 : ℝ) ^ (Real.log x / Real.log 2) := hkey.symm
      _ < (2 : ℝ) ^ ((⌊Real.log x / Real.log 2⌋₊ : ℝ) + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two (Nat.lt_floor_add_one _)
      _ = (2 : ℝ) ^ (⌊Real.log x / Real.log 2⌋₊ + 1) := by
          rw [← Real.rpow_natCast]; push_cast; rfl

/-- For `x ≥ x₀ ≥ 2^9`, `f(x) ≤ max (f x₀) (f (2 ^ (⌊log x₀ / log 2⌋₊ + 1)))`. -/
theorem f_le_max {x₀ x : ℝ} (hx₀ : (2 : ℝ) ^ 9 ≤ x₀) (hx : x₀ ≤ x) :
    BKLNW.v2.f x ≤ max (BKLNW.v2.f x₀) (BKLNW.v2.f ((2 : ℝ) ^ (⌊Real.log x₀ / Real.log 2⌋₊ + 1))) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  set m := ⌊Real.log x₀ / Real.log 2⌋₊
  have hm9 : 9 ≤ m := Nat.le_floor <| (le_div_iff₀ hlog2).mpr <| by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hx₀
  have hx₀1 : (1 : ℝ) ≤ x₀ := (one_le_pow₀ one_le_two).trans hx₀
  have ⟨hx₀_lo, hx₀_hi⟩ := two_pow_floor_le_and_lt hx₀1
  by_cases hcase : x < (2 : ℝ) ^ (m + 1)
  · suffices BKLNW.v2.f x ≤ BKLNW.v2.f x₀ from this.trans (le_max_left _ _)
    rcases hx.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (f_strictAntiOn_dyadic m (by omega) ⟨hx₀_lo, hx₀_hi⟩ ⟨hx₀_lo.trans hx, hcase⟩ hlt).le
  · have hcase' : (2 : ℝ) ^ (m + 1) ≤ x := not_lt.mp hcase
    suffices BKLNW.v2.f x ≤ BKLNW.v2.f ((2 : ℝ) ^ (m + 1)) from this.trans (le_max_right _ _)
    set n := ⌊Real.log x / Real.log 2⌋₊
    have hn : m + 1 ≤ n := Nat.le_floor <| (le_div_iff₀ hlog2).mpr <| by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hcase'
    have ⟨hx_lo, hx_hi⟩ := two_pow_floor_le_and_lt (hx₀1.trans hx)
    have hfx : BKLNW.v2.f x ≤ BKLNW.v2.f ((2 : ℝ) ^ n) := by
      rcases hx_lo.eq_or_lt with hEq | hlt
      · rw [← hEq]
      · have h2n_lt : (2 : ℝ) ^ n < (2 : ℝ) ^ (n + 1) :=
          pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self n)
        exact (f_strictAntiOn_dyadic n (by omega) ⟨le_rfl, h2n_lt⟩ ⟨hx_lo, hx_hi⟩ hlt).le
    exact hfx.trans (f_two_pow_le_of_le (by omega) hn)

/-- Strict monotonicity across all dyadic intervals above `2^n` (`n ≥ 9`):
if `x > 2^n`, then `f x < f (2^n)`. -/
theorem f_lt_of_gt_two_pow {n : ℕ} (hn : 9 ≤ n) {x : ℝ} (hx : (2 : ℝ) ^ n < x) :
    BKLNW.v2.f x < BKLNW.v2.f ((2 : ℝ) ^ n) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  set m := ⌊Real.log x / Real.log 2⌋₊
  have hnm : n ≤ m := Nat.le_floor <| (le_div_iff₀ hlog2).mpr <| by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hx.le
  have hx1 : (1 : ℝ) ≤ x := (one_le_pow₀ one_le_two).trans hx.le
  have ⟨hx_lo, hx_hi⟩ := two_pow_floor_le_and_lt hx1
  rcases hnm.eq_or_lt with hEq | hlt
  · change x < (2 : ℝ) ^ (m + 1) at hx_hi
    rw [← hEq] at hx_hi
    have h2n_lt : (2 : ℝ) ^ n < (2 : ℝ) ^ (n + 1) :=
      pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self n)
    exact f_strictAntiOn_dyadic n (by omega) ⟨le_rfl, h2n_lt⟩ ⟨hx.le, hx_hi⟩ hx
  · have hfx : BKLNW.v2.f x ≤ BKLNW.v2.f ((2 : ℝ) ^ m) := by
      rcases hx_lo.eq_or_lt with hEq | hlt_x
      · rw [← hEq]
      · have h2m_lt : (2 : ℝ) ^ m < (2 : ℝ) ^ (m + 1) :=
          pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self m)
        exact (f_strictAntiOn_dyadic m (by omega) ⟨le_rfl, h2m_lt⟩ ⟨hx_lo, hx_hi⟩ hlt_x).le
    calc BKLNW.v2.f x
        ≤ BKLNW.v2.f ((2 : ℝ) ^ m) := hfx
      _ ≤ BKLNW.v2.f ((2 : ℝ) ^ (n + 1)) := f_two_pow_le_of_le (by omega) hlt
      _ < BKLNW.v2.f ((2 : ℝ) ^ n) := f_two_pow_succ_lt n hn

end BKLNW.v2.Solution
