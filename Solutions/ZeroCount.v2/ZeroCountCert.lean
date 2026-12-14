/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Nodes.ZeroCount.v1.Conclusions
import IEANTN.Nodes.ZetaZeroLocations.v1.Tables
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Kernel-checked Riemann–von Mangoldt certificate for `ZeroCount.v2`

Certifies, purely by `Nat` fixed-point arithmetic (`decide`, zero `native_decide`) and elementary
inequalities for `Real.log` and `Real.exp`:
1. Monotonicity of `ZeroCount.v1.rvmMain` on `[2π, ∞)` and `|rvmMain t| < 1` on `(0, 2π]`.
2. For each of the 126 zeros `m_k` in `ZetaZeroLocations.v1.ordinates_0_1000.take 126`:
   - `2π ≤ m_k / 10^24 - 10^-20` and `m_k / 10^24 + 10^-20 ≤ 280`,
   - `k < rvmMain (m_k / 10^24 - 10^-20)` and `rvmMain (m_k / 10^24 + 10^-20) < k + 1`.
3. Pairwise separation `m_k + 10^21 < m_{k+1}` for `k < 125`, and `281 * 10^24 < m` for all
   remaining entries of `ordinates_0_1000`.
4. `rvmMain 280 < 127`.
-/

namespace ZeroCountV2Cert

open Real ZeroCount.v1

/-! ### Elementary properties of `rvmMain` -/

lemma rvmMain_eq (t : ℝ) :
    rvmMain t = (t / (2 * π)) * (log (t / (2 * π)) - 1) + 7 / 8 := by
  unfold rvmMain
  ring

/-- On `(0, 2π]`, `|rvmMain t| < 1`. -/
lemma abs_rvmMain_lt_one_of_le_two_pi {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 2 * π) :
    |rvmMain t| < 1 := by
  rw [rvmMain_eq]
  set u := t / (2 * π)
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hu_pos : 0 < u := div_pos ht0 hpi
  have hu_le : u ≤ 1 := (div_le_one hpi).mpr ht
  have hlog_nonpos : log u ≤ 0 := log_nonpos hu_pos.le hu_le
  have hupper : u * (log u - 1) + 7 / 8 < 1 := by
    have : u * (log u - 1) < 0 := mul_neg_of_pos_of_neg hu_pos (by linarith)
    linarith
  have hlower : -1 < u * (log u - 1) + 7 / 8 := by
    have hinv := log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
    rw [log_inv] at hinv
    have hmul : u * (-log u) ≤ u * (u⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left hinv hu_pos.le
    rw [mul_sub, mul_inv_cancel₀ hu_pos.ne', mul_one] at hmul
    linarith
  exact abs_lt.mpr ⟨hlower, hupper⟩

/-- `u ↦ u * (log u - 1)` is monotone on `[1, ∞)`, proved algebraically via `log_le_sub_one_of_pos`. -/
lemma mul_log_sub_one_mono {u₁ u₂ : ℝ} (h1 : 1 ≤ u₁) (h12 : u₁ ≤ u₂) :
    u₁ * (log u₁ - 1) ≤ u₂ * (log u₂ - 1) := by
  have hu1 : 0 < u₁ := by linarith
  have hu2 : 0 < u₂ := by linarith
  have hlog := log_le_sub_one_of_pos (div_pos hu1 hu2)
  rw [log_div hu1.ne' hu2.ne'] at hlog
  have hmul : u₂ * (log u₁ - log u₂) ≤ u₂ * (u₁ / u₂ - 1) :=
    mul_le_mul_of_nonneg_left hlog hu2.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hu2.ne', mul_one] at hmul
  have hlog1 : 0 ≤ log u₁ := log_nonneg h1
  have hprod : 0 ≤ (u₂ - u₁) * log u₁ := mul_nonneg (by linarith) hlog1
  linarith

/-- `rvmMain` is monotone on `[2π, ∞)`. -/
lemma rvmMain_mono {t₁ t₂ : ℝ} (h1 : 2 * π ≤ t₁) (h12 : t₁ ≤ t₂) :
    rvmMain t₁ ≤ rvmMain t₂ := by
  rw [rvmMain_eq, rvmMain_eq]
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hu1 : 1 ≤ t₁ / (2 * π) := (one_le_div hpi).mpr h1
  have hu12 : t₁ / (2 * π) ≤ t₂ / (2 * π) := div_le_div_of_nonneg_right h12 hpi.le
  linarith [mul_log_sub_one_mono hu1 hu12]

/-- Value at `2π`: `rvmMain (2π) = -1/8`. -/
lemma rvmMain_two_pi : rvmMain (2 * π) = -1 / 8 := by
  rw [rvmMain_eq]
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  rw [div_self hpi, log_one]
  ring

/-! ### Fixed-point `Nat` exponential verifier -/

def S : ℕ := 10 ^ 7
def PI_LO : ℕ := 3141592
def PI_HI : ℕ := 3141593

lemma pi_lo_lt_pi : (PI_LO : ℝ) / 10 ^ 6 < π := by
  have h := Real.pi_gt_d6
  unfold PI_LO
  norm_num at h ⊢
  linarith

lemma pi_lt_pi_hi : π < (PI_HI : ℝ) / 10 ^ 6 := by
  have h := Real.pi_lt_d6
  unfold PI_HI
  norm_num at h ⊢
  linarith

private lemma nat_div_le_real_div (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [le_div_iff₀ hb']
  exact_mod_cast Nat.div_mul_le_self a b

private lemma real_div_le_nat_div_add_one (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a / b + 1 : ℕ) : ℝ)) := by
  have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hb']
  have hlt : a < (a / b + 1) * b := by
    have h1 := Nat.div_add_mod a b
    have h2 := Nat.mod_lt a hb
    nlinarith
  exact_mod_cast hlt.le

def sqLo (a : ℕ) : ℕ := (a * a) / S
def sqHi (a : ℕ) : ℕ := (a * a) / S + 1

def expLower16 (y : ℕ) : ℕ :=
  let t2 := (y ^ 2) / (2 * S)
  let t3 := (y ^ 3) / (6 * S ^ 2)
  let t4 := (y ^ 4) / (24 * S ^ 3)
  let t5 := (y ^ 5) / (120 * S ^ 4)
  let f0 := S + y + t2 + t3 + t4 + t5
  sqLo (sqLo (sqLo (sqLo f0)))

def expUpper16 (y : ℕ) : ℕ :=
  let t2 := (y ^ 2) / (2 * S) + 1
  let t3 := (y ^ 3) / (6 * S ^ 2) + 1
  let t4 := (y ^ 4) / (24 * S ^ 3) + 1
  let t5 := (y ^ 5) / (120 * S ^ 4) + 1
  let t6 := (y ^ 6) / (600 * S ^ 5) + 1
  let e0 := S + y + t2 + t3 + t4 + t5 + t6
  sqHi (sqHi (sqHi (sqHi e0)))

private lemma sqLo_sound {a : ℕ} {z : ℝ} (ha : (a : ℝ) / (S : ℝ) ≤ z) :
    ((sqLo a : ℕ) : ℝ) / (S : ℝ) ≤ z ^ 2 := by
  have hS : (0 : ℝ) < (S : ℝ) := by unfold S; positivity
  have h1 : ((sqLo a : ℕ) : ℝ) ≤ ((a * a : ℕ) : ℝ) / (S : ℝ) :=
    nat_div_le_real_div (a * a) S (by unfold S; positivity)
  have h2 : ((sqLo a : ℕ) : ℝ) / (S : ℝ) ≤ ((a : ℝ) / (S : ℝ)) ^ 2 := by
    calc ((sqLo a : ℕ) : ℝ) / (S : ℝ)
        ≤ (((a * a : ℕ) : ℝ) / (S : ℝ)) / (S : ℝ) :=
          div_le_div_of_nonneg_right h1 hS.le
      _ = ((a : ℝ) / (S : ℝ)) ^ 2 := by push_cast; ring
  have ha0 : 0 ≤ (a : ℝ) / (S : ℝ) := by positivity
  exact h2.trans (pow_le_pow_left₀ ha0 ha 2)

private lemma sqHi_sound {a : ℕ} {z : ℝ} (hz : 0 ≤ z) (ha : z ≤ (a : ℝ) / (S : ℝ)) :
    z ^ 2 ≤ ((sqHi a : ℕ) : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := by unfold S; positivity
  have h1 : ((a * a : ℕ) : ℝ) / (S : ℝ) ≤ ((sqHi a : ℕ) : ℝ) :=
    real_div_le_nat_div_add_one (a * a) S (by unfold S; positivity)
  have h2 : ((a : ℝ) / (S : ℝ)) ^ 2 ≤ ((sqHi a : ℕ) : ℝ) / (S : ℝ) := by
    calc ((a : ℝ) / (S : ℝ)) ^ 2
        = (((a * a : ℕ) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
      _ ≤ ((sqHi a : ℕ) : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right h1 hS.le
  exact (pow_le_pow_left₀ hz ha 2).trans h2

lemma expLower16_sound (y : ℕ) :
    ((expLower16 y : ℕ) : ℝ) / (S : ℝ) ≤ Real.exp (16 * ((y : ℝ) / (S : ℝ))) := by
  have hS : (0 : ℝ) < (S : ℝ) := by unfold S; positivity
  set x : ℝ := (y : ℝ) / (S : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hsum := Real.sum_le_exp_of_nonneg hx0 6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero] at hsum
  simp only [Nat.factorial, Nat.cast_one, pow_zero, pow_one, div_one, zero_add]
    at hsum
  have ht2 : (((y ^ 2 / (2 * S) : ℕ) : ℝ)) / (S : ℝ) ≤ x ^ 2 / 2 := by
    have h := nat_div_le_real_div (y ^ 2) (2 * S) (by unfold S; positivity)
    have h' := div_le_div_of_nonneg_right h hS.le
    calc (((y ^ 2 / (2 * S) : ℕ) : ℝ)) / (S : ℝ)
        ≤ (((y ^ 2 : ℕ) : ℝ) / ((2 * S : ℕ) : ℝ)) / (S : ℝ) := h'
      _ = x ^ 2 / 2 := by simp only [x]; push_cast; ring
  have ht3 : (((y ^ 3 / (6 * S ^ 2) : ℕ) : ℝ)) / (S : ℝ) ≤ x ^ 3 / 6 := by
    have h := nat_div_le_real_div (y ^ 3) (6 * S ^ 2) (by unfold S; positivity)
    have h' := div_le_div_of_nonneg_right h hS.le
    calc (((y ^ 3 / (6 * S ^ 2) : ℕ) : ℝ)) / (S : ℝ)
        ≤ (((y ^ 3 : ℕ) : ℝ) / ((6 * S ^ 2 : ℕ) : ℝ)) / (S : ℝ) := h'
      _ = x ^ 3 / 6 := by simp only [x]; push_cast; ring
  have ht4 : (((y ^ 4 / (24 * S ^ 3) : ℕ) : ℝ)) / (S : ℝ) ≤ x ^ 4 / 24 := by
    have h := nat_div_le_real_div (y ^ 4) (24 * S ^ 3) (by unfold S; positivity)
    have h' := div_le_div_of_nonneg_right h hS.le
    calc (((y ^ 4 / (24 * S ^ 3) : ℕ) : ℝ)) / (S : ℝ)
        ≤ (((y ^ 4 : ℕ) : ℝ) / ((24 * S ^ 3 : ℕ) : ℝ)) / (S : ℝ) := h'
      _ = x ^ 4 / 24 := by simp only [x]; push_cast; ring
  have ht5 : (((y ^ 5 / (120 * S ^ 4) : ℕ) : ℝ)) / (S : ℝ) ≤ x ^ 5 / 120 := by
    have h := nat_div_le_real_div (y ^ 5) (120 * S ^ 4) (by unfold S; positivity)
    have h' := div_le_div_of_nonneg_right h hS.le
    calc (((y ^ 5 / (120 * S ^ 4) : ℕ) : ℝ)) / (S : ℝ)
        ≤ (((y ^ 5 : ℕ) : ℝ) / ((120 * S ^ 4 : ℕ) : ℝ)) / (S : ℝ) := h'
      _ = x ^ 5 / 120 := by simp only [x]; push_cast; ring
  set f0 : ℕ :=
    S + y + y ^ 2 / (2 * S) + y ^ 3 / (6 * S ^ 2) + y ^ 4 / (24 * S ^ 3) + y ^ 5 / (120 * S ^ 4)
  have hf0 : ((f0 : ℕ) : ℝ) / (S : ℝ) ≤ Real.exp x := by
    have hsplit : ((f0 : ℕ) : ℝ) / (S : ℝ) =
        1 + x + (((y ^ 2 / (2 * S) : ℕ) : ℝ)) / (S : ℝ) +
          (((y ^ 3 / (6 * S ^ 2) : ℕ) : ℝ)) / (S : ℝ) +
          (((y ^ 4 / (24 * S ^ 3) : ℕ) : ℝ)) / (S : ℝ) +
          (((y ^ 5 / (120 * S ^ 4) : ℕ) : ℝ)) / (S : ℝ) := by
      simp only [f0, x]
      push_cast
      field_simp [hS.ne']
    rw [hsplit]
    linarith
  have h1 := sqLo_sound hf0
  have h2 := sqLo_sound h1
  have h3 := sqLo_sound h2
  have h4 := sqLo_sound h3
  have hexp16 : (((Real.exp x ^ 2) ^ 2) ^ 2) ^ 2 = Real.exp (16 * x) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← Real.exp_nat_mul]
    norm_num
  simpa only [expLower16, f0, hexp16] using h4

lemma expUpper16_sound {y : ℕ} (hy : y ≤ S / 2) :
    Real.exp (16 * ((y : ℝ) / (S : ℝ))) ≤ ((expUpper16 y : ℕ) : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := by unfold S; positivity
  set x : ℝ := (y : ℝ) / (S : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : |x| ≤ 1 := by
    rw [abs_of_nonneg hx0]
    have hy' : (y : ℝ) ≤ (S : ℝ) := by
      have : y ≤ S := le_trans hy (Nat.div_le_self S 2)
      exact_mod_cast this
    exact (div_le_one hS).mpr hy'
  have hb := Real.exp_bound (x := x) (n := 6) hx1 (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero] at hb
  simp only [Nat.factorial, Nat.cast_ofNat, Nat.cast_one, pow_zero, pow_one, div_one, zero_add,
    abs_of_nonneg hx0] at hb
  have hrem : x ^ 6 * ((Nat.succ 6 : ℝ) / (720 * 6)) ≤ x ^ 6 / 600 := by
    have hx6 : 0 ≤ x ^ 6 := by positivity
    norm_num
    linarith
  have hexp_le : Real.exp x ≤
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 600 := by
    have h1 := (abs_sub_le_iff.mp hb).1
    linarith
  have ht2 : x ^ 2 / 2 ≤ (((y ^ 2 / (2 * S) + 1 : ℕ) : ℝ)) / (S : ℝ) := by
    have h := real_div_le_nat_div_add_one (y ^ 2) (2 * S) (by unfold S; positivity)
    have h' := div_le_div_of_nonneg_right h hS.le
    calc x ^ 2 / 2
        = (((y ^ 2 : ℕ) : ℝ) / ((2 * S : ℕ) : ℝ)) / (S : ℝ) := by simp only [x]; push_cast; ring
      _ ≤ (((y ^ 2 / (2 * S) + 1 : ℕ) : ℝ)) / (S : ℝ) := h'
  have ht3 : x ^ 3 / 6 ≤ (((y ^ 3 / (6 * S ^ 2) + 1 : ℕ) : ℝ)) / (S : ℝ) := by
    have h := real_div_le_nat_div_add_one (y ^ 3) (6 * S ^ 2) (by unfold S; positivity)
    have h' := div_le_div_of_nonneg_right h hS.le
    calc x ^ 3 / 6
        = (((y ^ 3 : ℕ) : ℝ) / ((6 * S ^ 2 : ℕ) : ℝ)) / (S : ℝ) := by
          simp only [x]; push_cast; ring
      _ ≤ (((y ^ 3 / (6 * S ^ 2) + 1 : ℕ) : ℝ)) / (S : ℝ) := h'
  have ht4 : x ^ 4 / 24 ≤ (((y ^ 4 / (24 * S ^ 3) + 1 : ℕ) : ℝ)) / (S : ℝ) := by
    have h := real_div_le_nat_div_add_one (y ^ 4) (24 * S ^ 3) (by unfold S; positivity)
    have h' := div_le_div_of_nonneg_right h hS.le
    calc x ^ 4 / 24
        = (((y ^ 4 : ℕ) : ℝ) / ((24 * S ^ 3 : ℕ) : ℝ)) / (S : ℝ) := by
          simp only [x]; push_cast; ring
      _ ≤ (((y ^ 4 / (24 * S ^ 3) + 1 : ℕ) : ℝ)) / (S : ℝ) := h'
  have ht5 : x ^ 5 / 120 ≤ (((y ^ 5 / (120 * S ^ 4) + 1 : ℕ) : ℝ)) / (S : ℝ) := by
    have h := real_div_le_nat_div_add_one (y ^ 5) (120 * S ^ 4) (by unfold S; positivity)
    have h' := div_le_div_of_nonneg_right h hS.le
    calc x ^ 5 / 120
        = (((y ^ 5 : ℕ) : ℝ) / ((120 * S ^ 4 : ℕ) : ℝ)) / (S : ℝ) := by
          simp only [x]; push_cast; ring
      _ ≤ (((y ^ 5 / (120 * S ^ 4) + 1 : ℕ) : ℝ)) / (S : ℝ) := h'
  have ht6 : x ^ 6 / 600 ≤ (((y ^ 6 / (600 * S ^ 5) + 1 : ℕ) : ℝ)) / (S : ℝ) := by
    have h := real_div_le_nat_div_add_one (y ^ 6) (600 * S ^ 5) (by unfold S; positivity)
    have h' := div_le_div_of_nonneg_right h hS.le
    calc x ^ 6 / 600
        = (((y ^ 6 : ℕ) : ℝ) / ((600 * S ^ 5 : ℕ) : ℝ)) / (S : ℝ) := by
          simp only [x]; push_cast; ring
      _ ≤ (((y ^ 6 / (600 * S ^ 5) + 1 : ℕ) : ℝ)) / (S : ℝ) := h'
  set e0 : ℕ :=
    S + y + (y ^ 2 / (2 * S) + 1) + (y ^ 3 / (6 * S ^ 2) + 1) + (y ^ 4 / (24 * S ^ 3) + 1) +
      (y ^ 5 / (120 * S ^ 4) + 1) + (y ^ 6 / (600 * S ^ 5) + 1)
  have he0 : Real.exp x ≤ ((e0 : ℕ) : ℝ) / (S : ℝ) := by
    have hsplit : ((e0 : ℕ) : ℝ) / (S : ℝ) =
        1 + x + (((y ^ 2 / (2 * S) + 1 : ℕ) : ℝ)) / (S : ℝ) +
          (((y ^ 3 / (6 * S ^ 2) + 1 : ℕ) : ℝ)) / (S : ℝ) +
          (((y ^ 4 / (24 * S ^ 3) + 1 : ℕ) : ℝ)) / (S : ℝ) +
          (((y ^ 5 / (120 * S ^ 4) + 1 : ℕ) : ℝ)) / (S : ℝ) +
          (((y ^ 6 / (600 * S ^ 5) + 1 : ℕ) : ℝ)) / (S : ℝ) := by
      simp only [e0, x]
      push_cast
      field_simp [hS.ne']
    rw [hsplit]
    linarith
  have h1 := sqHi_sound (Real.exp_pos x).le he0
  have h2 := sqHi_sound (by positivity) h1
  have h3 := sqHi_sound (by positivity) h2
  have h4 := sqHi_sound (by positivity) h3
  have hexp16 : (((Real.exp x ^ 2) ^ 2) ^ 2) ^ 2 = Real.exp (16 * x) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← Real.exp_nat_mul]
    norm_num
  simpa only [expUpper16, e0, hexp16] using h4

/-! ### Row checker and soundness -/

def checkRow (k m : ℕ) : Bool :=
  let gLo := m / 10 ^ 20 - 1
  let gHi := m / 10 ^ 20 + 2
  let uLo := (gLo * 10 ^ 9) / (2 * PI_HI)
  let uHi := (gHi * 10 ^ 9) / (2 * PI_LO) + 1
  let numL := 8 * uLo + 8 * k * S - 7 * S
  let yHi := (numL * S) / (128 * uLo) + 1
  let numU := 8 * uHi + (8 * k + 1) * S
  let yLo := (numU * S) / (128 * uHi)
  decide (14 * 10 ^ 24 ≤ m) &&
  decide (m + 10 ^ 20 ≤ 280 * 10 ^ 24) &&
  decide (S ≤ uLo) &&
  decide (7 * S < 8 * uLo + 8 * k * S) &&
  decide (yHi ≤ S / 2) &&
  decide (expUpper16 yHi < uLo) &&
  decide (uHi < expLower16 yLo)

lemma checkRow_sound {k m : ℕ} (h : checkRow k m = true) :
    2 * π ≤ (m : ℝ) / 10 ^ 24 - 1 / 10 ^ 20 ∧
    (m : ℝ) / 10 ^ 24 + 1 / 10 ^ 20 ≤ 280 ∧
    (k : ℝ) < rvmMain ((m : ℝ) / 10 ^ 24 - 1 / 10 ^ 20) ∧
    rvmMain ((m : ℝ) / 10 ^ 24 + 1 / 10 ^ 20) < (k : ℝ) + 1 := by
  unfold checkRow at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hm_lo, hm_hi⟩, huLo_ge⟩, hnumL_pos⟩, hyHi_le⟩, hexp_lo⟩, hexp_hi⟩
  set gLo : ℕ := m / 10 ^ 20 - 1
  set gHi : ℕ := m / 10 ^ 20 + 2
  set uLo : ℕ := (gLo * 10 ^ 9) / (2 * PI_HI)
  set uHi : ℕ := (gHi * 10 ^ 9) / (2 * PI_LO) + 1
  set numL : ℕ := 8 * uLo + 8 * k * S - 7 * S
  set yHi : ℕ := (numL * S) / (128 * uLo) + 1
  set numU : ℕ := 8 * uHi + (8 * k + 1) * S
  set yLo : ℕ := (numU * S) / (128 * uHi)
  have hS : (0 : ℝ) < (S : ℝ) := by unfold S; positivity
  have huLo_pos_nat : 0 < uLo := lt_of_lt_of_le (by unfold S; positivity) huLo_ge
  have huLo_pos : (0 : ℝ) < (uLo : ℝ) := Nat.cast_pos.mpr huLo_pos_nat
  have huHi_pos_nat : 0 < uHi := Nat.succ_pos _
  have huHi_pos : (0 : ℝ) < (uHi : ℝ) := Nat.cast_pos.mpr huHi_pos_nat
  -- gLo / 10^4 ≤ m / 10^24 - 1 / 10^20
  have hgLo_le : (gLo : ℝ) / 10 ^ 4 ≤ (m : ℝ) / 10 ^ 24 - 1 / 10 ^ 20 := by
    have h1 : 1 ≤ m / 10 ^ 20 := by omega
    have h2 : gLo * 10 ^ 20 + 10 ^ 20 ≤ m := by
      calc gLo * 10 ^ 20 + 10 ^ 20
          = (gLo + 1) * 10 ^ 20 := by ring
        _ = (m / 10 ^ 20) * 10 ^ 20 := by rw [Nat.sub_add_cancel h1]
        _ ≤ m := Nat.div_mul_le_self m (10 ^ 20)
    have h2' : (gLo : ℝ) * 10 ^ 20 + 10 ^ 20 ≤ (m : ℝ) := by exact_mod_cast h2
    linarith
  -- m / 10^24 + 1 / 10^20 ≤ gHi / 10^4
  have hgHi_ge : (m : ℝ) / 10 ^ 24 + 1 / 10 ^ 20 ≤ (gHi : ℝ) / 10 ^ 4 := by
    have h1 : m < (m / 10 ^ 20 + 1) * 10 ^ 20 := by
      have hd : m % 10 ^ 20 + 10 ^ 20 * (m / 10 ^ 20) = m := Nat.mod_add_div m (10 ^ 20)
      have hm : m % 10 ^ 20 < 10 ^ 20 := Nat.mod_lt m (by norm_num)
      omega
    have h2 : m + 10 ^ 4 ≤ gHi * 10 ^ 20 := by
      have hg : gHi * 10 ^ 20 = (m / 10 ^ 20 + 1) * 10 ^ 20 + 10 ^ 20 := by
        show (m / 10 ^ 20 + 2) * 10 ^ 20 = _; ring
      omega
    have h2' : (m : ℝ) + 10 ^ 4 ≤ (gHi : ℝ) * 10 ^ 20 := by exact_mod_cast h2
    linarith
  -- uLo / S ≤ (m / 10^24 - 1 / 10^20) / (2 * π)
  have huLo_le : (uLo : ℝ) / (S : ℝ) ≤ ((m : ℝ) / 10 ^ 24 - 1 / 10 ^ 20) / (2 * π) := by
    have hdiv := nat_div_le_real_div (gLo * 10 ^ 9) (2 * PI_HI) (by unfold PI_HI; positivity)
    have hpi_hi := pi_lt_pi_hi
    have h1 : (uLo : ℝ) / (S : ℝ) ≤ ((gLo : ℝ) / 10 ^ 4) / (2 * ((PI_HI : ℝ) / 10 ^ 6)) := by
      calc (uLo : ℝ) / (S : ℝ)
          ≤ (((gLo * 10 ^ 9 : ℕ) : ℝ) / ((2 * PI_HI : ℕ) : ℝ)) / (S : ℝ) :=
            div_le_div_of_nonneg_right hdiv hS.le
        _ = ((gLo : ℝ) / 10 ^ 4) / (2 * ((PI_HI : ℝ) / 10 ^ 6)) := by
            unfold S; push_cast; ring
    have h2 : ((gLo : ℝ) / 10 ^ 4) / (2 * ((PI_HI : ℝ) / 10 ^ 6)) ≤
        ((gLo : ℝ) / 10 ^ 4) / (2 * π) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith
    have h3 : ((gLo : ℝ) / 10 ^ 4) / (2 * π) ≤
        ((m : ℝ) / 10 ^ 24 - 1 / 10 ^ 20) / (2 * π) :=
      div_le_div_of_nonneg_right hgLo_le (by positivity)
    exact h1.trans (h2.trans h3)
  -- (m / 10^24 + 1 / 10^20) / (2 * π) ≤ uHi / S
  have huHi_ge : ((m : ℝ) / 10 ^ 24 + 1 / 10 ^ 20) / (2 * π) ≤ (uHi : ℝ) / (S : ℝ) := by
    have hdiv := real_div_le_nat_div_add_one (gHi * 10 ^ 9) (2 * PI_LO) (by unfold PI_LO; positivity)
    have hpi_lo := pi_lo_lt_pi
    have h1 : ((m : ℝ) / 10 ^ 24 + 1 / 10 ^ 20) / (2 * π) ≤
        ((gHi : ℝ) / 10 ^ 4) / (2 * π) :=
      div_le_div_of_nonneg_right hgHi_ge (by positivity)
    have h2 : ((gHi : ℝ) / 10 ^ 4) / (2 * π) ≤
        ((gHi : ℝ) / 10 ^ 4) / (2 * ((PI_LO : ℝ) / 10 ^ 6)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by unfold PI_LO; positivity)
      linarith
    have h3 : ((gHi : ℝ) / 10 ^ 4) / (2 * ((PI_LO : ℝ) / 10 ^ 6)) ≤ (uHi : ℝ) / (S : ℝ) := by
      calc ((gHi : ℝ) / 10 ^ 4) / (2 * ((PI_LO : ℝ) / 10 ^ 6))
          = (((gHi * 10 ^ 9 : ℕ) : ℝ) / ((2 * PI_LO : ℕ) : ℝ)) / (S : ℝ) := by
            unfold S; push_cast; ring
        _ ≤ (uHi : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hdiv hS.le
    exact h1.trans (h2.trans h3)
  have huLo_ge_one : (1 : ℝ) ≤ (uLo : ℝ) / (S : ℝ) := by
    rw [one_le_div hS]
    exact_mod_cast huLo_ge
  have h2pi_le : 2 * π ≤ (m : ℝ) / 10 ^ 24 - 1 / 10 ^ 20 := by
    have h1 : 1 ≤ ((m : ℝ) / 10 ^ 24 - 1 / 10 ^ 20) / (2 * π) := huLo_ge_one.trans huLo_le
    exact (one_le_div (by positivity)).mp h1
  have hm_le_280 : (m : ℝ) / 10 ^ 24 + 1 / 10 ^ 20 ≤ 280 := by
    have hm_hi' : (m : ℝ) + 10 ^ 20 ≤ 280 * 10 ^ 24 := by exact_mod_cast hm_hi
    linarith
  -- Lower bound: k < rvmMain (m / 10^24 - 1 / 10^20)
  have hrvm_lo : (k : ℝ) < rvmMain ((m : ℝ) / 10 ^ 24 - 1 / 10 ^ 20) := by
    rw [rvmMain_eq]
    have hmono := mul_log_sub_one_mono huLo_ge_one huLo_le
    -- It suffices to show k < (uLo / S) * (log (uLo / S) - 1) + 7/8
    have hL_le : 1 + ((k : ℝ) - 7 / 8) / ((uLo : ℝ) / (S : ℝ)) ≤ 16 * ((yHi : ℝ) / (S : ℝ)) := by
      have hdiv := real_div_le_nat_div_add_one (numL * S) (128 * uLo) (by positivity)
      have hnumL_cast : (numL : ℝ) = 8 * (uLo : ℝ) + 8 * (k : ℝ) * (S : ℝ) - 7 * (S : ℝ) := by
        have hsub : 7 * S ≤ 8 * uLo + 8 * k * S := hnumL_pos.le
        have hcast := Nat.cast_sub (R := ℝ) hsub
        simp only [numL]
        rw [hcast]
        push_cast
        ring
      have h1 : ((numL : ℝ) * (S : ℝ)) / (128 * (uLo : ℝ)) ≤ (yHi : ℝ) := by
        simpa only [yHi, Nat.cast_mul, Nat.cast_ofNat] using hdiv
      have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hS.le)
        (by norm_num : (0 : ℝ) ≤ 16)
      have h3 : 16 * (((numL : ℝ) * (S : ℝ)) / (128 * (uLo : ℝ)) / (S : ℝ)) =
          1 + ((k : ℝ) - 7 / 8) / ((uLo : ℝ) / (S : ℝ)) := by
        rw [hnumL_cast]
        field_simp [hS.ne', huLo_pos.ne']
        ring
      linarith
    have hexp_bound : Real.exp (1 + ((k : ℝ) - 7 / 8) / ((uLo : ℝ) / (S : ℝ))) <
        (uLo : ℝ) / (S : ℝ) := by
      calc Real.exp (1 + ((k : ℝ) - 7 / 8) / ((uLo : ℝ) / (S : ℝ)))
          ≤ Real.exp (16 * ((yHi : ℝ) / (S : ℝ))) := Real.exp_le_exp.mpr hL_le
        _ ≤ ((expUpper16 yHi : ℕ) : ℝ) / (S : ℝ) := expUpper16_sound hyHi_le
        _ < (uLo : ℝ) / (S : ℝ) := by
            apply div_lt_div_of_pos_right _ hS
            exact_mod_cast hexp_lo
    have hlog_gt : 1 + ((k : ℝ) - 7 / 8) / ((uLo : ℝ) / (S : ℝ)) <
        log ((uLo : ℝ) / (S : ℝ)) :=
      (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp_bound
    have hmul_gt : ((uLo : ℝ) / (S : ℝ)) * (1 + ((k : ℝ) - 7 / 8) / ((uLo : ℝ) / (S : ℝ))) <
        ((uLo : ℝ) / (S : ℝ)) * log ((uLo : ℝ) / (S : ℝ)) :=
      mul_lt_mul_of_pos_left hlog_gt (by positivity)
    have hsimp : ((uLo : ℝ) / (S : ℝ)) * (1 + ((k : ℝ) - 7 / 8) / ((uLo : ℝ) / (S : ℝ))) =
        (uLo : ℝ) / (S : ℝ) + (k : ℝ) - 7 / 8 := by
      field_simp [hS.ne', huLo_pos.ne']
      ring
    linarith
  -- Upper bound: rvmMain (m / 10^24 + 1 / 10^20) < k + 1
  have hrvm_hi : rvmMain ((m : ℝ) / 10 ^ 24 + 1 / 10 ^ 20) < (k : ℝ) + 1 := by
    rw [rvmMain_eq]
    have h1_le_u : (1 : ℝ) ≤ ((m : ℝ) / 10 ^ 24 + 1 / 10 ^ 20) / (2 * π) := by
      rw [one_le_div (by positivity)]
      linarith
    have hmono := mul_log_sub_one_mono h1_le_u huHi_ge
    have hU_ge : 16 * ((yLo : ℝ) / (S : ℝ)) ≤
        1 + ((k : ℝ) + 1 / 8) / ((uHi : ℝ) / (S : ℝ)) := by
      have hdiv := nat_div_le_real_div (numU * S) (128 * uHi)
        (Nat.mul_pos (by norm_num) huHi_pos_nat)
      have h1 : (yLo : ℝ) ≤ ((numU : ℝ) * (S : ℝ)) / (128 * (uHi : ℝ)) := by
        simpa only [yLo, Nat.cast_mul, Nat.cast_ofNat] using hdiv
      have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hS.le)
        (by norm_num : (0 : ℝ) ≤ 16)
      have h3 : 16 * (((numU : ℝ) * (S : ℝ)) / (128 * (uHi : ℝ)) / (S : ℝ)) =
          1 + ((k : ℝ) + 1 / 8) / ((uHi : ℝ) / (S : ℝ)) := by
        simp only [numU]
        push_cast
        field_simp [hS.ne', huHi_pos.ne']
        ring
      linarith
    have hexp_bound : (uHi : ℝ) / (S : ℝ) <
        Real.exp (1 + ((k : ℝ) + 1 / 8) / ((uHi : ℝ) / (S : ℝ))) := by
      calc (uHi : ℝ) / (S : ℝ)
          < ((expLower16 yLo : ℕ) : ℝ) / (S : ℝ) := by
            apply div_lt_div_of_pos_right _ hS
            exact_mod_cast hexp_hi
        _ ≤ Real.exp (16 * ((yLo : ℝ) / (S : ℝ))) := expLower16_sound yLo
        _ ≤ Real.exp (1 + ((k : ℝ) + 1 / 8) / ((uHi : ℝ) / (S : ℝ))) :=
            Real.exp_le_exp.mpr hU_ge
    have huHi_div_pos : (0 : ℝ) < (uHi : ℝ) / (S : ℝ) := div_pos huHi_pos hS
    have hlog_lt : log ((uHi : ℝ) / (S : ℝ)) <
        1 + ((k : ℝ) + 1 / 8) / ((uHi : ℝ) / (S : ℝ)) :=
      (Real.log_lt_iff_lt_exp huHi_div_pos).mpr hexp_bound
    have hmul_lt : ((uHi : ℝ) / (S : ℝ)) * log ((uHi : ℝ) / (S : ℝ)) <
        ((uHi : ℝ) / (S : ℝ)) * (1 + ((k : ℝ) + 1 / 8) / ((uHi : ℝ) / (S : ℝ))) :=
      mul_lt_mul_of_pos_left hlog_lt huHi_div_pos
    have hsimp : ((uHi : ℝ) / (S : ℝ)) * (1 + ((k : ℝ) + 1 / 8) / ((uHi : ℝ) / (S : ℝ))) =
        (uHi : ℝ) / (S : ℝ) + (k : ℝ) + 1 / 8 := by
      field_simp [hS.ne', huHi_pos.ne']
      ring
    linarith
  exact ⟨h2pi_le, hm_le_280, hrvm_lo, hrvm_hi⟩

/-! ### Top-endpoint certificate `rvmMain 280 < 127` -/

def check280 : Bool :=
  let uHi := (280 * 10 ^ 13) / (2 * PI_LO) + 1
  let numU := 8 * uHi + (8 * 126 + 1) * S
  let yLo := (numU * S) / (128 * uHi)
  decide (uHi < expLower16 yLo)

lemma check280_eq_true : check280 = true := by decide

lemma rvmMain_280_lt_127 : rvmMain 280 < 127 := by
  have h := check280_eq_true
  unfold check280 at h
  simp only [decide_eq_true_eq] at h
  set uHi : ℕ := (280 * 10 ^ 13) / (2 * PI_LO) + 1
  set numU : ℕ := 8 * uHi + (8 * 126 + 1) * S
  set yLo : ℕ := (numU * S) / (128 * uHi)
  have hS : (0 : ℝ) < (S : ℝ) := by unfold S; positivity
  have huHi_pos : (0 : ℝ) < (uHi : ℝ) := by positivity
  have huHi_ge : (280 : ℝ) / (2 * π) ≤ (uHi : ℝ) / (S : ℝ) := by
    have hdiv := real_div_le_nat_div_add_one (280 * 10 ^ 13) (2 * PI_LO)
      (by unfold PI_LO; positivity)
    have hpi_lo := pi_lo_lt_pi
    have h1 : (280 : ℝ) / (2 * π) ≤ (280 : ℝ) / (2 * ((PI_LO : ℝ) / 10 ^ 6)) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by unfold PI_LO; positivity)
      linarith
    have h2 : (280 : ℝ) / (2 * ((PI_LO : ℝ) / 10 ^ 6)) ≤ (uHi : ℝ) / (S : ℝ) := by
      calc (280 : ℝ) / (2 * ((PI_LO : ℝ) / 10 ^ 6))
          = (((280 * 10 ^ 13 : ℕ) : ℝ) / ((2 * PI_LO : ℕ) : ℝ)) / (S : ℝ) := by
            unfold S; push_cast; ring
        _ ≤ (uHi : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hdiv hS.le
    exact h1.trans h2
  have h1_le : (1 : ℝ) ≤ (280 : ℝ) / (2 * π) := by
    rw [one_le_div (by positivity)]
    have := pi_lt_pi_hi
    unfold PI_HI at this
    linarith
  rw [rvmMain_eq]
  have hmono := mul_log_sub_one_mono h1_le huHi_ge
  have hU_ge : 16 * ((yLo : ℝ) / (S : ℝ)) ≤
      1 + ((126 : ℝ) + 1 / 8) / ((uHi : ℝ) / (S : ℝ)) := by
    have hdiv := nat_div_le_real_div (numU * S) (128 * uHi) (by positivity)
    have h1 : (yLo : ℝ) ≤ ((numU : ℝ) * (S : ℝ)) / (128 * (uHi : ℝ)) := by
      simpa only [yLo, Nat.cast_mul, Nat.cast_ofNat] using hdiv
    have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hS.le)
      (by norm_num : (0 : ℝ) ≤ 16)
    have h3 : 16 * (((numU : ℝ) * (S : ℝ)) / (128 * (uHi : ℝ)) / (S : ℝ)) =
        1 + ((126 : ℝ) + 1 / 8) / ((uHi : ℝ) / (S : ℝ)) := by
      simp only [numU]
      push_cast
      field_simp [hS.ne', huHi_pos.ne']
      ring
    linarith
  have hexp_bound : (uHi : ℝ) / (S : ℝ) <
      Real.exp (1 + ((126 : ℝ) + 1 / 8) / ((uHi : ℝ) / (S : ℝ))) := by
    calc (uHi : ℝ) / (S : ℝ)
        < ((expLower16 yLo : ℕ) : ℝ) / (S : ℝ) := by
          apply div_lt_div_of_pos_right _ hS
          exact_mod_cast h
      _ ≤ Real.exp (16 * ((yLo : ℝ) / (S : ℝ))) := expLower16_sound yLo
      _ ≤ Real.exp (1 + ((126 : ℝ) + 1 / 8) / ((uHi : ℝ) / (S : ℝ))) :=
          Real.exp_le_exp.mpr hU_ge
  have hlog_lt : log ((uHi : ℝ) / (S : ℝ)) <
      1 + ((126 : ℝ) + 1 / 8) / ((uHi : ℝ) / (S : ℝ)) :=
    (Real.log_lt_iff_lt_exp (by positivity)).mpr hexp_bound
  have hmul_lt : ((uHi : ℝ) / (S : ℝ)) * log ((uHi : ℝ) / (S : ℝ)) <
      ((uHi : ℝ) / (S : ℝ)) * (1 + ((126 : ℝ) + 1 / 8) / ((uHi : ℝ) / (S : ℝ))) :=
    mul_lt_mul_of_pos_left hlog_lt (by positivity)
  have hsimp : ((uHi : ℝ) / (S : ℝ)) * (1 + ((126 : ℝ) + 1 / 8) / ((uHi : ℝ) / (S : ℝ))) =
      (uHi : ℝ) / (S : ℝ) + (126 : ℝ) + 1 / 8 := by
    field_simp [hS.ne', huHi_pos.ne']
    ring
  linarith

/-! ### Kernel verification of the 126 certified ordinates below `280` -/

def ords280 : List ℕ := ZetaZeroLocations.v1.ordinates_0_1000_a.take 126

lemma ords280_length : ords280.length = 126 := by decide +kernel

/-- Ordinate integer at index `k : Fin 126` in `ords280`. -/
def ordAt (k : Fin 126) : ℕ :=
  ords280[k.val]'(by rw [ords280_length]; exact k.isLt)

def checkRowsAux (k : ℕ) : List ℕ → Bool
  | [] => true
  | m :: ms => checkRow k m && checkRowsAux (k + 1) ms

def checkSepAux : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a + 10 ^ 21 < b) && checkSepAux (b :: rest)

lemma checkRowsAux_eq_true : checkRowsAux 0 ords280 = true := by decide +kernel
lemma checkSepAux_eq_true : checkSepAux ords280 = true := by decide +kernel
lemma checkTailA_eq_true :
    (ZetaZeroLocations.v1.ordinates_0_1000_a.drop 126).all (fun m => decide (281 * 10 ^ 24 < m)) =
      true := by decide +kernel
lemma checkTailB_eq_true :
    ZetaZeroLocations.v1.ordinates_0_1000_b.all (fun m => decide (281 * 10 ^ 24 < m)) =
      true := by decide +kernel
lemma checkTailC_eq_true :
    ZetaZeroLocations.v1.ordinates_0_1000_c.all (fun m => decide (281 * 10 ^ 24 < m)) =
      true := by decide +kernel

private lemma checkRowsAux_getElem {k : ℕ} {L : List ℕ}
    (h : checkRowsAux k L = true) {i : ℕ} (hi : i < L.length) :
    checkRow (k + i) L[i] = true := by
  induction L generalizing k i with
  | nil => simp at hi
  | cons m ms ih =>
    unfold checkRowsAux at h
    simp only [Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have hj : j < ms.length := by simpa using hi
      have := ih h.2 hj
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

private lemma checkSepAux_getElem {L : List ℕ} (h : checkSepAux L = true)
    {i : ℕ} (hi : i + 1 < L.length) :
    L[i] + 10 ^ 21 < L[i + 1] := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases rest with
    | nil => simp at hi
    | cons b rest' =>
      unfold checkSepAux at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      cases i with
      | zero => simpa using h.1
      | succ j =>
        have hj : j + 1 < (b :: rest').length := by simpa using hi
        exact ih h.2 hj

/-- Every entry `k : Fin 126` of `ords280` satisfies all four `checkRow` conclusions. -/
lemma ords280_bounds (k : Fin 126) :
    2 * π ≤ (ordAt k : ℝ) / 10 ^ 24 - 1 / 10 ^ 20 ∧
    (ordAt k : ℝ) / 10 ^ 24 + 1 / 10 ^ 20 ≤ 280 ∧
    (k.val : ℝ) < rvmMain ((ordAt k : ℝ) / 10 ^ 24 - 1 / 10 ^ 20) ∧
    rvmMain ((ordAt k : ℝ) / 10 ^ 24 + 1 / 10 ^ 20) < (k.val : ℝ) + 1 := by
  have hk : k.val < ords280.length := by rw [ords280_length]; exact k.isLt
  have hc := checkRowsAux_getElem checkRowsAux_eq_true (i := k.val) hk
  simpa [ordAt] using checkRow_sound hc

/-- Consecutive entries of `ords280` are separated by more than `10^21` (i.e. `10^-3` in ordinate). -/
lemma ords280_step {i : ℕ} (hi : i + 1 < 126) :
    ordAt ⟨i, Nat.lt_of_succ_lt hi⟩ + 10 ^ 21 < ordAt ⟨i + 1, hi⟩ := by
  have hi' : i + 1 < ords280.length := by rw [ords280_length]; exact hi
  exact checkSepAux_getElem checkSepAux_eq_true hi'

/-- Strict separation for any `i < j < 126`. -/
lemma ords280_sep {i j : Fin 126} (hij : i < j) :
    ordAt i + 10 ^ 21 < ordAt j := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  change i < j at hij
  induction j with
  | zero => omega
  | succ j' ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | rfl
    · have h1 := ih (Nat.lt_of_succ_lt hj) hlt
      have h2 := ords280_step hj
      omega
    · exact ords280_step hj

/-- Every `m ∈ ordinates_0_1000` either appears in `ords280` or satisfies `281 * 10^24 < m`. -/
lemma ordinates_mem_or_gt {m : ℕ}
    (hm : m ∈ ZetaZeroLocations.v1.ordinates_0_1000) :
    m ∈ ords280 ∨ 281 * 10 ^ 24 < m := by
  unfold ZetaZeroLocations.v1.ordinates_0_1000 at hm
  simp only [List.mem_append] at hm
  rcases hm with (ha | hb) | hc
  · have hsplit : ZetaZeroLocations.v1.ordinates_0_1000_a =
        ords280 ++ ZetaZeroLocations.v1.ordinates_0_1000_a.drop 126 := by
      unfold ords280
      exact (List.take_append_drop 126 _).symm
    rw [hsplit, List.mem_append] at ha
    rcases ha with h1 | h2
    · exact Or.inl h1
    · right
      have h := List.all_eq_true.mp checkTailA_eq_true m h2
      simpa using h
  · right
    have h := List.all_eq_true.mp checkTailB_eq_true m hb
    simpa using h
  · right
    have h := List.all_eq_true.mp checkTailC_eq_true m hc
    simpa using h

lemma ordAt_mem (k : Fin 126) : ordAt k ∈ ZetaZeroLocations.v1.ordinates_0_1000 := by
  have hmem : ordAt k ∈ ords280 := List.getElem_mem _
  have hmemA : ordAt k ∈ ZetaZeroLocations.v1.ordinates_0_1000_a := List.mem_of_mem_take hmem
  unfold ZetaZeroLocations.v1.ordinates_0_1000
  simp [hmemA]

end ZeroCountV2Cert
