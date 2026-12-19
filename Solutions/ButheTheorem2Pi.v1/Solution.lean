/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Nodes.BKLNW.v2.Conclusions
import IEANTN.Nodes.Buthe.v4.Conclusions
import IEANTN.Nodes.ButheNumerics.v1.Conclusions
import IEANTN.Nodes.ButheTheorem2Pi.v1.Conclusions
import Mathlib.Analysis.Complex.ExponentialBounds
import PrimesCert
import LogIntegralCert

/-!
# Solution to `ButheTheorem2Pi.v1`

Proves `ButheTheorem2Pi.v1.challenge_theorem_2_li_minus_pi`:
for every real `x ∈ [2, 10¹⁹]`,
`li(x) − π(x) ≤ (√x / log x) (1.95 + 3.9 / log x + 19.5 / (log x)²)`.

The proof splits `[2, 10¹⁹]` into four regimes:
0. `[2, 10⁷]`: directly from `ButheNumerics.v1.li_minus_pi_below_1e7`.
1. `[10⁷, 1.44 · 10⁷]`: `li_sub_pi_le_G3` + `ButheNumerics.v1.eq_6_2` + kernel-checked
   `θ(√x) ≤ 0.990 √x` and `∑_{k=3}^{23} θ(x^{1/k}) ≤ 536 log 2 ≤ 372`.
2. `[1.44 · 10⁷, e²²]`: `li_sub_pi_le_G3` + `ButheNumerics.v1.eq_6_2` + Comparator-verified
   `BKLNW.v2.corollary_5_1` at `b = 16` (`a₂ 16 ≤ 1.77`).
3. `[e²², 10¹⁹]`: `li_sub_pi_le_G3` + `Buthe.v4.theorem_2_theta` (`(x − θ(x))/√x ≤ 1.94`).
-/

namespace ButheTheorem2PiSol

open Real IEANTN
open scoped Chebyshev

/-! ### Elementary `exp` / `log` / `rpow` bounds -/

private lemma exp_ge_taylor5' {r : ℝ} (hr : 0 ≤ r) :
    1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 ≤ Real.exp r := by
  have h := Real.sum_le_exp_of_nonneg hr 5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  simp only [Nat.factorial] at h
  norm_num at h
  linarith

private lemma exp_neg_le_taylor4_pow4 {r : ℝ} (hr : 0 ≤ r) :
    Real.exp (-r) ≤ (1 + (r / 4) + (r / 4) ^ 2 / 2 + (r / 4) ^ 3 / 6 + (r / 4) ^ 4 / 24)⁻¹ ^ 4 := by
  have hq : 0 ≤ r / 4 := by linarith
  have h4 := exp_ge_taylor5' hq
  have hpos : 0 < 1 + r / 4 + (r / 4) ^ 2 / 2 + (r / 4) ^ 3 / 6 + (r / 4) ^ 4 / 24 := by positivity
  have hinv : (Real.exp (r / 4))⁻¹ ≤
      (1 + r / 4 + (r / 4) ^ 2 / 2 + (r / 4) ^ 3 / 6 + (r / 4) ^ 4 / 24)⁻¹ :=
    inv_anti₀ hpos h4
  have hpow : ((Real.exp (r / 4))⁻¹) ^ 4 ≤
      ((1 + r / 4 + (r / 4) ^ 2 / 2 + (r / 4) ^ 3 / 6 + (r / 4) ^ 4 / 24)⁻¹) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hinv 4
  have heq : Real.exp (-r) = ((Real.exp (r / 4))⁻¹) ^ 4 := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1; ring
  rw [heq]
  exact hpow

private lemma exp_le_pow_nat (n : ℕ) : Real.exp (n : ℝ) ≤ (2.7182818286 : ℝ) ^ n := by
  have heq : Real.exp (n : ℝ) = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
  rw [heq]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le n

private lemma exp_ge_pow_nat (n : ℕ) : (2.7182818283 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
  have heq : Real.exp (n : ℝ) = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
  rw [heq]
  exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le n

private lemma exp_le_taylor5_unit' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Real.exp r ≤ 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 * (6 / 5 / 120) := by
  have hbd := Real.exp_bound (x := r) (n := 5) (by rw [abs_of_nonneg hr0]; exact hr1) (by norm_num)
  have hle := (abs_sub_le_iff.mp hbd).1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hle
  simp only [Nat.factorial] at hle
  rw [abs_of_nonneg hr0] at hle
  norm_num at hle
  linarith

private lemma log_1e7_ge : (16.118 : ℝ) ≤ Real.log ((10 : ℝ) ^ (7 : ℕ)) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  rw [show (16.118 : ℝ) = (16 : ℕ) + 0.118 by norm_num, Real.exp_add]
  have h1 := exp_le_pow_nat 16
  have h2 := exp_le_taylor5_unit' (r := 0.118) (by norm_num) (by norm_num)
  calc Real.exp (16 : ℕ) * Real.exp 0.118
      ≤ (2.7182818286 : ℝ) ^ 16 *
          (1 + 0.118 + 0.118 ^ 2 / 2 + 0.118 ^ 3 / 6 + 0.118 ^ 4 / 24 + 0.118 ^ 5 * (6 / 5 / 120)) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ ≤ (10 : ℝ) ^ (7 : ℕ) := by norm_num

private lemma log_144e5_ge : (16.48 : ℝ) ≤ Real.log (1.44e7 : ℝ) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  rw [show (16.48 : ℝ) = (16 : ℕ) + 0.48 by norm_num, Real.exp_add]
  have h1 := exp_le_pow_nat 16
  have h2 := exp_le_taylor5_unit' (r := 0.48) (by norm_num) (by norm_num)
  calc Real.exp (16 : ℕ) * Real.exp 0.48
      ≤ (2.7182818286 : ℝ) ^ 16 *
          (1 + 0.48 + 0.48 ^ 2 / 2 + 0.48 ^ 3 / 6 + 0.48 ^ 4 / 24 + 0.48 ^ 5 * (6 / 5 / 120)) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ ≤ 1.44e7 := by norm_num

private lemma exp_16_le_144e5 : Real.exp 16 ≤ (1.44e7 : ℝ) := by
  have h := exp_le_pow_nat 16
  have hnum : (2.7182818286 : ℝ) ^ 16 ≤ 1.44e7 := by norm_num
  exact (by simpa using h : Real.exp 16 ≤ (2.7182818286 : ℝ) ^ 16).trans hnum

private lemma exp_22_le_5e10 : Real.exp 22 ≤ 5 * (10 : ℝ) ^ (10 : ℕ) := by
  have h := exp_le_pow_nat 22
  have hnum : (2.7182818286 : ℝ) ^ 22 ≤ 5 * (10 : ℝ) ^ (10 : ℕ) := by norm_num
  exact (by simpa using h : Real.exp 22 ≤ (2.7182818286 : ℝ) ^ 22).trans hnum

/-! ### Certified bound `BKLNW.v2.a₂ 16 ≤ 1.77` -/

private lemma rpow_le_of_log_ge {x b : ℝ} (hx : 0 < x) (hb : b ≤ Real.log x) {k : ℕ} (hk : 3 ≤ k) :
    x ^ ((1 : ℝ) / (k : ℝ) - 1 / 3) ≤
      Real.exp (-(b * (1 / 3 - 1 / (k : ℝ)))) := by
  rw [Real.rpow_def_of_pos hx]
  refine Real.exp_le_exp.mpr ?_
  have hk_ge : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdiff : 0 ≤ 1 / 3 - 1 / (k : ℝ) := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by norm_num) hk_ge
  have hmul : b * (1 / 3 - 1 / (k : ℝ)) ≤ Real.log x * (1 / 3 - 1 / (k : ℝ)) :=
    mul_le_mul_of_nonneg_right hb hdiff
  linarith

private lemma bklnw_term_le {x b : ℝ} (hx : 0 < x) (hb0 : 0 ≤ b) (hb : b ≤ Real.log x)
    {k : ℕ} (hk : 3 ≤ k) :
    x ^ ((1 : ℝ) / (k : ℝ) - 1 / 3) ≤
      (let r := b * (1 / 3 - 1 / (k : ℝ))
       (1 + (r / 4) + (r / 4) ^ 2 / 2 + (r / 4) ^ 3 / 6 + (r / 4) ^ 4 / 24)⁻¹ ^ 4) := by
  have hk_ge : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hr : 0 ≤ b * (1 / 3 - 1 / (k : ℝ)) := by
    refine mul_nonneg hb0 ?_
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by norm_num) hk_ge
  exact (rpow_le_of_log_ge hx hb hk).trans (exp_neg_le_taylor4_pow4 hr)

private lemma floor_16_div_log_two : ⌊(16 : ℝ) / Real.log 2⌋₊ = 23 := by
  rw [Nat.floor_eq_iff (div_nonneg (by norm_num) (Real.log_pos (by norm_num)).le)]
  have hl_lo := Real.log_two_gt_d9
  have hl_hi := Real.log_two_lt_d9
  have hl_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [le_div_iff₀ hl_pos]; norm_num; linarith
  · rw [div_lt_iff₀ hl_pos]; norm_num; linarith

private lemma bklnw_f_exp_16_le : BKLNW.v2.f (Real.exp 16) ≤ 1.768 := by
  unfold BKLNW.v2.f
  rw [Real.log_exp, floor_16_div_log_two]
  have hsum : ∑ k ∈ Finset.Icc (3 : ℕ) 23, (Real.exp 16) ^ ((1 : ℝ) / (k : ℝ) - 1 / 3)
      ≤ ∑ k ∈ Finset.Icc (3 : ℕ) 23,
          (let r := (16 : ℝ) * (1 / 3 - 1 / (k : ℝ))
           (1 + (r / 4) + (r / 4) ^ 2 / 2 + (r / 4) ^ 3 / 6 + (r / 4) ^ 4 / 24)⁻¹ ^ 4) := by
    refine Finset.sum_le_sum fun k hk => ?_
    exact bklnw_term_le (Real.exp_pos 16) (by norm_num) (by rw [Real.log_exp]) (Finset.mem_Icc.mp hk).1
  refine hsum.trans ?_
  have hIcc : Finset.Icc (3 : ℕ) 23 =
      {3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23} := by decide
  rw [hIcc]
  dsimp only
  norm_num

private lemma bklnw_f_pow2_24_le : BKLNW.v2.f ((2 : ℝ) ^ (24 : ℕ)) ≤ 1.768 := by
  unfold BKLNW.v2.f
  have hfl : ⌊Real.log ((2 : ℝ) ^ (24 : ℕ)) / Real.log 2⌋₊ = 24 := by
    rw [Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
    norm_num
  rw [hfl]
  have hlog_ge : (16.6355 : ℝ) ≤ Real.log ((2 : ℝ) ^ (24 : ℕ)) := by
    rw [Real.log_pow]; push_cast; linarith [Real.log_two_gt_d9]
  have hsum : ∑ k ∈ Finset.Icc (3 : ℕ) 24, ((2 : ℝ) ^ (24 : ℕ)) ^ ((1 : ℝ) / (k : ℝ) - 1 / 3)
      ≤ ∑ k ∈ Finset.Icc (3 : ℕ) 24,
          (let r := (16.6355 : ℝ) * (1 / 3 - 1 / (k : ℝ))
           (1 + (r / 4) + (r / 4) ^ 2 / 2 + (r / 4) ^ 3 / 6 + (r / 4) ^ 4 / 24)⁻¹ ^ 4) := by
    refine Finset.sum_le_sum fun k hk => ?_
    exact bklnw_term_le (by positivity) (by norm_num) hlog_ge (Finset.mem_Icc.mp hk).1
  refine hsum.trans ?_
  have hIcc : Finset.Icc (3 : ℕ) 24 =
      {3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24} := by decide
  rw [hIcc]
  dsimp only
  norm_num

private lemma bklnw_a2_16_le : BKLNW.v2.a₂ 16 ≤ 1.77 := by
  unfold BKLNW.v2.a₂
  rw [floor_16_div_log_two]
  have hmax : max (BKLNW.v2.f (Real.exp 16)) (BKLNW.v2.f ((2 : ℝ) ^ (23 + 1))) ≤ 1.768 :=
    max_le bklnw_f_exp_16_le bklnw_f_pow2_24_le
  linarith

/-! ### Regime 1: `x ∈ [10⁷, 1.44 · 10⁷]` -/

private lemma rpow_inv_le_of_pow {x c : ℝ} {k : ℕ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hk : 0 < k)
    (h : x ≤ c ^ k) : x ^ ((1 : ℝ) / (k : ℝ)) ≤ c := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  calc x ^ ((1 : ℝ) / (k : ℝ))
      ≤ (c ^ k) ^ ((1 : ℝ) / (k : ℝ)) := Real.rpow_le_rpow hx h (by positivity)
    _ = c := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc, mul_one_div_cancel hkR.ne', Real.rpow_one]

private lemma psi_sub_theta_regime1 {x : ℝ} (hx1 : (10 : ℝ) ^ (7 : ℕ) ≤ x) (hx2 : x ≤ 1.44e7) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 0.990 * √x + 372 := by
  have hx0 : 0 ≤ x := by linarith
  have hfl : ⌊Real.log x / Real.log 2⌋₊ ≤ 23 := by
    have hlt_24 : ⌊Real.log x / Real.log 2⌋₊ < 24 := by
      rw [Nat.floor_lt (div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos (by norm_num)).le)]
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [div_lt_iff₀ hl2]
      have hlt : x < (2 : ℝ) ^ (24 : ℕ) := by norm_num at hx2 ⊢; linarith
      have hlog := Real.log_lt_log (by linarith) hlt
      rw [Real.log_pow] at hlog
      push_cast at hlog ⊢
      linarith
    omega
  have hpsi := Chebyshev.psi_eq_theta_add_sum_theta' (by linarith : (2 : ℝ) ≤ x) hfl
  have hIcc : Finset.Icc (2 : ℕ) 23 =
      insert 2 {3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23} := by
    decide
  rw [hIcc, Finset.sum_insert (by decide)] at hpsi
  have hsqrt_eq : x ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) = √x := by
    rw [Real.sqrt_eq_rpow]; norm_num
  have hsqrt_lo : (3162 : ℝ) ≤ √x := by
    rw [Real.le_sqrt (by norm_num) hx0]; norm_num at hx1 ⊢; linarith
  have hsqrt_hi : √x ≤ 3800 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num at hx2 ⊢; linarith
  have h2 : Chebyshev.theta (x ^ ((1 : ℝ) / ((2 : ℕ) : ℝ))) ≤ 0.990 * √x := by
    rw [hsqrt_eq]
    exact theta_le_990_on_Icc hsqrt_lo hsqrt_hi
  have h3 : Chebyshev.theta (x ^ ((1 : ℝ) / ((3 : ℕ) : ℝ))) ≤ 327 * log 2 :=
    theta_le_of_le_244 (rpow_inv_le_of_pow hx0 (by norm_num) (by omega) (by linarith [show (1.44e7 : ℝ) ≤ 244 ^ 3 by norm_num]))
  have h4 : Chebyshev.theta (x ^ ((1 : ℝ) / ((4 : ℕ) : ℝ))) ≤ 77 * log 2 :=
    theta_le_of_le_62 (rpow_inv_le_of_pow hx0 (by norm_num) (by omega) (by linarith [show (1.44e7 : ℝ) ≤ 62 ^ 4 by norm_num]))
  have h5 : Chebyshev.theta (x ^ ((1 : ℝ) / ((5 : ℕ) : ℝ))) ≤ 28 * log 2 :=
    theta_le_of_le_28 (rpow_inv_le_of_pow hx0 (by norm_num) (by omega) (by linarith [show (1.44e7 : ℝ) ≤ 28 ^ 5 by norm_num]))
  have h6 : Chebyshev.theta (x ^ ((1 : ℝ) / ((6 : ℕ) : ℝ))) ≤ 15 * log 2 :=
    theta_le_of_le_16 (rpow_inv_le_of_pow hx0 (by norm_num) (by omega) (by linarith [show (1.44e7 : ℝ) ≤ 16 ^ 6 by norm_num]))
  have h7 : Chebyshev.theta (x ^ ((1 : ℝ) / ((7 : ℕ) : ℝ))) ≤ 12 * log 2 :=
    theta_le_of_le_11 (rpow_inv_le_of_pow hx0 (by norm_num) (by omega) (by linarith [show (1.44e7 : ℝ) ≤ 11 ^ 7 by norm_num]))
  have h8 : Chebyshev.theta (x ^ ((1 : ℝ) / ((8 : ℕ) : ℝ))) ≤ 12 * log 2 :=
    theta_le_of_le_11 (rpow_inv_le_of_pow hx0 (by norm_num) (by omega) (by linarith [show (1.44e7 : ℝ) ≤ 11 ^ 8 by norm_num]))
  have h9 : Chebyshev.theta (x ^ ((1 : ℝ) / ((9 : ℕ) : ℝ))) ≤ 8 * log 2 :=
    theta_le_of_le_7 (rpow_inv_le_of_pow hx0 (by norm_num) (by omega) (by linarith [show (1.44e7 : ℝ) ≤ 7 ^ 9 by norm_num]))
  have h10 : Chebyshev.theta (x ^ ((1 : ℝ) / ((10 : ℕ) : ℝ))) ≤ 8 * log 2 :=
    theta_le_of_le_7 (rpow_inv_le_of_pow hx0 (by norm_num) (by omega) (by linarith [show (1.44e7 : ℝ) ≤ 7 ^ 10 by norm_num]))
  have h11 : Chebyshev.theta (x ^ ((1 : ℝ) / ((11 : ℕ) : ℝ))) ≤ 5 * log 2 :=
    theta_le_of_le_5 (rpow_inv_le_of_pow hx0 (by norm_num) (by omega) (by linarith [show (1.44e7 : ℝ) ≤ 5 ^ 11 by norm_num]))
  have h12 : Chebyshev.theta (x ^ ((1 : ℝ) / ((12 : ℕ) : ℝ))) ≤ 5 * log 2 :=
    theta_le_of_le_5 (rpow_inv_le_of_pow hx0 (by norm_num) (by omega) (by linarith [show (1.44e7 : ℝ) ≤ 5 ^ 12 by norm_num]))
  have h13 : Chebyshev.theta (x ^ ((1 : ℝ) / ((13 : ℕ) : ℝ))) ≤ 5 * log 2 :=
    theta_le_of_le_5 (rpow_inv_le_of_pow hx0 (by norm_num) (by omega) (by linarith [show (1.44e7 : ℝ) ≤ 5 ^ 13 by norm_num]))
  have h14 : Chebyshev.theta (x ^ ((1 : ℝ) / ((14 : ℕ) : ℝ))) ≤ 5 * log 2 :=
    theta_le_of_le_5 (rpow_inv_le_of_pow hx0 (by norm_num) (by omega) (by linarith [show (1.44e7 : ℝ) ≤ 5 ^ 14 by norm_num]))
  have h15 : Chebyshev.theta (x ^ ((1 : ℝ) / ((15 : ℕ) : ℝ))) ≤ 5 * log 2 :=
    theta_le_of_le_5 (rpow_inv_le_of_pow hx0 (by norm_num) (by omega) (by linarith [show (1.44e7 : ℝ) ≤ 5 ^ 15 by norm_num]))
  have h16 : Chebyshev.theta (x ^ ((1 : ℝ) / ((16 : ℕ) : ℝ))) ≤ 3 * log 2 :=
    theta_le_of_le_3 (rpow_inv_le_of_pow hx0 (by norm_num) (by omega) (by linarith [show (1.44e7 : ℝ) ≤ 3 ^ 16 by norm_num]))
  have h17 : Chebyshev.theta (x ^ ((1 : ℝ) / ((17 : ℕ) : ℝ))) ≤ 3 * log 2 :=
    theta_le_of_le_3 (rpow_inv_le_of_pow hx0 (by norm_num) (by omega) (by linarith [show (1.44e7 : ℝ) ≤ 3 ^ 17 by norm_num]))
  have h18 : Chebyshev.theta (x ^ ((1 : ℝ) / ((18 : ℕ) : ℝ))) ≤ 3 * log 2 :=
    theta_le_of_le_3 (rpow_inv_le_of_pow hx0 (by norm_num) (by omega) (by linarith [show (1.44e7 : ℝ) ≤ 3 ^ 18 by norm_num]))
  have h19 : Chebyshev.theta (x ^ ((1 : ℝ) / ((19 : ℕ) : ℝ))) ≤ 3 * log 2 :=
    theta_le_of_le_3 (rpow_inv_le_of_pow hx0 (by norm_num) (by omega) (by linarith [show (1.44e7 : ℝ) ≤ 3 ^ 19 by norm_num]))
  have h20 : Chebyshev.theta (x ^ ((1 : ℝ) / ((20 : ℕ) : ℝ))) ≤ 3 * log 2 :=
    theta_le_of_le_3 (rpow_inv_le_of_pow hx0 (by norm_num) (by omega) (by linarith [show (1.44e7 : ℝ) ≤ 3 ^ 20 by norm_num]))
  have h21 : Chebyshev.theta (x ^ ((1 : ℝ) / ((21 : ℕ) : ℝ))) ≤ 3 * log 2 :=
    theta_le_of_le_3 (rpow_inv_le_of_pow hx0 (by norm_num) (by omega) (by linarith [show (1.44e7 : ℝ) ≤ 3 ^ 21 by norm_num]))
  have h22 : Chebyshev.theta (x ^ ((1 : ℝ) / ((22 : ℕ) : ℝ))) ≤ 3 * log 2 :=
    theta_le_of_le_3 (rpow_inv_le_of_pow hx0 (by norm_num) (by omega) (by linarith [show (1.44e7 : ℝ) ≤ 3 ^ 22 by norm_num]))
  have h23 : Chebyshev.theta (x ^ ((1 : ℝ) / ((23 : ℕ) : ℝ))) ≤ 3 * log 2 :=
    theta_le_of_le_3 (rpow_inv_le_of_pow hx0 (by norm_num) (by omega) (by linarith [show (1.44e7 : ℝ) ≤ 3 ^ 23 by norm_num]))
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true] at hpsi
  have hl2 := Real.log_two_lt_d9
  linarith

/-! ### Cubic polynomial closures in `L = log x` -/

private lemma cubic_of_ge {L L0 c : ℝ} (hL0 : 0 ≤ L0) (hL : L0 ≤ L) (hc : c ≤ 1.95)
    (hval : 186.24 ≤ (1.95 - c) * L0 ^ 3 + 0.02 * L0 ^ 2 + 3.98 * L0) :
    186.24 ≤ (1.95 - c) * L ^ 3 + 0.02 * L ^ 2 + 3.98 * L := by
  have h2 : L0 ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hL0 hL 2
  have h3 : L0 ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hL0 hL 3
  have h3' : (1.95 - c) * L0 ^ 3 ≤ (1.95 - c) * L ^ 3 :=
    mul_le_mul_of_nonneg_left h3 (by linarith)
  linarith

private lemma close_of_cubic {x : ℝ} (c : ℝ) (hx : 1 < x)
    (hmaster : (li x - primeCounting x) / (√x / log x) ≤
      c + 3.88 / log x + 15.52 / log x ^ 2 + 186.24 / log x ^ 3)
    (hcubic : 186.24 ≤ (1.95 - c) * log x ^ 3 + 0.02 * log x ^ 2 + 3.98 * log x) :
    li x - primeCounting x ≤
      √x / log x * (1.95 + 3.9 / log x + 19.5 / log x ^ 2) := by
  have hxpos : 0 < x := by linarith
  have hspos : 0 < √x := Real.sqrt_pos.mpr hxpos
  have hlpos : 0 < log x := Real.log_pos hx
  have hqpos : 0 < √x / log x := div_pos hspos hlpos
  rw [← div_le_iff₀' hqpos]
  refine hmaster.trans ?_
  have hdiff : (1.95 + 3.9 / log x + 19.5 / log x ^ 2) -
      (c + 3.88 / log x + 15.52 / log x ^ 2 + 186.24 / log x ^ 3) =
      ((1.95 - c) * log x ^ 3 + 0.02 * log x ^ 2 + 3.98 * log x - 186.24) / log x ^ 3 := by
    field_simp
    ring
  have hnonneg : 0 ≤ (1.95 + 3.9 / log x + 19.5 / log x ^ 2) -
      (c + 3.88 / log x + 15.52 / log x ^ 2 + 186.24 / log x ^ 3) := by
    rw [hdiff]
    exact div_nonneg (by linarith) (by positivity)
  linarith

private lemma main_theorem
    (h_below : ButheNumerics.v1.li_minus_pi_below_1e7)
    (h_v4 : Buthe.v4.theorem_2_theta)
    (h_eq62 : ButheNumerics.v1.eq_6_2)
    (h_bklnw : BKLNW.v2.corollary_5_1) :
    ButheTheorem2Pi.v1.theorem_2_li_minus_pi := by
  intro x hx2 hx19
  -- Regime 0: x ∈ [2, 10⁷]
  rcases le_or_gt x ((10 : ℝ) ^ (7 : ℕ)) with h0 | h0
  · have h := h_below x hx2 h0
    simpa [IEANTN.margin] using h
  have hx1e7 : (10 : ℝ) ^ (7 : ℕ) ≤ x := h0.le
  have hx1 : (1 : ℝ) < x := by linarith
  have hxpos : 0 < x := by linarith
  have hspos : 0 < √x := Real.sqrt_pos.mpr hxpos
  have hmaster := li_sub_pi_le_G3 h_v4 hx1e7 hx19
  -- Split [10⁷, 10¹⁹] at 1.44e7 and exp 22
  rcases le_or_gt x (1.44e7 : ℝ) with h1 | h1
  · -- Regime 1: x ∈ [10⁷, 1.44e7]
    have heq62 := (h_eq62 x (by linarith) (by norm_num at h1 ⊢; linarith)).2
    have hpsi_th := psi_sub_theta_regime1 hx1e7 h1
    have hsqrt_lo : (3162 : ℝ) ≤ √x := by
      rw [Real.le_sqrt (by norm_num) hxpos.le]; norm_num at hx1e7 ⊢; linarith
    have h372 : 372 / √x ≤ 372 / 3162 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt_lo
    have hcx : (x - Chebyshev.theta x) / √x ≤ 1.9177 := by
      have h1' : (x - Chebyshev.theta x) / √x =
          (x - Chebyshev.psi x) / √x + (Chebyshev.psi x - Chebyshev.theta x) / √x := by ring
      have h2' : (Chebyshev.psi x - Chebyshev.theta x) / √x ≤ 0.990 + 372 / √x := by
        rw [div_le_iff₀ hspos]
        calc Chebyshev.psi x - Chebyshev.theta x ≤ 0.990 * √x + 372 := hpsi_th
          _ = (0.990 + 372 / √x) * √x := by field_simp
      linarith
    have hL : (16.118 : ℝ) ≤ Real.log x := log_1e7_ge.trans (Real.log_le_log (by norm_num) hx1e7)
    refine close_of_cubic 1.9177 hx1 (hmaster.trans (by linarith)) ?_
    exact cubic_of_ge (by norm_num) hL (by norm_num) (by norm_num)
  · rcases le_or_gt x (Real.exp 22) with h2 | h2
    · -- Regime 2: x ∈ (1.44e7, exp 22]
      have hx_le_5e10 : x ≤ 5 * (10 : ℝ) ^ (10 : ℕ) := h2.trans exp_22_le_5e10
      have heq62 := (h_eq62 x (by linarith) hx_le_5e10).2
      have hlog10 : (2 : ℝ) ≤ Real.log 10 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have h := exp_le_pow_nat 2
        have hnum : (2.7182818286 : ℝ) ^ 2 ≤ 10 := by norm_num
        exact (by simpa using h : Real.exp 2 ≤ (2.7182818286 : ℝ) ^ 2).trans hnum
      have hbk := h_bklnw 16 (by norm_num) (by linarith) x (exp_16_le_144e5.trans h1.le)
      have ha2 := bklnw_a2_16_le
      have hx13_pos : 0 < x ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hxpos _
      have hx12_eq : x ^ ((1 : ℝ) / 2) = √x := (Real.sqrt_eq_rpow x).symm
      have hx13_div : x ^ ((1 : ℝ) / 3) / √x ≤ 1 / 15.58 := by
        rw [div_le_div_iff₀ hspos (by norm_num), one_mul]
        have hpow6 : (x ^ ((1 : ℝ) / 3) * 15.58) ^ 6 ≤ (√x) ^ 6 := by
          have h1' : (x ^ ((1 : ℝ) / 3) * 15.58) ^ 6 = 15.58 ^ 6 * (x ^ ((1 : ℝ) / 3)) ^ 6 := by ring
          have h2' : (x ^ ((1 : ℝ) / 3)) ^ 6 = x ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
          have h3' : (√x) ^ 6 = x ^ 3 := by
            have : (√x) ^ 6 = ((√x) ^ 2) ^ 3 := by ring
            rw [this, Real.sq_sqrt hxpos.le]
          rw [h1', h2', h3']
          have h15 : (15.58 : ℝ) ^ 6 ≤ x := (by norm_num : (15.58 : ℝ) ^ 6 ≤ 1.44e7).trans h1.le
          nlinarith [sq_nonneg x]
        exact le_of_pow_le_pow_left₀ (n := 6) (by norm_num) hspos.le hpow6
      have hcx : (x - Chebyshev.theta x) / √x ≤ 1.9237 := by
        have h1' : (x - Chebyshev.theta x) / √x =
            (x - Chebyshev.psi x) / √x + (Chebyshev.psi x - Chebyshev.theta x) / √x := by ring
        have h2' : (Chebyshev.psi x - Chebyshev.theta x) / √x ≤
            (1 + 1.93378e-8) + 1.77 * (x ^ ((1 : ℝ) / 3) / √x) := by
          rw [div_le_iff₀ hspos]
          have hmul : BKLNW.v2.a₂ 16 * x ^ ((1 : ℝ) / 3) ≤ 1.77 * x ^ ((1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right ha2 hx13_pos.le
          have hlt' : Chebyshev.psi x - Chebyshev.theta x ≤ (1 + 1.93378e-8) * √x + 1.77 * x ^ ((1 : ℝ) / 3) := by
            rw [hx12_eq] at hbk; linarith
          refine hlt'.trans_eq ?_
          field_simp
        linarith
      have hL : (16.48 : ℝ) ≤ Real.log x :=
        log_144e5_ge.trans (Real.log_le_log (by norm_num) h1.le)
      refine close_of_cubic 1.9237 hx1 (hmaster.trans (by linarith)) ?_
      exact cubic_of_ge (by norm_num) hL (by norm_num) (by norm_num)
    · -- Regime 3: x ∈ (exp 22, 10¹⁹]
      have hcx : (x - Chebyshev.theta x) / √x ≤ 1.94 := by
        rw [div_le_iff₀ hspos]
        exact h_v4 x (by linarith) hx19
      have hL : (22 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr h2.le
      refine close_of_cubic 1.94 hx1 (hmaster.trans (by linarith)) ?_
      exact cubic_of_ge (by norm_num) hL (by norm_num) (by norm_num)

end ButheTheorem2PiSol

theorem ButheTheorem2Pi.v1.challenge_theorem_2_li_minus_pi
    (buthenumerics_v1_li_minus_pi_below_1e7 : ButheNumerics.v1.li_minus_pi_below_1e7)
    (buthe_v4_theorem_2_theta : Buthe.v4.theorem_2_theta)
    (buthenumerics_v1_eq_6_2 : ButheNumerics.v1.eq_6_2)
    (bklnw_v2_corollary_5_1 : BKLNW.v2.corollary_5_1) :
    ButheTheorem2Pi.v1.theorem_2_li_minus_pi :=
  ButheTheorem2PiSol.main_theorem
    buthenumerics_v1_li_minus_pi_below_1e7
    buthe_v4_theorem_2_theta
    buthenumerics_v1_eq_6_2
    bklnw_v2_corollary_5_1
