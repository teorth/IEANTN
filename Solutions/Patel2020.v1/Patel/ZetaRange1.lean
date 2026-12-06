/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenzhuo Zhao
-/
import Patel.Basic
import Patel.EulerMaclaurin

/-!
# Range 1 bound for `‖ζ(1 + it)‖` (`t ≥ 3`)

Proves `Patel.zeta_bound_range1` (`‖ζ(1 + it)‖ ≤ log t` for `t ≥ 3`) and
`Patel.zeta_bound_B3_47_to_81` (`‖ζ(1 + it)‖ ≤ (1 / 2) log t + 1.93` for `47 ≤ t ≤ 81`)
using the `B3` Euler–Maclaurin estimates from `Patel.EulerMaclaurin`.
-/

namespace Patel

open Complex Real
open scoped BigOperators

private lemma norm_B3_boundary_le {N : ℕ} (hN : 1 ≤ N) {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c)
    (hsq : (1 / (2 * (N : ℝ)) + 1 / (12 * (N : ℝ) ^ 2)) ^ 2 +
      (t / (12 * (N : ℝ) ^ 2) - 1 / t) ^ 2 ≤ c ^ 2) :
    ‖(1 / (2 * (N : ℂ)) + 1 / ((t : ℂ) * I) +
      (1 + (t : ℂ) * I) / (12 * (N : ℂ) ^ 2) : ℂ)‖ ≤ c := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : 0 < N).ne'
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have hinvI : (1 : ℂ) / ((t : ℂ) * I) = -(((t : ℝ)⁻¹ : ℝ) : ℂ) * I := by
    rw [div_eq_mul_inv, one_mul, mul_inv, Complex.inv_I]
    push_cast
    ring
  have heq :
      (1 / (2 * (N : ℂ)) + 1 / ((t : ℂ) * I) + (1 + (t : ℂ) * I) / (12 * (N : ℂ) ^ 2)) =
      ((1 / (2 * (N : ℝ)) + 1 / (12 * (N : ℝ) ^ 2) : ℝ) : ℂ) +
      ((t / (12 * (N : ℝ) ^ 2) - 1 / t : ℝ) : ℂ) * I := by
    rw [hinvI]
    push_cast
    field_simp
    ring
  rw [heq, Complex.norm_add_mul_I]
  exact Real.sqrt_le_iff.mpr ⟨hc, hsq⟩

private lemma tail_B3_le_of_le {N : ℕ} (hN : 1 ≤ N) {t b c : ℝ} (ht : 0 < t) (htb : t ≤ b)
    (hc : 0 ≤ c)
    (hpoly : (1 + b ^ 2) * (4 + b ^ 2) * (9 + b ^ 2) ≤ (c * (360 * (N : ℝ) ^ 3)) ^ 2) :
    Real.sqrt (1 + t ^ 2) * Real.sqrt (4 + t ^ 2) * Real.sqrt (9 + t ^ 2) /
      (360 * (N : ℝ) ^ 3) ≤ c := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [div_le_iff₀ (by positivity)]
  have hmul : Real.sqrt (1 + t ^ 2) * Real.sqrt (4 + t ^ 2) * Real.sqrt (9 + t ^ 2) =
      Real.sqrt ((1 + t ^ 2) * (4 + t ^ 2) * (9 + t ^ 2)) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  rw [hmul, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 : 1 + t ^ 2 ≤ 1 + b ^ 2 := by nlinarith
  have h2 : 4 + t ^ 2 ≤ 4 + b ^ 2 := by nlinarith
  have h3 : 9 + t ^ 2 ≤ 9 + b ^ 2 := by nlinarith
  have h12 : (1 + t ^ 2) * (4 + t ^ 2) ≤ (1 + b ^ 2) * (4 + b ^ 2) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have h123 : (1 + t ^ 2) * (4 + t ^ 2) * (9 + t ^ 2) ≤
      (1 + b ^ 2) * (4 + b ^ 2) * (9 + b ^ 2) :=
    mul_le_mul h12 h3 (by positivity) (by positivity)
  exact h123.trans hpoly

private lemma sq_sub_inv_le_of_Icc {a b t K M : ℝ} (ha : 0 < a) (hat : a ≤ t) (htb : t ≤ b)
    (hK : 0 ≤ K) (hlo : -M ≤ K * a - 1 / a) (hhi : K * b - 1 / b ≤ M) :
    (K * t - 1 / t) ^ 2 ≤ M ^ 2 := by
  have ht : 0 < t := ha.trans_le hat
  have hinv_lo : 1 / b ≤ 1 / t := one_div_le_one_div_of_le ht htb
  have hinv_hi : 1 / t ≤ 1 / a := one_div_le_one_div_of_le ha hat
  have hKa : K * a ≤ K * t := mul_le_mul_of_nonneg_left hat hK
  have hKb : K * t ≤ K * b := mul_le_mul_of_nonneg_left htb hK
  have habs : |K * t - 1 / t| ≤ M := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq := sq_le_sq' (abs_le.mp habs).1 (abs_le.mp habs).2
  simpa using hsq

private lemma zeta_bound_N1_interval {t a b cB cT : ℝ} (ha : 0 < a) (hat : a ≤ t) (htb : t ≤ b)
    (hcB : 0 ≤ cB) (hcT : 0 ≤ cT)
    (hbdB : (7 / 12 : ℝ) ^ 2 + (t / 12 - 1 / t) ^ 2 ≤ cB ^ 2)
    (hbdT : (1 + b ^ 2) * (4 + b ^ 2) * (9 + b ^ 2) ≤ (cT * 360) ^ 2) :
    ‖riemannZeta (1 + t * I)‖ ≤ cB + cT := by
  have ht : 0 < t := ha.trans_le hat
  have hsub := norm_riemannZeta_sub_sum_le_B3 (N := 1) (by omega) ht
  have hempty : Finset.Icc 1 (1 - 1) = ∅ := by simp
  rw [hempty, Finset.sum_empty, sub_zero] at hsub
  have hB : ‖(1 / (2 * ((1 : ℕ) : ℂ)) + 1 / ((t : ℂ) * I) +
      (1 + (t : ℂ) * I) / (12 * ((1 : ℕ) : ℂ) ^ 2) : ℂ)‖ ≤ cB := by
    refine norm_B3_boundary_le (N := 1) (by omega) ht hcB ?_
    refine le_trans (le_of_eq ?_) hbdB
    norm_num
  have hT : Real.sqrt (1 + t ^ 2) * Real.sqrt (4 + t ^ 2) * Real.sqrt (9 + t ^ 2) /
      (360 * ((1 : ℕ) : ℝ) ^ 3) ≤ cT := by
    refine tail_B3_le_of_le (N := 1) (by omega) ht htb hcT ?_
    simpa using hbdT
  linarith

private lemma zeta_bound_B3_floor_param {t t₀ α C3 Ctail : ℝ} {N₀ : ℕ}
    (ht₀ : 3 ≤ t₀) (ht : t₀ ≤ t) (hN₀ : 2 ≤ N₀)
    (hN₀_le : (N₀ : ℝ) ≤ t₀ / 3) (hα : 0 < α) (hα_le : α ≤ 1 / 3 - 1 / t₀)
    (hC3 : 0 ≤ C3) (hCtail : 0 ≤ Ctail)
    (hnum3 : 1 / t₀ ^ 2 + 1 ≤ (C3 * (12 * (N₀ : ℝ) * α)) ^ 2)
    (hnum_tail : (1 / t₀ ^ 2 + 1) * (4 / t₀ ^ 2 + 1) * (9 / t₀ ^ 2 + 1) ≤
      (Ctail * (360 * α ^ 3)) ^ 2) :
    ‖riemannZeta (1 + t * I)‖ ≤
      Real.log t + (1 - Real.log (9 / 2)) + 1 / (2 * (N₀ : ℝ)) + 1 / t₀ + C3 + Ctail := by
  let N : ℕ := ⌊t / 3⌋₊
  have ht_pos : 0 < t := by linarith
  have ht₀_pos : 0 < t₀ := by linarith
  have hN_ge_N₀ : N₀ ≤ N := by
    refine Nat.le_floor ?_
    linarith only [ht, hN₀_le]
  have hN_ge_1 : 1 ≤ N := by omega
  have hN_le_t3 : (N : ℝ) ≤ t / 3 := Nat.floor_le (by positivity)
  have hN_ge_αt : α * t ≤ (N : ℝ) := by
    have hlt := Nat.lt_floor_add_one (t / 3)
    have h1 : t / t₀ ≥ 1 := (one_le_div ht₀_pos).2 ht
    have h2 : α * t ≤ (1 / 3 - 1 / t₀) * t := mul_le_mul_of_nonneg_right hα_le ht_pos.le
    have h3 : (1 / 3 - 1 / t₀) * t = t / 3 - t / t₀ := by ring
    linarith only [hlt, h1, h2, h3]
  have hsum_le : ‖∑ n ∈ Finset.Icc 1 (N - 1), (n : ℂ) ^ (-(1 + t * I))‖ ≤
      Real.log t + (1 - Real.log (9 / 2)) := by
    have h1 : ‖∑ n ∈ Finset.Icc 1 (N - 1), (n : ℂ) ^ (-(1 + t * I))‖ ≤
        ∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ)⁻¹ := by
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      simp [Real.rpow_neg_one]
    have hharm := harmonic_le_log_add_half (N := N - 1) (by omega)
    have harg_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) + 1 / 2 := by positivity
    have harg_le : ((N - 1 : ℕ) : ℝ) + 1 / 2 ≤ t / 3 := by
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub hN_ge_1, Nat.cast_one]
      linarith only [hcast, hN_le_t3]
    have hlog_le : Real.log (((N - 1 : ℕ) : ℝ) + 1 / 2) ≤ Real.log (t / 3) :=
      Real.log_le_log harg_pos harg_le
    have hlog_div : Real.log (t / 3) = Real.log t - Real.log 3 :=
      Real.log_div ht_pos.ne' (by norm_num)
    have hlog92 : Real.log (9 / 2) = Real.log 3 + Real.log (3 / 2) := by
      rw [show (9 : ℝ) / 2 = 3 * (3 / 2) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [h1, hharm, hlog_le, hlog_div, hlog92]
  have hcrude := norm_riemannZeta_le_B3_crude hN_ge_1 ht_pos
  have htri : ‖riemannZeta (1 + t * I)‖ ≤
      ‖riemannZeta (1 + t * I) - ∑ n ∈ Finset.Icc 1 (N - 1), (n : ℂ) ^ (-(1 + t * I))‖ +
      ‖∑ n ∈ Finset.Icc 1 (N - 1), (n : ℂ) ^ (-(1 + t * I))‖ := by
    simpa using norm_add_le
      (riemannZeta (1 + t * I) - ∑ n ∈ Finset.Icc 1 (N - 1), (n : ℂ) ^ (-(1 + t * I)))
      (∑ n ∈ Finset.Icc 1 (N - 1), (n : ℂ) ^ (-(1 + t * I)))
  have hN_R : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge_N₀
  have hterm1 : 1 / (2 * (N : ℝ)) ≤ 1 / (2 * (N₀ : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [hN_R])
  have hterm2 : 1 / t ≤ 1 / t₀ := one_div_le_one_div_of_le ht₀_pos ht
  have hsq : t₀ ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith only [ht₀, ht]) ht
  have h1_le : 1 ≤ (1 / t₀ ^ 2) * t ^ 2 := by
    rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]
    exact hsq
  have hterm3 : Real.sqrt (1 + t ^ 2) / (12 * (N : ℝ) ^ 2) ≤ C3 := by
    have hden : 12 * (N₀ : ℝ) * (α * t) ≤ 12 * (N : ℝ) ^ 2 := by
      have hNsq : (N₀ : ℝ) * (α * t) ≤ (N : ℝ) * (N : ℝ) :=
        mul_le_mul hN_R hN_ge_αt (by positivity) (by positivity)
      calc 12 * (N₀ : ℝ) * (α * t)
          = 12 * ((N₀ : ℝ) * (α * t)) := by ring
        _ ≤ 12 * ((N : ℝ) * (N : ℝ)) := mul_le_mul_of_nonneg_left hNsq (by norm_num)
        _ = 12 * (N : ℝ) ^ 2 := by ring
    have hstep1 : Real.sqrt (1 + t ^ 2) / (12 * (N : ℝ) ^ 2) ≤
        Real.sqrt (1 + t ^ 2) / (12 * (N₀ : ℝ) * (α * t)) :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hden
    have hstep2 : Real.sqrt (1 + t ^ 2) / (12 * (N₀ : ℝ) * (α * t)) ≤ C3 := by
      rw [div_le_iff₀ (by positivity), Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have h_lhs : 1 + t ^ 2 ≤ (1 / t₀ ^ 2 + 1) * t ^ 2 := by
        have hexp : (1 / t₀ ^ 2 + 1) * t ^ 2 = (1 / t₀ ^ 2) * t ^ 2 + t ^ 2 := by ring
        linarith only [h1_le, hexp]
      have h_rhs : (1 / t₀ ^ 2 + 1) * t ^ 2 ≤ (C3 * (12 * (N₀ : ℝ) * α)) ^ 2 * t ^ 2 :=
        mul_le_mul_of_nonneg_right hnum3 (by positivity)
      have h_eq : (C3 * (12 * (N₀ : ℝ) * α)) ^ 2 * t ^ 2 =
          (C3 * (12 * (N₀ : ℝ) * (α * t))) ^ 2 := by ring
      exact h_lhs.trans (h_rhs.trans_eq h_eq)
    exact hstep1.trans hstep2
  have hterm4 : Real.sqrt (1 + t ^ 2) * Real.sqrt (4 + t ^ 2) * Real.sqrt (9 + t ^ 2) /
      (360 * (N : ℝ) ^ 3) ≤ Ctail := by
    have hden : 360 * (α * t) ^ 3 ≤ 360 * (N : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hN_ge_αt 3) (by norm_num)
    have hstep1 : Real.sqrt (1 + t ^ 2) * Real.sqrt (4 + t ^ 2) * Real.sqrt (9 + t ^ 2) /
        (360 * (N : ℝ) ^ 3) ≤
        Real.sqrt (1 + t ^ 2) * Real.sqrt (4 + t ^ 2) * Real.sqrt (9 + t ^ 2) /
          (360 * (α * t) ^ 3) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have hstep2 : Real.sqrt (1 + t ^ 2) * Real.sqrt (4 + t ^ 2) * Real.sqrt (9 + t ^ 2) /
        (360 * (α * t) ^ 3) ≤ Ctail := by
      rw [div_le_iff₀ (by positivity)]
      have hmul : Real.sqrt (1 + t ^ 2) * Real.sqrt (4 + t ^ 2) * Real.sqrt (9 + t ^ 2) =
          Real.sqrt ((1 + t ^ 2) * (4 + t ^ 2) * (9 + t ^ 2)) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      rw [hmul, Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have h1 : 1 + t ^ 2 ≤ (1 / t₀ ^ 2 + 1) * t ^ 2 := by
        have hexp : (1 / t₀ ^ 2 + 1) * t ^ 2 = (1 / t₀ ^ 2) * t ^ 2 + t ^ 2 := by ring
        linarith only [h1_le, hexp]
      have h2 : 4 + t ^ 2 ≤ (4 / t₀ ^ 2 + 1) * t ^ 2 := by
        have hexp : (4 / t₀ ^ 2 + 1) * t ^ 2 = 4 * ((1 / t₀ ^ 2) * t ^ 2) + t ^ 2 := by ring
        linarith only [h1_le, hexp]
      have h3 : 9 + t ^ 2 ≤ (9 / t₀ ^ 2 + 1) * t ^ 2 := by
        have hexp : (9 / t₀ ^ 2 + 1) * t ^ 2 = 9 * ((1 / t₀ ^ 2) * t ^ 2) + t ^ 2 := by ring
        linarith only [h1_le, hexp]
      have h12 := mul_le_mul h1 h2 (by positivity) (by positivity)
      have h123 := mul_le_mul h12 h3 (by positivity) (by positivity)
      have h_rhs : ((1 / t₀ ^ 2 + 1) * t ^ 2) * ((4 / t₀ ^ 2 + 1) * t ^ 2) *
          ((9 / t₀ ^ 2 + 1) * t ^ 2) ≤ (Ctail * (360 * (α * t) ^ 3)) ^ 2 := by
        have h_lhs_eq : ((1 / t₀ ^ 2 + 1) * t ^ 2) * ((4 / t₀ ^ 2 + 1) * t ^ 2) *
            ((9 / t₀ ^ 2 + 1) * t ^ 2) =
            ((1 / t₀ ^ 2 + 1) * (4 / t₀ ^ 2 + 1) * (9 / t₀ ^ 2 + 1)) * (t ^ 2) ^ 3 := by ring
        have h_rhs_eq : (Ctail * (360 * (α * t) ^ 3)) ^ 2 =
            (Ctail * (360 * α ^ 3)) ^ 2 * (t ^ 2) ^ 3 := by ring
        rw [h_lhs_eq, h_rhs_eq]
        exact mul_le_mul_of_nonneg_right hnum_tail (by positivity)
      exact h123.trans h_rhs
    exact hstep1.trans hstep2
  linarith only [hcrude, htri, hsum_le, hterm1, hterm2, hterm3, hterm4]

/-- Range 1 bound: `‖ζ(1 + it)‖ ≤ log t` for all `t ≥ 3`. -/
theorem zeta_bound_range1 {t : ℝ} (ht : 3 ≤ t) :
    ‖riemannZeta (1 + t * I)‖ ≤ Real.log t := by
  by_cases ht4 : t ≤ 4
  · have hbd := zeta_bound_N1_interval (a := 3) (b := 4) (cB := 0.60) (cT := 0.26)
      (by norm_num) ht ht4 (by norm_num) (by norm_num) ?_ (by norm_num)
    · have hlog : (1.098 : ℝ) < Real.log t :=
        lt_of_lt_of_le (by linarith [Real.log_three_gt_d9]) (Real.log_le_log (by norm_num) ht)
      linarith
    · have hsq := sq_sub_inv_le_of_Icc (a := 3) (b := 4) (K := 1 / 12) (M := 1 / 12)
        (by norm_num) ht ht4 (by norm_num) (by norm_num) (by norm_num)
      rw [show t / 12 = (1 / 12) * t by ring]
      linarith only [hsq]
  · push Not at ht4
    by_cases ht5 : t ≤ 5
    · have hbd := zeta_bound_N1_interval (a := 4) (b := 5) (cB := 0.63) (cT := 0.45)
        (by norm_num) ht4.le ht5 (by norm_num) (by norm_num) ?_ (by norm_num)
      · have hlog4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
        have hlog : (1.386 : ℝ) < Real.log t := by
          have := Real.log_le_log (by norm_num : (0 : ℝ) < 4) ht4.le
          linarith [Real.log_two_gt_d9]
        linarith
      · have hsq := sq_sub_inv_le_of_Icc (a := 4) (b := 5) (K := 1 / 12) (M := 13 / 60)
          (by norm_num) ht4.le ht5 (by norm_num) (by norm_num) (by norm_num)
        rw [show t / 12 = (1 / 12) * t by ring]
        linarith only [hsq]
    · push Not at ht5
      by_cases ht6 : t ≤ 6
      · have hbd := zeta_bound_N1_interval (a := 5) (b := 6) (cB := 0.75) (cT := 0.72)
          (by norm_num) ht5.le ht6 (by norm_num) (by norm_num) ?_ (by norm_num)
        · have hlog : (1.609 : ℝ) < Real.log t :=
            lt_of_lt_of_le (by linarith [Real.log_five_gt_d9])
              (Real.log_le_log (by norm_num) ht5.le)
          linarith
        · have hsq := sq_sub_inv_le_of_Icc (a := 5) (b := 6) (K := 1 / 12) (M := 1 / 3)
            (by norm_num) ht5.le ht6 (by norm_num) (by norm_num) (by norm_num)
          rw [show t / 12 = (1 / 12) * t by ring]
          linarith only [hsq]
      · push Not at ht6
        by_cases ht10 : t ≤ 10
        · have ht_pos : 0 < t := by linarith
          have hsub := norm_riemannZeta_sub_sum_le_B3 (N := 2) (by omega) ht_pos
          have hsum_eq : ∑ n ∈ Finset.Icc (1 : ℕ) (2 - 1), (n : ℂ) ^ (-(1 + t * I)) = 1 := by
            have hIcc : Finset.Icc (1 : ℕ) (2 - 1) = {1} := by decide
            rw [hIcc, Finset.sum_singleton]
            simp
          rw [hsum_eq] at hsub
          have htri : ‖riemannZeta (1 + t * I)‖ ≤
              ‖riemannZeta (1 + t * I) - 1‖ + ‖(1 : ℂ)‖ := by
            simpa using norm_add_le (riemannZeta (1 + t * I) - 1) 1
          have hB : ‖(1 / (2 * ((2 : ℕ) : ℂ)) + 1 / ((t : ℂ) * I) +
              (1 + (t : ℂ) * I) / (12 * ((2 : ℕ) : ℂ) ^ 2) : ℂ)‖ ≤ 0.30 := by
            refine norm_B3_boundary_le (N := 2) (by omega) ht_pos (by norm_num) ?_
            have hsq := sq_sub_inv_le_of_Icc (a := 6) (b := 10) (K := 1 / 48) (M := 13 / 120)
              (by norm_num) ht6.le ht10 (by norm_num) (by norm_num) (by norm_num)
            have heq1 : 1 / (2 * ((2 : ℕ) : ℝ)) + 1 / (12 * ((2 : ℕ) : ℝ) ^ 2) = 13 / 48 := by
              norm_num
            have heq2 : t / (12 * ((2 : ℕ) : ℝ) ^ 2) - 1 / t = (1 / 48) * t - 1 / t := by ring
            rw [heq1, heq2]
            linarith only [hsq]
          have hT : Real.sqrt (1 + t ^ 2) * Real.sqrt (4 + t ^ 2) * Real.sqrt (9 + t ^ 2) /
              (360 * ((2 : ℕ) : ℝ) ^ 3) ≤ 0.38 :=
            tail_B3_le_of_le (N := 2) (by omega) ht_pos ht10 (by norm_num) (by norm_num)
          have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
            rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
          have hlog : (1.791 : ℝ) < Real.log t := by
            have := Real.log_le_log (by norm_num : (0 : ℝ) < 6) ht6.le
            linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
          have hnorm1 : ‖(1 : ℂ)‖ = 1 := by norm_num
          linarith
        · push Not at ht10
          by_cases ht15 : t ≤ 15
          · have ht_pos : 0 < t := by linarith
            have hsub := norm_riemannZeta_sub_sum_le_B3 (N := 3) (by omega) ht_pos
            have hsum_le : ‖∑ n ∈ Finset.Icc (1 : ℕ) (3 - 1), (n : ℂ) ^ (-(1 + t * I))‖ ≤ 1.5 := by
              refine (norm_sum_le _ _).trans ?_
              have hIcc : Finset.Icc (1 : ℕ) (3 - 1) = {1, 2} := by decide
              rw [hIcc]
              have hle : ∑ n ∈ ({1, 2} : Finset ℕ), ‖(n : ℂ) ^ (-(1 + t * I))‖ =
                  ∑ n ∈ ({1, 2} : Finset ℕ), (n : ℝ)⁻¹ := by
                refine Finset.sum_congr rfl fun n hn => ?_
                have hn_pos : (0 : ℝ) < (n : ℝ) := by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
                  rcases hn with rfl | rfl <;> norm_num
                rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
                simp [Real.rpow_neg_one]
              rw [hle, Finset.sum_pair (by norm_num)]
              norm_num
            have htri : ‖riemannZeta (1 + t * I)‖ ≤
                ‖riemannZeta (1 + t * I) -
                  ∑ n ∈ Finset.Icc (1 : ℕ) (3 - 1), (n : ℂ) ^ (-(1 + t * I))‖ +
                ‖∑ n ∈ Finset.Icc (1 : ℕ) (3 - 1), (n : ℂ) ^ (-(1 + t * I))‖ := by
              simpa using norm_add_le
                (riemannZeta (1 + t * I) -
                  ∑ n ∈ Finset.Icc (1 : ℕ) (3 - 1), (n : ℂ) ^ (-(1 + t * I)))
                (∑ n ∈ Finset.Icc (1 : ℕ) (3 - 1), (n : ℂ) ^ (-(1 + t * I)))
            have hB : ‖(1 / (2 * ((3 : ℕ) : ℂ)) + 1 / ((t : ℂ) * I) +
                (1 + (t : ℂ) * I) / (12 * ((3 : ℕ) : ℂ) ^ 2) : ℂ)‖ ≤ 0.20 := by
              refine norm_B3_boundary_le (N := 3) (by omega) ht_pos (by norm_num) ?_
              have hsq := sq_sub_inv_le_of_Icc (a := 10) (b := 15) (K := 1 / 108) (M := 13 / 180)
                (by norm_num) ht10.le ht15 (by norm_num) (by norm_num) (by norm_num)
              have heq1 : 1 / (2 * ((3 : ℕ) : ℝ)) + 1 / (12 * ((3 : ℕ) : ℝ) ^ 2) = 19 / 108 := by
                norm_num
              have heq2 : t / (12 * ((3 : ℕ) : ℝ) ^ 2) - 1 / t = (1 / 108) * t - 1 / t := by ring
              rw [heq1, heq2]
              linarith only [hsq]
            have hT : Real.sqrt (1 + t ^ 2) * Real.sqrt (4 + t ^ 2) * Real.sqrt (9 + t ^ 2) /
                (360 * ((3 : ℕ) : ℝ) ^ 3) ≤ 0.37 :=
              tail_B3_le_of_le (N := 3) (by omega) ht_pos ht15 (by norm_num) (by norm_num)
            have hlog10 : Real.log 10 = Real.log 2 + Real.log 5 := by
              rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
            have hlog : (2.302 : ℝ) < Real.log t := by
              have := Real.log_le_log (by norm_num : (0 : ℝ) < 10) ht10.le
              linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
            linarith
          · push Not at ht15
            have hbig := zeta_bound_B3_floor_param (t := t) (t₀ := 15) (α := 4 / 15)
              (C3 := 0.064) (Ctail := 0.154) (N₀ := 5)
              (by norm_num) ht15.le (by omega) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            linarith [log_nine_div_two_gt]

/-- `B3` Euler–Maclaurin bound on `[47, 81]`: `‖ζ(1 + it)‖ ≤ (1 / 2) log t + 1.93`. -/
theorem zeta_bound_B3_47_to_81 {t : ℝ} (h1 : 47 ≤ t) (h2 : t ≤ 81) :
    ‖riemannZeta (1 + t * I)‖ ≤ Real.log t / 2 + 1.93 := by
  have hbig := zeta_bound_B3_floor_param (t := t) (t₀ := 47) (α := 44 / 141)
    (C3 := 0.018) (Ctail := 0.092) (N₀ := 15)
    (by norm_num) h1 (by omega) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlog81 : Real.log 81 = 4 * Real.log 3 := by
    rw [show (81 : ℝ) = 3 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
  have hlog_le : Real.log t ≤ 4 * Real.log 3 := by
    rw [← hlog81]
    exact Real.log_le_log (by linarith) h2
  linarith [log_nine_div_two_gt, Real.log_three_lt_d9]

end Patel
