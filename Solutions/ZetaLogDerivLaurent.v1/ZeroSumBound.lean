/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import IEANTN.Nodes.ZetaHadamard.v1.Conclusions
import ZetaNoZeros

/-!
# Bounding `∑_ρ m_ρ / ‖1 - ρ‖² < 1 / 9` via `ZetaHadamard.v1` at `(s, w) = (0, 2)`

Evaluates `ZetaHadamard.v1.logDeriv_partial_fractions` at `s = 0` and `w = 2`:
* `ζ'(0) / ζ(0) = log(2π)` (from Mathlib's `deriv_riemannZeta_zero` and `riemannZeta_zero`),
* `ψ(1) - ψ(2) = -1` (from Mathlib's `Complex.digamma_apply_add_one`),
* `(ζ'(2) / ζ(2)).re = -∑' n, Λ(n) / n² ≤ -46 / 100` (from the 7 terms `{2, 3, 4, 5, 7, 8, 9}`).

Since every nontrivial zero `ρ = β + iγ` (`0 < β < 1`, `|γ| ≥ 14`) satisfies
`Re(1 / (2 - ρ) - 1 / (0 - ρ)) ≥ 2 / (4 + γ²) ≥ (98 / 50) / ‖1 - ρ‖²`,
this yields `∑' ρ, (zetaOrder ρ : ℝ) / ‖1 - ρ‖² ≤ 105 / 1000 < 1 / 9`.
-/

open Complex Real Filter Topology Set
open scoped ArithmeticFunction.vonMangoldt

namespace ZetaLogDerivLaurentSol

/-- For `ρ ≠ 1`, `0 ≤ IEANTN.zetaOrder ρ`. -/
theorem zetaOrder_nonneg_of_ne_one {ρ : ℂ} (hρ : ρ ≠ 1) : 0 ≤ IEANTN.zetaOrder ρ := by
  have ha : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ hρ
  rw [IEANTN.zetaOrder, ha.meromorphicOrderAt_eq]
  rcases analyticOrderAt riemannZeta ρ with _ | n
  · exact le_refl 0
  · exact Int.natCast_nonneg n

/-- Helper: `log 2 > 0.693`, `log 3 > 1.098`, `log 5 > 1.609`, `log 7 > 1.945`,
and `log (2 * π) ≥ 1.837`. -/
private theorem log_two_gt : (6931 / 10000 : ℝ) < Real.log 2 := by
  have h := Real.log_two_gt_d9
  linarith

private theorem log_three_gt : (10985 / 10000 : ℝ) < Real.log 3 := by
  have h1 : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h2 : (4054 / 10000 : ℝ) < Real.log (3 / 2) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hb := Real.exp_bound (x := (4054 / 10000 : ℝ)) (n := 6) (by norm_num [abs_of_nonneg])
      (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    have hle := (abs_sub_le_iff.mp hb).1
    norm_num at hle
    linarith
  linarith [log_two_gt]

private theorem log_five_gt : (1609 / 1000 : ℝ) < Real.log 5 := by
  have h1 : Real.log 5 = 2 * Real.log 2 + Real.log (5 / 4) := by
    rw [show (2 : ℝ) * Real.log 2 = Real.log (2 ^ 2) by rw [Real.log_pow]; norm_num,
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h2 : (223 / 1000 : ℝ) < Real.log (5 / 4) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hb := Real.exp_bound (x := (223 / 1000 : ℝ)) (n := 4) (by norm_num [abs_of_nonneg])
      (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    have hle := (abs_sub_le_iff.mp hb).1
    norm_num at hle
    linarith
  linarith [log_two_gt]

private theorem log_seven_gt : (1945 / 1000 : ℝ) < Real.log 7 := by
  have h1 : Real.log 7 = Real.log 2 + Real.log 3 + Real.log (7 / 6) := by
    rw [← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h2 : (154 / 1000 : ℝ) < Real.log (7 / 6) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hb := Real.exp_bound (x := (154 / 1000 : ℝ)) (n := 4) (by norm_num [abs_of_nonneg])
      (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    have hle := (abs_sub_le_iff.mp hb).1
    norm_num at hle
    linarith
  linarith [log_two_gt, log_three_gt]

/-- `log (2 * π) ≥ 1.837`. -/
theorem log_two_pi_ge : (1837 / 1000 : ℝ) ≤ Real.log (2 * Real.pi) := by
  have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have h1 : Real.log (2 * Real.pi) = Real.log 6 + Real.log (2 * Real.pi / 6) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1; ring
  have hlog6 : (17916 / 10000 : ℝ) < Real.log 6 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_two_gt, log_three_gt]
  have hfrac : (1047 / 1000 : ℝ) < 2 * Real.pi / 6 := by linarith
  have h2 : (459 / 10000 : ℝ) < Real.log (2 * Real.pi / 6) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have hb := Real.exp_bound (x := (459 / 10000 : ℝ)) (n := 3) (by norm_num [abs_of_nonneg])
      (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    have hle := (abs_sub_le_iff.mp hb).1
    norm_num at hle
    linarith
  linarith

/-- `(ζ'(2) / ζ(2)).re ≤ -46 / 100`, obtained from the first seven nonzero terms
`n ∈ {2, 3, 4, 5, 7, 8, 9}` of `-ζ'/ζ(2) = ∑' n, Λ(n) / n²`. -/
theorem re_logDeriv_two_le : (deriv riemannZeta 2 / riemannZeta 2).re ≤ -46 / 100 := by
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := (2 : ℂ)) (by norm_num)
  have hsum_c : LSeriesSummable (fun n ↦ (Λ n : ℂ)) (2 : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by norm_num)
  have hterm : ∀ n : ℕ, (LSeries.term (fun k ↦ (Λ k : ℂ)) (2 : ℂ) n).re =
      if n = 0 then 0 else Λ n / (n : ℝ) ^ 2 := by
    intro n
    simp only [LSeries.term]
    split_ifs with hn
    · simp
    · rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]
      have : ((Λ n : ℂ) / (n : ℂ) ^ 2) = (((Λ n / (n : ℝ) ^ 2 : ℝ)) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
  have hsum_r : Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else Λ n / (n : ℝ) ^ 2) := by
    have hre := Complex.reCLM.summable hsum_c
    exact hre.congr fun n ↦ hterm n
  have hre_eq : -(deriv riemannZeta 2 / riemannZeta 2).re =
      ∑' n : ℕ, (if n = 0 then (0 : ℝ) else Λ n / (n : ℝ) ^ 2) := by
    have h1 : (LSeries (fun k ↦ (Λ k : ℂ)) 2).re = -(deriv riemannZeta 2 / riemannZeta 2).re := by
      rw [hL]; simp [neg_div]
    rw [← h1, LSeries]
    have h2 := (Complex.reCLM.hasSum hsum_c.hasSum).tsum_eq
    simpa only [Complex.reCLM_apply, hterm] using h2.symm
  have hnonneg : ∀ n : ℕ, 0 ≤ (if n = 0 then (0 : ℝ) else Λ n / (n : ℝ) ^ 2) := by
    intro n
    split_ifs
    · exact le_rfl
    · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)
  let S : Finset ℕ := {2, 3, 4, 5, 7, 8, 9}
  have hge : ∑ n ∈ S, (if n = 0 then (0 : ℝ) else Λ n / (n : ℝ) ^ 2) ≤
      ∑' n : ℕ, (if n = 0 then (0 : ℝ) else Λ n / (n : ℝ) ^ 2) :=
    hsum_r.sum_le_tsum S (fun n _ ↦ hnonneg n)
  have hΛ2 : Λ 2 = Real.log 2 := ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two
  have hΛ3 : Λ 3 = Real.log 3 := ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three
  have hΛ5 : Λ 5 = Real.log 5 := ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_five
  have hΛ7 : Λ 7 = Real.log 7 := ArithmeticFunction.vonMangoldt_apply_prime (by decide)
  have hΛ4 : Λ 4 = Real.log 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num)]
    exact hΛ2
  have hΛ8 : Λ 8 = Real.log 2 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num)]
    exact hΛ2
  have hΛ9 : Λ 9 = Real.log 3 := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num)]
    exact hΛ3
  have hS : ∑ n ∈ S, (if n = 0 then (0 : ℝ) else Λ n / (n : ℝ) ^ 2) =
      Real.log 2 / 4 + Real.log 3 / 9 + Real.log 2 / 16 + Real.log 5 / 25 +
      Real.log 7 / 49 + Real.log 2 / 64 + Real.log 3 / 81 := by
    simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, or_self, not_false_eq_true,
      hΛ2, hΛ3, hΛ4, hΛ5, hΛ7, hΛ8, hΛ9]
    norm_num
    ring
  have hnum : (46 / 100 : ℝ) <
      Real.log 2 / 4 + Real.log 3 / 9 + Real.log 2 / 16 + Real.log 5 / 25 +
      Real.log 7 / 49 + Real.log 2 / 64 + Real.log 3 / 81 := by
    linarith [log_two_gt, log_three_gt, log_five_gt, log_seven_gt]
  linarith

/-- Pointwise comparison at each nontrivial zero `ρ`:
`m_ρ / ‖1 - ρ‖² ≤ (25 / 49) * Re((1 / (2 - ρ) - 1 / (0 - ρ)) * m_ρ)`. -/
private theorem inv_norm_one_sub_sq_le
    (hlow : LowZeroes.v1.no_zeroes_below_first_ordinate)
    (ρ : IEANTN.zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ) :
    (IEANTN.zetaOrder (ρ : ℂ) : ℝ) / ‖1 - (ρ : ℂ)‖ ^ 2 ≤
      (25 / 49 : ℝ) *
        (((1 / (2 - (ρ : ℂ)) - 1 / (0 - (ρ : ℂ))) * (IEANTN.zetaOrder (ρ : ℂ) : ℂ))).re := by
  set β : ℝ := (ρ : ℂ).re
  set γ : ℝ := (ρ : ℂ).im
  have hβ0 : 0 < β := ρ.2.1.1
  have hβ1 : β < 1 := ρ.2.1.2
  have hγ14 : 14 ≤ |γ| := fourteen_le_abs_im_of_nontrivial_zero hlow ρ.2
  have hγsq : 196 ≤ γ ^ 2 := by
    have : (14 : ℝ) ^ 2 ≤ |γ| ^ 2 := pow_le_pow_left₀ (by norm_num) hγ14 2
    rw [sq_abs] at this; norm_num at this; exact this
  have hρ1 : (ρ : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp only [one_re] at this; linarith
  have hm0 : (0 : ℝ) ≤ IEANTN.zetaOrder (ρ : ℂ) := by
    exact_mod_cast zetaOrder_nonneg_of_ne_one hρ1
  -- Compute Re(1/(2-ρ) - 1/(0-ρ)) = (2-β)/((2-β)^2 + γ^2) + β/(β^2 + γ^2)
  have hre : (1 / (2 - (ρ : ℂ)) - 1 / (0 - (ρ : ℂ))).re =
      (2 - β) / ((2 - β) ^ 2 + γ ^ 2) + β / (β ^ 2 + γ ^ 2) := by
    rw [zero_sub, div_neg, sub_neg_eq_add, add_re, one_div, one_div,
      Complex.inv_re, Complex.inv_re]
    simp only [Complex.normSq_apply, sub_re, sub_im, zero_sub,
      neg_mul_neg, show (2 : ℂ).re = 2 by rfl, show (2 : ℂ).im = 0 by rfl, β, γ]
    ring
  have hmul_re : (((1 / (2 - (ρ : ℂ)) - 1 / (0 - (ρ : ℂ))) *
      (IEANTN.zetaOrder (ρ : ℂ) : ℂ))).re =
      ((2 - β) / ((2 - β) ^ 2 + γ ^ 2) + β / (β ^ 2 + γ ^ 2)) *
        (IEANTN.zetaOrder (ρ : ℂ) : ℝ) := by
    rw [show (IEANTN.zetaOrder (ρ : ℂ) : ℂ) = ((IEANTN.zetaOrder (ρ : ℂ) : ℝ) : ℂ) by
      exact_mod_cast rfl, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, hre]
  rw [hmul_re]
  have hd1 : 0 < (2 - β) ^ 2 + γ ^ 2 := by positivity
  have hd2 : 0 < β ^ 2 + γ ^ 2 := by positivity
  have hd3 : 0 < 4 + γ ^ 2 := by positivity
  have hbound1 : (2 - β) / (4 + γ ^ 2) ≤ (2 - β) / ((2 - β) ^ 2 + γ ^ 2) := by
    refine div_le_div_of_nonneg_left (by linarith) hd1 (by nlinarith)
  have hbound2 : β / (4 + γ ^ 2) ≤ β / (β ^ 2 + γ ^ 2) := by
    refine div_le_div_of_nonneg_left hβ0.le hd2 (by nlinarith)
  have hsum_ge : 2 / (4 + γ ^ 2) ≤ (2 - β) / ((2 - β) ^ 2 + γ ^ 2) + β / (β ^ 2 + γ ^ 2) := by
    have : (2 - β) / (4 + γ ^ 2) + β / (4 + γ ^ 2) = 2 / (4 + γ ^ 2) := by ring
    linarith
  have hnorm_sq : ‖1 - (ρ : ℂ)‖ ^ 2 = (1 - β) ^ 2 + γ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, one_re, sub_im, one_im, zero_sub, neg_mul_neg, β, γ]
    ring
  have h4_le : 4 + γ ^ 2 ≤ (50 / 49 : ℝ) * ‖1 - (ρ : ℂ)‖ ^ 2 := by
    rw [hnorm_sq]; nlinarith
  have hinv : 1 / ‖1 - (ρ : ℂ)‖ ^ 2 ≤ (25 / 49 : ℝ) * (2 / (4 + γ ^ 2)) := by
    have hnpos : 0 < ‖1 - (ρ : ℂ)‖ ^ 2 := by rw [hnorm_sq]; positivity
    rw [show (25 / 49 : ℝ) * (2 / (4 + γ ^ 2)) = (50 / 49) / (4 + γ ^ 2) by ring,
      div_le_div_iff₀ hnpos hd3]
    linarith
  calc (IEANTN.zetaOrder (ρ : ℂ) : ℝ) / ‖1 - (ρ : ℂ)‖ ^ 2
      = (1 / ‖1 - (ρ : ℂ)‖ ^ 2) * (IEANTN.zetaOrder (ρ : ℂ) : ℝ) := by ring
    _ ≤ ((25 / 49 : ℝ) * (2 / (4 + γ ^ 2))) * (IEANTN.zetaOrder (ρ : ℂ) : ℝ) :=
        mul_le_mul_of_nonneg_right hinv hm0
    _ ≤ ((25 / 49 : ℝ) * ((2 - β) / ((2 - β) ^ 2 + γ ^ 2) + β / (β ^ 2 + γ ^ 2))) *
          (IEANTN.zetaOrder (ρ : ℂ) : ℝ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_ge (by norm_num)) hm0
    _ = (25 / 49 : ℝ) *
          (((2 - β) / ((2 - β) ^ 2 + γ ^ 2) + β / (β ^ 2 + γ ^ 2)) *
            (IEANTN.zetaOrder (ρ : ℂ) : ℝ)) := by ring

/-- Summability and numerical upper bound `∑' ρ, m_ρ / ‖1 - ρ‖² ≤ 105 / 1000 < 1 / 9`. -/
theorem summable_and_tsum_zero_inv_sq_le
    (hH : ZetaHadamard.v1.logDeriv_partial_fractions)
    (hlow : LowZeroes.v1.no_zeroes_below_first_ordinate) :
    Summable (fun ρ : IEANTN.zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ ↦
        (IEANTN.zetaOrder (ρ : ℂ) : ℝ) / ‖1 - (ρ : ℂ)‖ ^ 2) ∧
    (∑' ρ : IEANTN.zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ,
        (IEANTN.zetaOrder (ρ : ℂ) : ℝ) / ‖1 - (ρ : ℂ)‖ ^ 2) ≤ 105 / 1000 := by
  have hz0 : riemannZeta 0 ≠ 0 := by rw [riemannZeta_zero]; norm_num
  have hz2 : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  have hhad := hH 2 0 (by norm_num) (by norm_num) hz2 hz0
  have hhad_re : HasSum (fun ρ : IEANTN.zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ ↦
      (((1 / (2 - (ρ : ℂ)) - 1 / (0 - (ρ : ℂ))) * (IEANTN.zetaOrder (ρ : ℂ) : ℂ))).re)
      ((deriv riemannZeta 2 / riemannZeta 2 - deriv riemannZeta 0 / riemannZeta 0
        + (Complex.digamma (2 / 2 + 1) - Complex.digamma (0 / 2 + 1)) / 2
        + 1 / ((2 : ℂ) - 1) - 1 / ((0 : ℂ) - 1)).re) :=
    Complex.reCLM.hasSum hhad
  -- Evaluate the RHS real part
  have hdig : Complex.digamma ((2 : ℂ) / 2 + 1) - Complex.digamma ((0 : ℂ) / 2 + 1) = 1 := by
    have h2 : (2 : ℂ) / 2 + 1 = (1 : ℂ) + 1 := by norm_num
    have h0 : (0 : ℂ) / 2 + 1 = 1 := by norm_num
    rw [h2, h0, Complex.digamma_apply_add_one 1 (by
      intro m h
      have : (1 : ℝ) = -(m : ℝ) := by exact_mod_cast congrArg Complex.re h
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith)]
    simp
  have hld0 : deriv riemannZeta 0 / riemannZeta 0 = Complex.log (2 * (Real.pi : ℂ)) := by
    rw [deriv_riemannZeta_zero, riemannZeta_zero]
    field_simp
  have hrhs_re : (deriv riemannZeta 2 / riemannZeta 2 - deriv riemannZeta 0 / riemannZeta 0
        + (Complex.digamma (2 / 2 + 1) - Complex.digamma (0 / 2 + 1)) / 2
        + 1 / ((2 : ℂ) - 1) - 1 / ((0 : ℂ) - 1)).re =
      (deriv riemannZeta 2 / riemannZeta 2).re - Real.log (2 * Real.pi) + 5 / 2 := by
    rw [hdig, hld0]
    have hlog_re : (Complex.log (2 * (Real.pi : ℂ))).re = Real.log (2 * Real.pi) := by
      rw [show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_log (by positivity), Complex.ofReal_re]
    have hrest : ((1 : ℂ) / 2 + 1 / ((2 : ℂ) - 1) - 1 / ((0 : ℂ) - 1)) = ((5 / 2 : ℝ) : ℂ) := by
      norm_num
    rw [add_assoc, add_sub_assoc, hrest, add_re, sub_re, hlog_re, Complex.ofReal_re]
  have hmaj_sum : Summable (fun ρ : IEANTN.zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ ↦
      (25 / 49 : ℝ) *
        (((1 / (2 - (ρ : ℂ)) - 1 / (0 - (ρ : ℂ))) * (IEANTN.zetaOrder (ρ : ℂ) : ℂ))).re) :=
    hhad_re.summable.mul_left (25 / 49)
  have hnonneg : ∀ ρ : IEANTN.zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ,
      0 ≤ (IEANTN.zetaOrder (ρ : ℂ) : ℝ) / ‖1 - (ρ : ℂ)‖ ^ 2 := by
    intro ρ
    have hρ1 : (ρ : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp only [one_re] at this; linarith [ρ.2.1.2]
    exact div_nonneg (by exact_mod_cast zetaOrder_nonneg_of_ne_one hρ1) (sq_nonneg _)
  have hsum : Summable (fun ρ : IEANTN.zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ ↦
      (IEANTN.zetaOrder (ρ : ℂ) : ℝ) / ‖1 - (ρ : ℂ)‖ ^ 2) :=
    Summable.of_nonneg_of_le hnonneg (inv_norm_one_sub_sq_le hlow) hmaj_sum
  refine ⟨hsum, ?_⟩
  have hle := hsum.tsum_le_tsum (inv_norm_one_sub_sq_le hlow) hmaj_sum
  rw [tsum_mul_left, hhad_re.tsum_eq, hrhs_re] at hle
  have h1 := re_logDeriv_two_le
  have h2 := log_two_pi_ge
  linarith

end ZetaLogDerivLaurentSol
