/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import IEANTN.Nodes.LowZeroes.v1.Conclusions
import IEANTN.Nodes.ZetaHadamard.v1.Conclusions
import IEANTN.Nodes.ZetaLogDerivLaurent.v1.Conclusions
import GammaAnalytic
import ZetaNoZeros
import ZeroSumBound

/-!
# Solution: `ZetaLogDerivLaurent.v1`

Proves `ZetaLogDerivLaurent.v1.challenge_logDeriv_laurent_alternating` (matching
`ZetaLogDerivValues.v1.logDeriv_laurent_alternating` verbatim) from the two Comparator-verified
imports `ZetaHadamard.v1.logDeriv_partial_fractions` and
`LowZeroes.v1.no_zeroes_below_first_ordinate`.
-/

open Complex Real Filter Topology Set
open scoped ComplexConjugate

namespace ZetaLogDerivLaurentSol

/-- Geometric expansion of `u⁻¹ - (u + z)⁻¹` for `‖z‖ < ‖u‖`:
`u⁻¹ - (u + z)⁻¹ = ∑' m : ℕ, (-1)^(m + 2) * (u^(m + 2))⁻¹ * z^(m + 1)`. -/
private theorem hasSum_inv_sub_inv_add {u z : ℂ} (hu : 0 < ‖u‖) (hzu : ‖z‖ < ‖u‖) :
    HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ (m + 2) * (u ^ (m + 2))⁻¹ * z ^ (m + 1))
      (u⁻¹ - (u + z)⁻¹) := by
  have hu0 : u ≠ 0 := norm_pos_iff.mp hu
  have hr : ‖-(z / u)‖ < 1 := by
    rw [norm_neg, norm_div, div_lt_one hu]; exact hzu
  have hgeom := hasSum_geometric_of_norm_lt_one hr
  have hmul : HasSum (fun m : ℕ ↦ (z / u ^ 2) * (-(z / u)) ^ m)
      ((z / u ^ 2) * (1 - -(z / u))⁻¹) := hgeom.mul_left (z / u ^ 2)
  have hval : (z / u ^ 2) * (1 - -(z / u))⁻¹ = u⁻¹ - (u + z)⁻¹ := by
    have huz : u + z ≠ 0 := by
      intro h
      have h1 : z = -u := eq_neg_of_add_eq_zero_right h
      rw [h1, norm_neg] at hzu
      exact lt_irrefl _ hzu
    have h1z : 1 + z / u ≠ 0 := by
      rw [show (1 : ℂ) + z / u = (u + z) / u by field_simp]
      exact div_ne_zero huz hu0
    rw [sub_neg_eq_add]
    field_simp [hu0, huz, h1z]
    ring
  rw [hval] at hmul
  refine hmul.congr_fun fun m ↦ ?_
  rw [neg_eq_neg_one_mul (z / u), mul_pow, div_pow]
  have hp : (-1 : ℂ) ^ (m + 2) = (-1 : ℂ) ^ m := by
    rw [pow_add]; norm_num
  rw [hp, show m + 2 = 2 + m by omega, pow_add, show m + 1 = 1 + m by omega, pow_add, pow_one]
  field_simp [hu0]

private theorem summable_one_div_add_one_sq :
    Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  exact h.congr fun k ↦ by push_cast; rfl

/-- Trivial-zero coefficient `t n := ∑' k : ℕ, 1 / (2k + 3)^(n + 1)` for `n ≥ 1`. -/
private noncomputable def trivCoeff (n : ℕ) : ℝ :=
  ∑' k : ℕ, (1 : ℝ) / ((2 * (k : ℝ) + 3) ^ (n + 1))

private theorem summable_trivCoeff (n : ℕ) (hn : 1 ≤ n) :
    Summable (fun k : ℕ ↦ (1 : ℝ) / ((2 * (k : ℝ) + 3) ^ (n + 1))) := by
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) summable_one_div_add_one_sq
  have h1 : ((k : ℝ) + 1) ^ 2 ≤ (2 * (k : ℝ) + 3) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have h2 : (2 * (k : ℝ) + 3) ^ 2 ≤ (2 * (k : ℝ) + 3) ^ (n + 1) :=
    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by omega)
  exact one_div_le_one_div_of_le (by positivity) (h1.trans h2)

private theorem one_div_three_pow_le_trivCoeff (n : ℕ) (hn : 1 ≤ n) :
    (1 : ℝ) / (3 : ℝ) ^ (n + 1) ≤ trivCoeff n := by
  have hsum := summable_trivCoeff n hn
  have hle := hsum.le_tsum 0 (fun k _ ↦ by positivity)
  simpa [trivCoeff] using hle

/-- Complex trivial-zero coefficient equals the cast of `trivCoeff`. -/
private theorem tsum_triv_complex (n : ℕ) :
    (∑' k : ℕ, (((2 * (k : ℂ) + 3) ^ (n + 1))⁻¹)) = (trivCoeff n : ℂ) := by
  rw [trivCoeff, Complex.ofReal_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [Complex.ofReal_div, Complex.ofReal_one, one_div]
  push_cast
  rfl

/-- Complex nontrivial-zero coefficient for `n ≥ 1`. -/
private noncomputable def zeroCoeffC (n : ℕ) : ℂ :=
  ∑' ρ : IEANTN.zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ,
    (IEANTN.zetaOrder (ρ : ℂ) : ℂ) * ((1 - (ρ : ℂ)) ^ (n + 1))⁻¹

private theorem summable_zeroCoeff_norm
    (hH : ZetaHadamard.v1.logDeriv_partial_fractions)
    (hlow : LowZeroes.v1.no_zeroes_below_first_ordinate)
    (n : ℕ) (hn : 1 ≤ n) :
    Summable (fun ρ : IEANTN.zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ ↦
      ‖(IEANTN.zetaOrder (ρ : ℂ) : ℂ) * ((1 - (ρ : ℂ)) ^ (n + 1))⁻¹‖) := by
  have hsq := (summable_and_tsum_zero_inv_sq_le hH hlow).1
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ρ ↦ ?_)
    (hsq.mul_left ((1 / 14 : ℝ) ^ (n - 1)))
  have hρ1 : (ρ : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp only [one_re] at this; linarith [ρ.2.1.2]
  have hm0 : (0 : ℝ) ≤ IEANTN.zetaOrder (ρ : ℂ) := by
    exact_mod_cast zetaOrder_nonneg_of_ne_one hρ1
  have h14 : (14 : ℝ) ≤ ‖1 - (ρ : ℂ)‖ := fourteen_le_norm_one_sub_of_nontrivial_zero hlow ρ.2
  rw [norm_mul, norm_inv, norm_pow,
    show (IEANTN.zetaOrder (ρ : ℂ) : ℂ) = ((IEANTN.zetaOrder (ρ : ℂ) : ℝ) : ℂ) by
      exact_mod_cast rfl, Complex.norm_real, Real.norm_of_nonneg hm0]
  rw [show n + 1 = (n - 1) + 2 by omega, pow_add, mul_inv, ← mul_assoc,
    mul_comm (IEANTN.zetaOrder _ : ℝ), mul_assoc, ← div_eq_mul_inv]
  have hpow : (‖1 - (ρ : ℂ)‖ ^ (n - 1))⁻¹ ≤ (1 / 14 : ℝ) ^ (n - 1) := by
    rw [one_div, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h14 (n - 1))
  exact mul_le_mul_of_nonneg_right hpow (div_nonneg hm0 (sq_nonneg _))

private theorem norm_zeroCoeffC_le
    (hH : ZetaHadamard.v1.logDeriv_partial_fractions)
    (hlow : LowZeroes.v1.no_zeroes_below_first_ordinate)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖zeroCoeffC n‖ ≤ (1 / 14 : ℝ) ^ (n - 1) * (105 / 1000) := by
  have ⟨hsq, hsq_le⟩ := summable_and_tsum_zero_inv_sq_le hH hlow
  have hnorm_sum := summable_zeroCoeff_norm hH hlow n hn
  calc ‖zeroCoeffC n‖
      ≤ ∑' ρ : IEANTN.zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ,
          ‖(IEANTN.zetaOrder (ρ : ℂ) : ℂ) * ((1 - (ρ : ℂ)) ^ (n + 1))⁻¹‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' ρ : IEANTN.zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ,
          (1 / 14 : ℝ) ^ (n - 1) * ((IEANTN.zetaOrder (ρ : ℂ) : ℝ) / ‖1 - (ρ : ℂ)‖ ^ 2) := by
        refine hnorm_sum.tsum_le_tsum (fun ρ ↦ ?_) (hsq.mul_left _)
        have hρ1 : (ρ : ℂ) ≠ 1 := by
          intro h; have := congrArg Complex.re h; simp only [one_re] at this; linarith [ρ.2.1.2]
        have hm0 : (0 : ℝ) ≤ IEANTN.zetaOrder (ρ : ℂ) := by
          exact_mod_cast zetaOrder_nonneg_of_ne_one hρ1
        have h14 : (14 : ℝ) ≤ ‖1 - (ρ : ℂ)‖ := fourteen_le_norm_one_sub_of_nontrivial_zero hlow ρ.2
        rw [norm_mul, norm_inv, norm_pow,
          show (IEANTN.zetaOrder (ρ : ℂ) : ℂ) = ((IEANTN.zetaOrder (ρ : ℂ) : ℝ) : ℂ) by
            exact_mod_cast rfl, Complex.norm_real, Real.norm_of_nonneg hm0]
        rw [show n + 1 = (n - 1) + 2 by omega, pow_add, mul_inv, ← mul_assoc,
          mul_comm (IEANTN.zetaOrder _ : ℝ), mul_assoc, ← div_eq_mul_inv]
        have hpow : (‖1 - (ρ : ℂ)‖ ^ (n - 1))⁻¹ ≤ (1 / 14 : ℝ) ^ (n - 1) := by
          rw [one_div, inv_pow]
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h14 (n - 1))
        exact mul_le_mul_of_nonneg_right hpow (div_nonneg hm0 (sq_nonneg _))
    _ = (1 / 14 : ℝ) ^ (n - 1) *
          ∑' ρ : IEANTN.zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ,
            (IEANTN.zetaOrder (ρ : ℂ) : ℝ) / ‖1 - (ρ : ℂ)‖ ^ 2 := tsum_mul_left
    _ ≤ (1 / 14 : ℝ) ^ (n - 1) * (105 / 1000) :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)

/-- Helper: double-sum summability for the digamma expansion. -/
private theorem summable_digamma_double {z : ℂ} (hz : ‖z‖ < 3) :
    Summable (Function.uncurry fun k m : ℕ ↦
      (-1 : ℂ) ^ (m + 2) * ((2 * (k : ℂ) + 3) ^ (m + 2))⁻¹ * z ^ (m + 1)) := by
  let f : ℕ → ℕ → ℂ := fun k m ↦
    (-1 : ℂ) ^ (m + 2) * ((2 * (k : ℂ) + 3) ^ (m + 2))⁻¹ * z ^ (m + 1)
  have hnorm_row : ∀ k : ℕ, HasSum (fun m : ℕ ↦ ‖f k m‖)
      (‖z‖ / ((2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 3 - ‖z‖))) := by
    intro k
    have hu_pos : (0 : ℝ) < 2 * (k : ℝ) + 3 := by positivity
    have hnu : ‖2 * (k : ℂ) + 3‖ = 2 * (k : ℝ) + 3 := by
      rw [show 2 * (k : ℂ) + 3 = ((2 * (k : ℝ) + 3 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
    have hr : ‖z‖ / (2 * (k : ℝ) + 3) < 1 := by
      rw [div_lt_one hu_pos]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hg := (hasSum_geometric_of_lt_one (by positivity) hr).mul_left
      (‖z‖ / (2 * (k : ℝ) + 3) ^ 2)
    have hval : (‖z‖ / (2 * (k : ℝ) + 3) ^ 2) * (1 - ‖z‖ / (2 * (k : ℝ) + 3))⁻¹ =
        ‖z‖ / ((2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 3 - ‖z‖)) := by
      have hd : 2 * (k : ℝ) + 3 - ‖z‖ ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      field_simp [hu_pos.ne', hd]
    rw [hval] at hg
    refine hg.congr_fun fun m ↦ ?_
    simp only [f]
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_inv, norm_pow, hnu, norm_pow, div_pow,
      show m + 2 = 2 + m by omega, pow_add, show m + 1 = 1 + m by omega, pow_add, pow_one]
    field_simp [hu_pos.ne']
  have hsum_row_totals : Summable (fun k : ℕ ↦
      ‖z‖ / ((2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 3 - ‖z‖))) := by
    have hbase : Summable (fun k : ℕ ↦ (‖z‖ / (3 - ‖z‖)) * (1 / ((k : ℝ) + 1) ^ 2)) :=
      summable_one_div_add_one_sq.mul_left _
    refine Summable.of_nonneg_of_le (fun k ↦ by
      have : (0 : ℝ) < 2 * (k : ℝ) + 3 - ‖z‖ := by linarith [Nat.cast_nonneg (α := ℝ) k]
      positivity) (fun k ↦ ?_) hbase
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h3z : 0 < 3 - ‖z‖ := by linarith
    have hden1 : 0 < (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 3 - ‖z‖) := by nlinarith
    have hden2 : 0 < (3 - ‖z‖) * ((k : ℝ) + 1) ^ 2 := by positivity
    rw [mul_one_div, div_div, div_le_div_iff₀ hden1 hden2]
    have h3 : (3 - ‖z‖) * ((k : ℝ) + 1) ^ 2 ≤ (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 3 - ‖z‖) := by
      nlinarith [sq_nonneg (k : ℝ), mul_nonneg (norm_nonneg z) (sq_nonneg (k : ℝ))]
    exact mul_le_mul_of_nonneg_left h3 (norm_nonneg z)
  have hprod_norm : Summable (fun p : ℕ × ℕ ↦ ‖f p.1 p.2‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    exact ⟨fun k ↦ (hnorm_row k).summable, hsum_row_totals.congr fun k ↦ (hnorm_row k).tsum_eq.symm⟩
  exact Summable.of_norm hprod_norm

/-- Digamma difference expansion on `‖z‖ < 3`:
`(digamma ((1 + z) / 2 + 1) - digamma 2) / 2`
`= C_dig + ∑' m, (-1)^(m+2) * trivCoeff (m + 1) * z^(m + 1)`. -/
private theorem hasSum_digamma_part {z : ℂ} (hz : ‖z‖ < 3) :
    HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ (m + 2) * (trivCoeff (m + 1) : ℂ) * z ^ (m + 1))
      ((Complex.digamma ((1 + z) / 2 + 1) - Complex.digamma 2) / 2
        - ∑' k : ℕ, (((2 * (k : ℂ) + 4)⁻¹ - (2 * (k : ℂ) + 3)⁻¹))) := by
  have hzre : -3 < z.re := (abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm z) hz)).1
  have hw1 : 0 < ((1 + z) / 2 + 1).re := by simp only [add_re, div_ofNat_re, one_re]; linarith
  have hw2 : 0 < (2 : ℂ).re := by norm_num
  rw [GammaSolution.digamma_eq_gaussSum hw1, GammaSolution.digamma_eq_gaussSum hw2]
  have hne1 : ∀ m : ℕ, (1 + z) / 2 + 1 ≠ -(m : ℂ) := by
    intro m h
    have hre := congrArg Complex.re h
    simp only [neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hne2 : ∀ m : ℕ, (2 : ℂ) ≠ -(m : ℂ) := by
    intro m h
    have hre := congrArg Complex.re h
    simp only [neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hgs1 := GammaSolution.summable_gaussTerm hne1
  have hgs2 := GammaSolution.summable_gaussTerm hne2
  have hdiff_eq : (GammaSolution.gaussSum ((1 + z) / 2 + 1) - GammaSolution.gaussSum 2) / 2 =
      ∑' k : ℕ, ((2 * (k : ℂ) + 4)⁻¹ - (2 * (k : ℂ) + 3 + z)⁻¹) := by
    unfold GammaSolution.gaussSum
    rw [show (-(Real.eulerMascheroniConstant : ℂ) + ∑' k, GammaSolution.gaussTerm ((1 + z) / 2 + 1) k)
        - (-(Real.eulerMascheroniConstant : ℂ) + ∑' k, GammaSolution.gaussTerm 2 k)
        = (∑' k, GammaSolution.gaussTerm ((1 + z) / 2 + 1) k)
        - (∑' k, GammaSolution.gaussTerm 2 k) by ring,
      ← hgs1.tsum_sub hgs2, div_eq_inv_mul, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    unfold GammaSolution.gaussTerm
    have ha : (k : ℂ) + ((1 + z) / 2 + 1) = (2 * (k : ℂ) + 3 + z) / 2 := by ring
    have hb : (k : ℂ) + 2 = (2 * (k : ℂ) + 4) / 2 := by ring
    rw [ha, hb, inv_div, inv_div]
    ring
  rw [hdiff_eq]
  have hconst_sum : Summable (fun k : ℕ ↦ ((2 * (k : ℂ) + 4)⁻¹ - (2 * (k : ℂ) + 3)⁻¹)) := by
    refine Summable.of_norm_bounded summable_one_div_add_one_sq fun k ↦ ?_
    have h1 : (2 * (k : ℂ) + 4) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : (2 * (k : ℂ) + 3) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) k]
    have heq : (2 * (k : ℂ) + 4)⁻¹ - (2 * (k : ℂ) + 3)⁻¹ =
        -1 / ((2 * (k : ℂ) + 4) * (2 * (k : ℂ) + 3)) := by field_simp [h1, h2]; ring
    rw [heq, norm_div, norm_neg, norm_one, norm_mul]
    have hn4 : ‖2 * (k : ℂ) + 4‖ = 2 * (k : ℝ) + 4 := by
      rw [show 2 * (k : ℂ) + 4 = ((2 * (k : ℝ) + 4 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hn3 : ‖2 * (k : ℂ) + 3‖ = 2 * (k : ℝ) + 3 := by
      rw [show 2 * (k : ℂ) + 3 = ((2 * (k : ℝ) + 3 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hn4, hn3]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
  let f : ℕ → ℕ → ℂ := fun k m ↦
    (-1 : ℂ) ^ (m + 2) * ((2 * (k : ℂ) + 3) ^ (m + 2))⁻¹ * z ^ (m + 1)
  have hprod : Summable (Function.uncurry f) := summable_digamma_double hz
  have hrow_eq : ∀ k : ℕ, HasSum (fun m ↦ f k m)
      ((2 * (k : ℂ) + 3)⁻¹ - (2 * (k : ℂ) + 3 + z)⁻¹) := by
    intro k
    have hu_pos : (0 : ℝ) < 2 * (k : ℝ) + 3 := by positivity
    have hnu : ‖2 * (k : ℂ) + 3‖ = 2 * (k : ℝ) + 3 := by
      rw [show 2 * (k : ℂ) + 3 = ((2 * (k : ℝ) + 3 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
    exact hasSum_inv_sub_inv_add (by rw [hnu]; exact hu_pos)
      (by rw [hnu]; linarith [Nat.cast_nonneg (α := ℝ) k])
  have hdiff_k_sum : Summable (fun k : ℕ ↦ ((2 * (k : ℂ) + 3)⁻¹ - (2 * (k : ℂ) + 3 + z)⁻¹)) :=
    hprod.prod.congr fun k ↦ (hrow_eq k).tsum_eq
  have htotal_sum : Summable (fun k : ℕ ↦ ((2 * (k : ℂ) + 4)⁻¹ - (2 * (k : ℂ) + 3 + z)⁻¹)) :=
    (hconst_sum.add hdiff_k_sum).congr fun k ↦ by ring
  have hsub_eq :
      (∑' k : ℕ, ((2 * (k : ℂ) + 4)⁻¹ - (2 * (k : ℂ) + 3 + z)⁻¹)) -
        (∑' k : ℕ, ((2 * (k : ℂ) + 4)⁻¹ - (2 * (k : ℂ) + 3)⁻¹)) =
      ∑' k : ℕ, ∑' m : ℕ, f k m := by
    rw [← htotal_sum.tsum_sub hconst_sum]
    refine tsum_congr fun k ↦ ?_
    rw [(hrow_eq k).tsum_eq]; ring
  rw [hsub_eq, ← hprod.tsum_comm]
  have hcol : ∀ m : ℕ, (∑' k : ℕ, f k m) = (-1 : ℂ) ^ (m + 2) * (trivCoeff (m + 1) : ℂ) * z ^ (m + 1) := by
    intro m
    simp only [f]
    rw [show (fun k : ℕ ↦ (-1 : ℂ) ^ (m + 2) * ((2 * (k : ℂ) + 3) ^ (m + 2))⁻¹ * z ^ (m + 1)) =
        (fun k : ℕ ↦ ((-1 : ℂ) ^ (m + 2) * z ^ (m + 1)) * ((2 * (k : ℂ) + 3) ^ (m + 2))⁻¹) by
          ext k; ring,
      tsum_mul_left, tsum_triv_complex (m + 1)]
    ring
  have hcol_sum : Summable (fun m : ℕ ↦ ∑' k : ℕ, f k m) := hprod.prod_symm.prod
  exact hcol_sum.hasSum.congr_fun fun m ↦ (hcol m).symm

/-- Helper: double-sum summability for the nontrivial-zero expansion. -/
private theorem summable_zero_double
    (hH : ZetaHadamard.v1.logDeriv_partial_fractions)
    (hlow : LowZeroes.v1.no_zeroes_below_first_ordinate)
    {z : ℂ} (hz : ‖z‖ < 3) :
    Summable (Function.uncurry fun (ρ : IEANTN.zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ) (m : ℕ) ↦
      (-1 : ℂ) ^ (m + 2) * ((IEANTN.zetaOrder (ρ : ℂ) : ℂ) * ((1 - (ρ : ℂ)) ^ (m + 2))⁻¹) *
        z ^ (m + 1)) := by
  have hsq := (summable_and_tsum_zero_inv_sq_le hH hlow).1
  let Z := IEANTN.zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ
  let g : Z → ℕ → ℂ := fun ρ m ↦
    (-1 : ℂ) ^ (m + 2) * ((IEANTN.zetaOrder (ρ : ℂ) : ℂ) * ((1 - (ρ : ℂ)) ^ (m + 2))⁻¹) *
      z ^ (m + 1)
  have hnorm_row : ∀ ρ : Z, HasSum (fun m : ℕ ↦ ‖g ρ m‖)
      ((IEANTN.zetaOrder (ρ : ℂ) : ℝ) * ‖z‖ / (‖1 - (ρ : ℂ)‖ * (‖1 - (ρ : ℂ)‖ - ‖z‖))) := by
    intro ρ
    have h14 : (14 : ℝ) ≤ ‖1 - (ρ : ℂ)‖ := fourteen_le_norm_one_sub_of_nontrivial_zero hlow ρ.2
    have hρ1 : (ρ : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp only [one_re] at this; linarith [ρ.2.1.2]
    have hm0 : (0 : ℝ) ≤ IEANTN.zetaOrder (ρ : ℂ) := by
      exact_mod_cast zetaOrder_nonneg_of_ne_one hρ1
    have hu_pos : 0 < ‖1 - (ρ : ℂ)‖ := by linarith
    have hr : ‖z‖ / ‖1 - (ρ : ℂ)‖ < 1 := by rw [div_lt_one hu_pos]; linarith
    have hg := (hasSum_geometric_of_lt_one (by positivity) hr).mul_left
      ((IEANTN.zetaOrder (ρ : ℂ) : ℝ) * ‖z‖ / ‖1 - (ρ : ℂ)‖ ^ 2)
    have hval : ((IEANTN.zetaOrder (ρ : ℂ) : ℝ) * ‖z‖ / ‖1 - (ρ : ℂ)‖ ^ 2) *
        (1 - ‖z‖ / ‖1 - (ρ : ℂ)‖)⁻¹ =
        (IEANTN.zetaOrder (ρ : ℂ) : ℝ) * ‖z‖ / (‖1 - (ρ : ℂ)‖ * (‖1 - (ρ : ℂ)‖ - ‖z‖)) := by
      have hd : ‖1 - (ρ : ℂ)‖ - ‖z‖ ≠ 0 := by linarith
      field_simp [hu_pos.ne', hd]
    rw [hval] at hg
    refine hg.congr_fun fun m ↦ ?_
    simp only [g]
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul,
      norm_inv, norm_pow, norm_pow,
      show (IEANTN.zetaOrder (ρ : ℂ) : ℂ) = ((IEANTN.zetaOrder (ρ : ℂ) : ℝ) : ℂ) by
        exact_mod_cast rfl, Complex.norm_real, Real.norm_of_nonneg hm0,
      div_pow, show m + 2 = 2 + m by omega, pow_add, show m + 1 = 1 + m by omega,
      pow_add, pow_one]
    field_simp [hu_pos.ne']
  have hsum_row_totals : Summable (fun ρ : Z ↦
      (IEANTN.zetaOrder (ρ : ℂ) : ℝ) * ‖z‖ / (‖1 - (ρ : ℂ)‖ * (‖1 - (ρ : ℂ)‖ - ‖z‖))) := by
    refine Summable.of_nonneg_of_le (fun ρ ↦ by
      have h14 := fourteen_le_norm_one_sub_of_nontrivial_zero hlow ρ.2
      have hρ1 : (ρ : ℂ) ≠ 1 := by
        intro h; have := congrArg Complex.re h; simp only [one_re] at this; linarith [ρ.2.1.2]
      have hm0 : (0 : ℝ) ≤ IEANTN.zetaOrder (ρ : ℂ) := by
        exact_mod_cast zetaOrder_nonneg_of_ne_one hρ1
      have : 0 < ‖1 - (ρ : ℂ)‖ - ‖z‖ := by linarith
      positivity) (fun ρ ↦ ?_) (hsq.mul_left (42 / 11 : ℝ))
    have h14 := fourteen_le_norm_one_sub_of_nontrivial_zero hlow ρ.2
    have hρ1 : (ρ : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp only [one_re] at this; linarith [ρ.2.1.2]
    have hm0 : (0 : ℝ) ≤ IEANTN.zetaOrder (ρ : ℂ) := by
      exact_mod_cast zetaOrder_nonneg_of_ne_one hρ1
    have hdiff_ge : (11 / 14 : ℝ) * ‖1 - (ρ : ℂ)‖ ≤ ‖1 - (ρ : ℂ)‖ - ‖z‖ := by linarith
    have hden1 : 0 < ‖1 - (ρ : ℂ)‖ * (‖1 - (ρ : ℂ)‖ - ‖z‖) := by nlinarith
    have hden2 : 0 < ‖1 - (ρ : ℂ)‖ ^ 2 := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ hden1 hden2]
    have h1 : (11 / 14 : ℝ) * ‖1 - (ρ : ℂ)‖ ^ 2 ≤ ‖1 - (ρ : ℂ)‖ * (‖1 - (ρ : ℂ)‖ - ‖z‖) := by
      rw [sq]; nlinarith
    have h2 : ‖z‖ ≤ 3 := hz.le
    nlinarith [mul_nonneg hm0 hden2.le]
  have hprod_norm : Summable (fun p : Z × ℕ ↦ ‖g p.1 p.2‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    exact ⟨fun ρ ↦ (hnorm_row ρ).summable, hsum_row_totals.congr fun ρ ↦ (hnorm_row ρ).tsum_eq.symm⟩
  exact Summable.of_norm hprod_norm

/-- Nontrivial-zero sum expansion on `‖z‖ < 3`:
`-∑' ρ, (1/(1 + z - ρ) - 1/(2 - ρ)) * m_ρ`
`= C_zero + ∑' m, (-1)^(m+2) * zeroCoeffC (m + 1) * z^(m + 1)`. -/
private theorem hasSum_zero_part
    (hH : ZetaHadamard.v1.logDeriv_partial_fractions)
    (hlow : LowZeroes.v1.no_zeroes_below_first_ordinate)
    {z : ℂ} (hz : ‖z‖ < 3) :
    HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ (m + 2) * zeroCoeffC (m + 1) * z ^ (m + 1))
      (-(∑' ρ : IEANTN.zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ,
          (1 / (1 + z - (ρ : ℂ)) - 1 / (2 - (ρ : ℂ))) * (IEANTN.zetaOrder (ρ : ℂ) : ℂ))
        - ∑' ρ : IEANTN.zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ,
          (1 / (2 - (ρ : ℂ)) - 1 / (1 - (ρ : ℂ))) * (IEANTN.zetaOrder (ρ : ℂ) : ℂ)) := by
  have hsq := (summable_and_tsum_zero_inv_sq_le hH hlow).1
  let Z := IEANTN.zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ
  have hconst_sum : Summable (fun ρ : Z ↦
      (1 / (2 - (ρ : ℂ)) - 1 / (1 - (ρ : ℂ))) * (IEANTN.zetaOrder (ρ : ℂ) : ℂ)) := by
    refine Summable.of_norm_bounded hsq fun ρ ↦ ?_
    have h14 : (14 : ℝ) ≤ ‖1 - (ρ : ℂ)‖ := fourteen_le_norm_one_sub_of_nontrivial_zero hlow ρ.2
    have hρ1 : (ρ : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp only [one_re] at this; linarith [ρ.2.1.2]
    have hρ2 : (ρ : ℂ) ≠ 2 := by
      intro h; have := congrArg Complex.re h; simp only [show (2 : ℂ).re = 2 by rfl] at this
      linarith [ρ.2.1.2]
    have hm0 : (0 : ℝ) ≤ IEANTN.zetaOrder (ρ : ℂ) := by
      exact_mod_cast zetaOrder_nonneg_of_ne_one hρ1
    have h2ge : ‖1 - (ρ : ℂ)‖ ≤ ‖2 - (ρ : ℂ)‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [sub_re, one_re, sub_im, one_im, show (2 : ℂ).re = 2 by rfl,
        show (2 : ℂ).im = 0 by rfl, zero_sub, neg_mul_neg]
      nlinarith [ρ.2.1.1, ρ.2.1.2]
    have heq : (1 / (2 - (ρ : ℂ)) - 1 / (1 - (ρ : ℂ))) = -1 / ((2 - (ρ : ℂ)) * (1 - (ρ : ℂ))) := by
      have ha : 2 - (ρ : ℂ) ≠ 0 := sub_ne_zero.mpr hρ2.symm
      have hb : 1 - (ρ : ℂ) ≠ 0 := sub_ne_zero.mpr hρ1.symm
      field_simp [ha, hb]; ring
    rw [heq, norm_mul, norm_div, norm_neg, norm_one, norm_mul,
      show (IEANTN.zetaOrder (ρ : ℂ) : ℂ) = ((IEANTN.zetaOrder (ρ : ℂ) : ℝ) : ℂ) by
        exact_mod_cast rfl, Complex.norm_real, Real.norm_of_nonneg hm0,
      one_div_mul_eq_div]
    refine div_le_div_of_nonneg_left hm0 (by positivity) ?_
    rw [sq]; exact mul_le_mul_of_nonneg_right h2ge (norm_nonneg _)
  let g : Z → ℕ → ℂ := fun ρ m ↦
    (-1 : ℂ) ^ (m + 2) * ((IEANTN.zetaOrder (ρ : ℂ) : ℂ) * ((1 - (ρ : ℂ)) ^ (m + 2))⁻¹) *
      z ^ (m + 1)
  have hprod : Summable (Function.uncurry g) := summable_zero_double hH hlow hz
  have hrow_eq : ∀ ρ : Z, HasSum (fun m ↦ g ρ m)
      (((1 - (ρ : ℂ))⁻¹ - (1 + z - (ρ : ℂ))⁻¹) * (IEANTN.zetaOrder (ρ : ℂ) : ℂ)) := by
    intro ρ
    have h14 := fourteen_le_norm_one_sub_of_nontrivial_zero hlow ρ.2
    have hgeo := (hasSum_inv_sub_inv_add (u := 1 - (ρ : ℂ)) (z := z) (by linarith) (by linarith)).mul_right
      (IEANTN.zetaOrder (ρ : ℂ) : ℂ)
    rw [show 1 - (ρ : ℂ) + z = 1 + z - (ρ : ℂ) by ring] at hgeo
    refine hgeo.congr_fun fun m ↦ ?_
    simp only [g]; ring
  have hdiff_sum : Summable (fun ρ : Z ↦
      ((1 - (ρ : ℂ))⁻¹ - (1 + z - (ρ : ℂ))⁻¹) * (IEANTN.zetaOrder (ρ : ℂ) : ℂ)) :=
    hprod.prod.congr fun ρ ↦ (hrow_eq ρ).tsum_eq
  have htotal_sum : Summable (fun ρ : Z ↦
      -((1 / (1 + z - (ρ : ℂ)) - 1 / (2 - (ρ : ℂ))) * (IEANTN.zetaOrder (ρ : ℂ) : ℂ))) :=
    (hconst_sum.add hdiff_sum).congr fun ρ ↦ by simp only [one_div]; ring
  have hsub_eq :
      -(∑' ρ : Z, (1 / (1 + z - (ρ : ℂ)) - 1 / (2 - (ρ : ℂ))) * (IEANTN.zetaOrder (ρ : ℂ) : ℂ))
        - (∑' ρ : Z, (1 / (2 - (ρ : ℂ)) - 1 / (1 - (ρ : ℂ))) * (IEANTN.zetaOrder (ρ : ℂ) : ℂ)) =
      ∑' ρ : Z, ∑' m : ℕ, g ρ m := by
    rw [← tsum_neg, ← htotal_sum.tsum_sub hconst_sum]
    refine tsum_congr fun ρ ↦ ?_
    rw [(hrow_eq ρ).tsum_eq]; simp only [one_div]; ring
  rw [hsub_eq, ← hprod.tsum_comm]
  have hcol : ∀ m : ℕ, (∑' ρ : Z, g ρ m) = (-1 : ℂ) ^ (m + 2) * zeroCoeffC (m + 1) * z ^ (m + 1) := by
    intro m
    simp only [g, zeroCoeffC]
    rw [show (fun ρ : Z ↦ (-1 : ℂ) ^ (m + 2) *
          ((IEANTN.zetaOrder (ρ : ℂ) : ℂ) * ((1 - (ρ : ℂ)) ^ (m + 2))⁻¹) * z ^ (m + 1)) =
        (fun ρ : Z ↦ ((-1 : ℂ) ^ (m + 2) * z ^ (m + 1)) *
          ((IEANTN.zetaOrder (ρ : ℂ) : ℂ) * ((1 - (ρ : ℂ)) ^ (m + 2))⁻¹)) by
          ext ρ; ring,
      tsum_mul_left]
    ring
  have hcol_sum : Summable (fun m : ℕ ↦ ∑' ρ : Z, g ρ m) := hprod.prod_symm.prod
  exact hcol_sum.hasSum.congr_fun fun m ↦ (hcol m).symm

/-- Elementary uniqueness of power series on a disc: if `HasSum (fun n ↦ d n * z^n) 0` for all
`‖z‖ < 3`, then `∀ n, d n = 0`. -/
private theorem coeff_eq_zero_of_hasSum_zero {d : ℕ → ℂ}
    (h : ∀ z : ℂ, ‖z‖ < 3 → HasSum (fun n : ℕ ↦ d n * z ^ n) 0) :
    ∀ n : ℕ, d n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hsum1 : Summable (fun k : ℕ ↦ ‖d k‖) := by
      have h2 := (h (2 : ℂ) (by norm_num)).summable
      have hbdd : ∃ C : ℝ, ∀ k : ℕ, ‖d k * (2 : ℂ) ^ k‖ ≤ C := by
        have hev := Metric.tendsto_atTop.mp h2.tendsto_atTop_zero 1 one_pos
        obtain ⟨N, hN⟩ := hev
        let M := (Finset.range (N + 1)).sup' ⟨0, by simp⟩ (fun k ↦ ‖d k * (2 : ℂ) ^ k‖)
        refine ⟨max M 1, fun k ↦ ?_⟩
        by_cases hk : k < N + 1
        · exact (Finset.le_sup' (f := fun j ↦ ‖d j * (2 : ℂ) ^ j‖) (Finset.mem_range.mpr hk)).trans
            (le_max_left _ _)
        · have hkN : N ≤ k := by omega
          have hlt := hN k hkN
          rw [dist_zero_right] at hlt
          exact hlt.le.trans (le_max_right _ _)
      obtain ⟨C, hC⟩ := hbdd
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left C)
      have hck := hC k
      rw [norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num] at hck
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact hck
    have hstep : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 →
        ‖d n‖ ≤ ‖z‖ * ∑' m : ℕ, ‖d (n + 1 + m)‖ := by
      intro z hz0 hz1
      have hsz := h z (lt_of_le_of_lt hz1 (by norm_num))
      have hshift : HasSum (fun k : ℕ ↦ d (k + n) * z ^ (k + n)) 0 := by
        have h1 := (hasSum_nat_add_iff' n).mpr hsz
        have hfin : ∑ i ∈ Finset.range n, d i * z ^ i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi), zero_mul]
        rw [hfin, sub_zero] at h1
        exact h1
      have hzn0 : z ^ n ≠ 0 := pow_ne_zero n hz0
      have hdiv : HasSum (fun k : ℕ ↦ d (k + n) * z ^ k) 0 := by
        have h1 := hshift.mul_right (z ^ n)⁻¹
        rw [zero_mul] at h1
        refine h1.congr_fun fun k ↦ ?_
        rw [pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ hzn0, mul_one]
      have hpeel := (hasSum_nat_add_iff' 1).mpr hdiv
      simp only [Finset.sum_range_one, zero_add, pow_zero, mul_one, zero_sub] at hpeel
      have hdn_eq : d n = -(∑' m : ℕ, d (m + 1 + n) * z ^ (m + 1)) := by
        rw [hpeel.tsum_eq]; ring
      have htail_norm : Summable (fun m : ℕ ↦ ‖d (n + 1 + m)‖) := by
        have h1 := (summable_nat_add_iff (n + 1)).mpr hsum1
        exact h1.congr fun m ↦ by rw [show m + (n + 1) = n + 1 + m by omega]
      have htail_bound : Summable (fun m : ℕ ↦ ‖d (m + 1 + n) * z ^ (m + 1)‖) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
          (htail_norm.mul_left ‖z‖)
        rw [norm_mul, norm_pow, pow_succ', ← mul_assoc, mul_comm ‖d _‖ ‖z‖, mul_assoc]
        have hzm : ‖z‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg z) hz1
        have heq : m + 1 + n = n + 1 + m := by omega
        rw [heq]
        calc ‖z‖ * (‖d (n + 1 + m)‖ * ‖z‖ ^ m)
            ≤ ‖z‖ * (‖d (n + 1 + m)‖ * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzm (norm_nonneg _)) (norm_nonneg z)
          _ = ‖z‖ * ‖d (n + 1 + m)‖ := by ring
      calc ‖d n‖
          = ‖∑' m : ℕ, d (m + 1 + n) * z ^ (m + 1)‖ := by rw [hdn_eq, norm_neg]
        _ ≤ ∑' m : ℕ, ‖d (m + 1 + n) * z ^ (m + 1)‖ := norm_tsum_le_tsum_norm htail_bound
        _ ≤ ∑' m : ℕ, ‖z‖ * ‖d (n + 1 + m)‖ := by
            refine htail_bound.tsum_le_tsum (fun m ↦ ?_) (htail_norm.mul_left ‖z‖)
            rw [norm_mul, norm_pow, pow_succ', ← mul_assoc, mul_comm ‖d _‖ ‖z‖, mul_assoc]
            have hzm : ‖z‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg z) hz1
            have heq : m + 1 + n = n + 1 + m := by omega
            rw [heq]
            calc ‖z‖ * (‖d (n + 1 + m)‖ * ‖z‖ ^ m)
                ≤ ‖z‖ * (‖d (n + 1 + m)‖ * 1) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzm (norm_nonneg _)) (norm_nonneg z)
              _ = ‖z‖ * ‖d (n + 1 + m)‖ := by ring
        _ = ‖z‖ * ∑' m : ℕ, ‖d (n + 1 + m)‖ := tsum_mul_left
    set M : ℝ := ∑' m : ℕ, ‖d (n + 1 + m)‖
    have hM0 : 0 ≤ M := tsum_nonneg fun _ ↦ norm_nonneg _
    have hnorm0 : ‖d n‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖d n‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      set ε : ℝ := min 1 (‖d n‖ / (2 * (M + 1)))
      have hεpos : 0 < ε := lt_min one_pos (by positivity)
      have hε1 : ε ≤ 1 := min_le_left _ _
      have hle := hstep (ε : ℂ) (by exact_mod_cast hεpos.ne')
        (by rw [Complex.norm_real, Real.norm_of_nonneg hεpos.le]; exact hε1)
      rw [Complex.norm_real, Real.norm_of_nonneg hεpos.le] at hle
      have hεM : ε * M ≤ ‖d n‖ / 2 := by
        calc ε * M ≤ (‖d n‖ / (2 * (M + 1))) * M :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hM0
          _ ≤ (‖d n‖ / (2 * (M + 1))) * (M + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = ‖d n‖ / 2 := by field_simp [show M + 1 ≠ 0 by linarith]
      linarith
    exact norm_eq_zero.mp hnorm0

end ZetaLogDerivLaurentSol

open ZetaLogDerivLaurentSol

theorem ZetaLogDerivLaurent.v1.challenge_logDeriv_laurent_alternating
    (zetahadamard_v1_logderiv_partial_fractions : ZetaHadamard.v1.logDeriv_partial_fractions)
    (lowzeroes_v1_no_zeroes_below_first_ordinate : LowZeroes.v1.no_zeroes_below_first_ordinate) :
    ZetaLogDerivLaurent.v1.logDeriv_laurent_alternating := by
  let cC : ℕ → ℂ := fun n ↦
    match n with
    | 0 => (Real.eulerMascheroniConstant : ℂ)
    | m + 1 => (trivCoeff (m + 1) : ℂ) + zeroCoeffC (m + 1)
  let a : ℕ → ℝ := fun n ↦ (cC n).re
  have ha0 : a 0 = Real.eulerMascheroniConstant := by simp [a, cC]
  have ha_pos : ∀ n : ℕ, 0 < a n := by
    intro n
    cases n with
    | zero =>
      rw [ha0]
      linarith [Real.one_half_lt_eulerMascheroniConstant]
    | succ m =>
      have htriv : (1 : ℝ) / (3 : ℝ) ^ (m + 2) ≤ trivCoeff (m + 1) :=
        one_div_three_pow_le_trivCoeff (m + 1) (by omega)
      have hnt : |(zeroCoeffC (m + 1)).re| ≤ (1 / 14 : ℝ) ^ m * (105 / 1000) :=
        (Complex.abs_re_le_norm _).trans
          (norm_zeroCoeffC_le zetahadamard_v1_logderiv_partial_fractions
            lowzeroes_v1_no_zeroes_below_first_ordinate (m + 1) (by omega))
      have hcomp : (1 / 14 : ℝ) ^ m * (105 / 1000) < (1 : ℝ) / (3 : ℝ) ^ (m + 2) := by
        have hpow : (1 / 14 : ℝ) ^ m ≤ (1 / 3 : ℝ) ^ m :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) m
        have h1 : (1 / 14 : ℝ) ^ m * (105 / 1000) ≤ (1 / 3 : ℝ) ^ m * (105 / 1000) :=
          mul_le_mul_of_nonneg_right hpow (by norm_num)
        have h2 : (1 / 3 : ℝ) ^ m * (105 / 1000) < (1 / 3 : ℝ) ^ m * (1 / 9 : ℝ) :=
          mul_lt_mul_of_pos_left (by norm_num) (by positivity)
        have h3 : (1 / 3 : ℝ) ^ m * (1 / 9 : ℝ) = (1 : ℝ) / (3 : ℝ) ^ (m + 2) := by
          rw [one_div, inv_pow, pow_add]; norm_num; ring
        linarith
      have hre : a (m + 1) = trivCoeff (m + 1) + (zeroCoeffC (m + 1)).re := by simp [a, cC]
      rw [hre]
      linarith [(abs_le.mp hnt).1]
  let F : ℂ → ℂ := fun s ↦ -(deriv riemannZeta s / riemannZeta s) - 1 / (s - 1)
  let C_dig : ℂ := ∑' k : ℕ, ((2 * (k : ℂ) + 4)⁻¹ - (2 * (k : ℂ) + 3)⁻¹)
  let C_zero : ℂ := ∑' ρ : IEANTN.zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ,
    (1 / (2 - (ρ : ℂ)) - 1 / (1 - (ρ : ℂ))) * (IEANTN.zetaOrder (ρ : ℂ) : ℂ)
  let C0 : ℂ := F 2 + C_dig + C_zero
  have hseries_C0 : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 3 →
      HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ (m + 2) * cC (m + 1) * z ^ (m + 1)) (F (1 + z) - C0) := by
    intro z hz0 hz3
    have hs1 : 1 + z ≠ 1 := by simp [hz0]
    have hnorm : ‖(1 + z) - 1‖ < 3 := by simpa using hz3
    have hzs : riemannZeta (1 + z) ≠ 0 :=
      riemannZeta_ne_zero_of_norm_sub_one_lt_three lowzeroes_v1_no_zeroes_below_first_ordinate
        hs1 hnorm
    have hz2 : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
    have hhad := zetahadamard_v1_logderiv_partial_fractions (1 + z) 2 hs1 (by norm_num) hzs hz2
    have hF_eq : F (1 + z) = F 2 + (Complex.digamma ((1 + z) / 2 + 1) - Complex.digamma 2) / 2
        - ∑' ρ : IEANTN.zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ,
            (1 / (1 + z - (ρ : ℂ)) - 1 / (2 - (ρ : ℂ))) * (IEANTN.zetaOrder (ρ : ℂ) : ℂ) := by
      rw [hhad.tsum_eq, show (2 : ℂ) / 2 + 1 = 2 by norm_num]
      simp only [F]
      ring
    have hd := hasSum_digamma_part hz3
    have hz_part := hasSum_zero_part zetahadamard_v1_logderiv_partial_fractions
      lowzeroes_v1_no_zeroes_below_first_ordinate hz3
    have hadd := hd.add hz_part
    have hrhs : ((Complex.digamma ((1 + z) / 2 + 1) - Complex.digamma 2) / 2 - C_dig) +
        (-(∑' ρ : IEANTN.zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ,
          (1 / (1 + z - (ρ : ℂ)) - 1 / (2 - (ρ : ℂ))) * (IEANTN.zetaOrder (ρ : ℂ) : ℂ)) - C_zero) =
        F (1 + z) - C0 := by
      rw [hF_eq]
      simp only [C0]
      ring
    rw [hrhs] at hadd
    refine hadd.congr_fun fun m ↦ ?_
    simp only [cC]; ring
  have hC0 : C0 = -(Real.eulerMascheroniConstant : ℂ) := by
    have hz_tend : Tendsto (fun k : ℕ ↦ ((1 / ((k : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 0) := by
      have hr : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 2) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      have hc := (Complex.continuous_ofReal.tendsto 0).comp hr
      simpa only [Function.comp_def, Complex.ofReal_zero] using hc
    have h1z_tend : Tendsto (fun k : ℕ ↦ 1 + ((1 / ((k : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ ?_⟩
      · simpa using tendsto_const_nhds.add hz_tend
      · simp only [mem_compl_iff, mem_singleton_iff]
        intro h
        have h0 : ((1 / ((k : ℝ) + 2) : ℝ) : ℂ) = 0 := by linear_combination h
        have h0r : (1 / ((k : ℝ) + 2) : ℝ) = 0 := Complex.ofReal_eq_zero.mp h0
        have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
        linarith
    have hF_tend_nhds : Tendsto F (𝓝[≠] 1) (𝓝 (-(Real.eulerMascheroniConstant : ℂ))) := by
      have ho := log_deriv_riemannZeta_add_inv_sub_sub_isLittleO.tendsto_div_nhds_zero
      simp only [div_one] at ho
      have h1 : Tendsto (fun s : ℂ ↦ -(deriv riemannZeta s / riemannZeta s + (s - 1)⁻¹ -
          (Real.eulerMascheroniConstant : ℂ))) (𝓝[≠] 1) (𝓝 0) := by
        simpa using ho.neg
      have h2 := h1.sub_const (Real.eulerMascheroniConstant : ℂ)
      rw [zero_sub] at h2
      refine h2.congr fun s ↦ ?_
      simp only [F, one_div]; ring
    have hF_seq : Tendsto (fun k : ℕ ↦ F (1 + ((1 / ((k : ℝ) + 2) : ℝ) : ℂ))) atTop
        (𝓝 (-(Real.eulerMascheroniConstant : ℂ))) := hF_tend_nhds.comp h1z_tend
    have htriv_le : ∀ m : ℕ, trivCoeff (m + 1) ≤ (1 / 3 : ℝ) ^ m * trivCoeff 1 := by
      intro m
      rw [trivCoeff, trivCoeff, ← tsum_mul_left]
      refine (summable_trivCoeff (m + 1) (by omega)).tsum_le_tsum (fun k ↦ ?_)
        ((summable_trivCoeff 1 le_rfl).mul_left _)
      rw [show m + 1 + 1 = m + 2 by omega, show (1 : ℕ) + 1 = 2 by rfl, pow_add,
        one_div, mul_inv, one_div, inv_pow, one_div]
      have h3 : (3 : ℝ) ^ m ≤ (2 * (k : ℝ) + 3) ^ m :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k]) m
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) h3) (by positivity)
    have hM_sum : Summable (fun m : ℕ ↦ ‖cC (m + 1)‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 3 : ℝ) < 1)).mul_left
            (trivCoeff 1)).add
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 14 : ℝ) < 1)).mul_left
            (105 / 1000)))
      simp only [cC]
      have htriv_nn : 0 ≤ trivCoeff (m + 1) := tsum_nonneg fun _ ↦ by positivity
      have h1 : ‖(trivCoeff (m + 1) : ℂ)‖ ≤ (1 / 3 : ℝ) ^ m * trivCoeff 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg htriv_nn]
        exact htriv_le m
      have h2 : ‖zeroCoeffC (m + 1)‖ ≤ (1 / 14 : ℝ) ^ m * (105 / 1000) := by
        simpa using norm_zeroCoeffC_le zetahadamard_v1_logderiv_partial_fractions
          lowzeroes_v1_no_zeroes_below_first_ordinate (m + 1) (by omega)
      calc ‖(trivCoeff (m + 1) : ℂ) + zeroCoeffC (m + 1)‖
          ≤ ‖(trivCoeff (m + 1) : ℂ)‖ + ‖zeroCoeffC (m + 1)‖ := norm_add_le _ _
        _ ≤ (1 / 3 : ℝ) ^ m * trivCoeff 1 + (1 / 14 : ℝ) ^ m * (105 / 1000) := add_le_add h1 h2
        _ = trivCoeff 1 * (1 / 3 : ℝ) ^ m + (105 / 1000) * (1 / 14 : ℝ) ^ m := by ring
    have hdiff_tend : Tendsto (fun k : ℕ ↦ F (1 + ((1 / ((k : ℝ) + 2) : ℝ) : ℂ)) - C0) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun k : ℕ ↦ (1 / ((k : ℝ) + 2)) * ∑' m : ℕ, ‖cC (m + 1)‖)
        (fun k ↦ ?_) ?_
      · set z : ℂ := ((1 / ((k : ℝ) + 2) : ℝ) : ℂ)
        have hz_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
        have hz_le1 : (1 / ((k : ℝ) + 2) : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
        have hnz : ‖z‖ = 1 / ((k : ℝ) + 2) := by
          rw [Complex.norm_real, Real.norm_of_nonneg hz_pos.le]
        have hs := hseries_C0 z (by dsimp only [z]; exact Complex.ofReal_ne_zero.mpr hz_pos.ne')
          (by rw [hnz]; linarith)
        have htsum_norm : Summable (fun m : ℕ ↦ ‖(-1 : ℂ) ^ (m + 2) * cC (m + 1) * z ^ (m + 1)‖) := by
          refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
            (hM_sum.mul_left ‖z‖)
          rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
            pow_succ', ← mul_assoc]
          have hzm : ‖z‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg z) (by rw [hnz]; exact hz_le1)
          calc ‖cC (m + 1)‖ * ‖z‖ * ‖z‖ ^ m
              ≤ ‖cC (m + 1)‖ * ‖z‖ * 1 := mul_le_mul_of_nonneg_left hzm (by positivity)
            _ = ‖z‖ * ‖cC (m + 1)‖ := by ring
        rw [← hs.tsum_eq]
        calc ‖∑' m : ℕ, (-1 : ℂ) ^ (m + 2) * cC (m + 1) * z ^ (m + 1)‖
            ≤ ∑' m : ℕ, ‖(-1 : ℂ) ^ (m + 2) * cC (m + 1) * z ^ (m + 1)‖ :=
              norm_tsum_le_tsum_norm htsum_norm
          _ ≤ ∑' m : ℕ, ‖z‖ * ‖cC (m + 1)‖ := by
              refine htsum_norm.tsum_le_tsum (fun m ↦ ?_) (hM_sum.mul_left ‖z‖)
              rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
                pow_succ', ← mul_assoc]
              have hzm : ‖z‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg z) (by rw [hnz]; exact hz_le1)
              calc ‖cC (m + 1)‖ * ‖z‖ * ‖z‖ ^ m
                  ≤ ‖cC (m + 1)‖ * ‖z‖ * 1 := mul_le_mul_of_nonneg_left hzm (by positivity)
                _ = ‖z‖ * ‖cC (m + 1)‖ := by ring
          _ = ‖z‖ * ∑' m : ℕ, ‖cC (m + 1)‖ := tsum_mul_left
          _ = (1 / ((k : ℝ) + 2)) * ∑' m : ℕ, ‖cC (m + 1)‖ := by rw [hnz]
      · have hr : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 2) : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
        simpa using hr.mul_const (∑' m : ℕ, ‖cC (m + 1)‖)
    have hC0_tend : Tendsto (fun k : ℕ ↦ F (1 + ((1 / ((k : ℝ) + 2) : ℝ) : ℂ)) -
        (F (1 + ((1 / ((k : ℝ) + 2) : ℝ) : ℂ)) - C0)) atTop
        (𝓝 (-(Real.eulerMascheroniConstant : ℂ) - 0)) := hF_seq.sub hdiff_tend
    simp only [sub_sub_cancel, sub_zero] at hC0_tend
    exact tendsto_nhds_unique tendsto_const_nhds hC0_tend
  have hfull_C : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 3 →
      HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) * cC n * z ^ n) (F (1 + z)) := by
    intro z hz0 hz3
    have hs := hseries_C0 z hz0 hz3
    rw [hC0] at hs
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, zero_add, pow_one, pow_zero, mul_one, cC, neg_one_mul]
    refine hs.congr_fun fun m ↦ ?_
    rw [show m + 1 + 1 = m + 2 by omega]
  have hF_conj : ∀ z : ℂ, F (1 + conj z) = conj (F (1 + z)) := by
    intro z
    have hd : deriv riemannZeta (conj (1 + z)) = conj (deriv riemannZeta (1 + z)) := by
      have h1 : deriv (fun w ↦ conj (riemannZeta (conj w))) (conj (1 + z)) =
          conj (deriv riemannZeta (1 + z)) := by
        trans deriv (conj ∘ riemannZeta ∘ conj) (conj (1 + z))
        · rfl
        · simp
      have h2 : (fun w ↦ conj (riemannZeta (conj w))) = riemannZeta := by
        funext w; rw [riemannZeta_conj, Complex.conj_conj]
      rw [h2] at h1
      exact h1
    have hc1z : 1 + conj z = conj (1 + z) := by simp
    simp only [F, hc1z, hd, riemannZeta_conj, map_sub, map_neg, map_div₀, map_one]
  have hcC_real : ∀ n : ℕ, cC n = (a n : ℂ) := by
    have hdiff_zero : ∀ z : ℂ, ‖z‖ < 3 →
        HasSum (fun n : ℕ ↦ ((-1 : ℂ) ^ (n + 1) * (cC n - conj (cC n))) * z ^ n) 0 := by
      intro z hz3
      by_cases hz0 : z = 0
      · subst hz0
        convert hasSum_zero with n
        cases n with
        | zero => simp [cC]
        | succ m => simp
      · have h1 := hfull_C z hz0 hz3
        have h2 := hfull_C (conj z) (by simpa using hz0) (by simpa using hz3)
        have h2c : HasSum (fun n : ℕ ↦ conj ((-1 : ℂ) ^ (n + 1) * cC n * (conj z) ^ n))
            (conj (F (1 + conj z))) :=
          Complex.conjCLE.toContinuousLinearMap.hasSum h2
        rw [hF_conj, Complex.conj_conj] at h2c
        have hsub := h1.sub h2c
        rw [sub_self] at hsub
        refine hsub.congr_fun fun n ↦ ?_
        simp only [map_mul, map_pow, map_neg, map_one, Complex.conj_conj]
        ring
    have hd0 := coeff_eq_zero_of_hasSum_zero hdiff_zero
    intro n
    have hne : (-1 : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hsub0 : cC n - conj (cC n) = 0 := (mul_eq_zero.mp (hd0 n)).resolve_left hne
    have heq : cC n = conj (cC n) := sub_eq_zero.mp hsub0
    have him0 : (cC n).im = 0 := by
      have him := congrArg Complex.im heq
      simp only [Complex.conj_im] at him
      linarith
    exact Complex.ext rfl (by simp [a, him0])
  refine ⟨a, ha_pos, ha0, fun s hs1 hnorm ↦ ?_⟩
  have hz0 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h := hfull_C (s - 1) hz0 hnorm
  rw [show 1 + (s - 1) = s by ring] at h
  exact h.congr_fun fun n ↦ by rw [hcC_real n]
