/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bassem Abi-Farah
-/
import LeanCert.Tactic.LeanCert
import Mathlib.Analysis.Real.Pi.Bounds
import IEANTN.Nodes.ZetaLogDerivValues.v1.Conclusions
import DerivAnalytic
import Tails
import Partial2

/-!
# `(ζ'/ζ)'(-1) = -0.9379851995…`

`DerivAnalytic.deriv_logDeriv_neg_one_eq` gives `(ζ'/ζ)'(-1) = 6T/π² - 36S²/π⁴ - 1 - π²/12` with
`S = ∑ log n / n²` and `T = ∑ log² n / n²`. Both are split at `2000`:

* partial sums: `Partial.partial_bounds` (for `S`) and `Partial2.partial2_bounds` (for `T`);
* tails: the convexity sandwiches `Tails.tail_S`, `Tails.tail_T`, evaluated with LeanCert
  brackets of `log 2000` and `log 2000.5`.

This gives `S ∈ [0.937548254, 0.937548255]` and `T ∈ [1.989280232, 1.989280236]`, and with
`π` from `Real.pi_gt_d20` / `Real.pi_lt_d20`,
`(ζ'/ζ)'(-1) ∈ [-0.9379852014, -0.9379851982]`, inside `[-0.937986, -0.937984]`.
Every numeral is reproduced by `scripts/certificate_deriv_logDeriv_neg_one.py`.
-/

namespace ZetaLogDerivValues.v1.DerivNegOne

open Real

lemma log_2000_ge : (76009024595 : ℝ) / 10000000000 ≤ Real.log 2000 := by
  leancert (trust := kernel)

lemma log_2000_le : Real.log 2000 ≤ (76009024596 : ℝ) / 10000000000 := by
  leancert (trust := kernel)

lemma log_20005_le : Real.log (2000 + 1 / 2) ≤ (76011524283 : ℝ) / 10000000000 := by
  leancert (trust := kernel)

/-- `S ∈ [0.937548254, 0.937548255]`. -/
lemma S_bounds : (937548254 : ℝ) / 10 ^ 9 ≤ Two.S ∧ Two.S ≤ (937548255 : ℝ) / 10 ^ 9 := by
  obtain ⟨hs, hT1, hT2⟩ := Tails.tail_S
  obtain ⟨_, hsplit⟩ := Tails.split Two.f hs
  have hS : Two.S = ∑' n : ℕ, Two.f n := rfl
  obtain ⟨hP1, hP2⟩ := Partial.partial_bounds
  have hP1' : (933248752905 : ℝ) / 10 ^ 12 ≤ ∑ n ∈ Finset.range 2001, Two.f n := hP1
  have hP2' : ∑ n ∈ Finset.range 2001, Two.f n ≤ (933248753178 : ℝ) / 10 ^ 12 := hP2
  have l1 := log_2000_ge
  have l2 := log_2000_le
  have l3 := log_20005_le
  simp only [Tails.P1, Two.f] at hT1 hT2
  rw [hS, hsplit]
  have e1 : (2000 : ℝ) + 1 / 2 = 4001 / 2 := by norm_num
  rw [e1] at hT2 l3
  constructor
  · have : (Real.log 2000 + 1) / 2000 - Real.log 2000 / 2000 ^ 2 / 2
        ≥ ((76009024595 : ℝ) / 10000000000 + 1) / 2000
          - (76009024596 : ℝ) / 10000000000 / 2000 ^ 2 / 2 := by
      have : (0 : ℝ) < 2000 ^ 2 := by norm_num
      gcongr
    have e : -(-(Real.log 2000 + 1) / 2000) - Real.log 2000 / 2000 ^ 2 / 2
        = (Real.log 2000 + 1) / 2000 - Real.log 2000 / 2000 ^ 2 / 2 := by ring
    rw [e] at hT1
    norm_num at this ⊢
    linarith
  · have : -(-(Real.log (4001 / 2) + 1) / (4001 / 2))
        ≤ ((76011524283 : ℝ) / 10000000000 + 1) / (4001 / 2) := by
      rw [neg_div, neg_neg]; gcongr
    norm_num at this ⊢
    linarith

/-- `T ∈ [1.989280232, 1.989280236]`. -/
lemma T_bounds : (1989280232 : ℝ) / 10 ^ 9 ≤ DerivAnalytic.T ∧
    DerivAnalytic.T ≤ (1989280236 : ℝ) / 10 ^ 9 := by
  obtain ⟨hs, hT1, hT2⟩ := Tails.tail_T
  obtain ⟨_, hsplit⟩ := Tails.split Tails.f2 hs
  have hT : DerivAnalytic.T = ∑' n : ℕ, Tails.f2 n := rfl
  obtain ⟨hP1, hP2⟩ := Partial2.partial2_bounds
  have hP1' : (1951799692897 : ℝ) / 10 ^ 12 ≤ ∑ n ∈ Finset.range 2001, Tails.f2 n := hP1
  have hP2' : ∑ n ∈ Finset.range 2001, Tails.f2 n ≤ (1951799693859 : ℝ) / 10 ^ 12 := hP2
  have l1 := log_2000_ge
  have l2 := log_2000_le
  have l3 := log_20005_le
  have l0 : (0 : ℝ) ≤ Real.log 2000 := Real.log_nonneg (by norm_num)
  simp only [Tails.P2, Tails.f2] at hT1 hT2
  rw [hT, hsplit]
  have e1 : (2000 : ℝ) + 1 / 2 = 4001 / 2 := by norm_num
  rw [e1] at hT2 l3
  have l4 : (0 : ℝ) ≤ Real.log (4001 / 2) := Real.log_nonneg (by norm_num)
  constructor
  · have e : -(-(Real.log 2000 ^ 2 + 2 * Real.log 2000 + 2) / 2000) - Real.log 2000 ^ 2 / 2000 ^ 2 / 2
        = (Real.log 2000 ^ 2 + 2 * Real.log 2000 + 2) / 2000 - Real.log 2000 ^ 2 / 8000000 := by
      ring
    rw [e] at hT1
    have s1 : ((76009024595 : ℝ) / 10000000000) ^ 2 ≤ Real.log 2000 ^ 2 :=
      pow_le_pow_left₀ (by norm_num) l1 2
    have s2 : Real.log 2000 ^ 2 ≤ ((76009024596 : ℝ) / 10000000000) ^ 2 :=
      pow_le_pow_left₀ l0 l2 2
    norm_num at s1 s2 ⊢
    linarith
  · have e : -(-(Real.log (4001 / 2) ^ 2 + 2 * Real.log (4001 / 2) + 2) / (4001 / 2))
        = (Real.log (4001 / 2) ^ 2 + 2 * Real.log (4001 / 2) + 2) / (4001 / 2) := by ring
    rw [e] at hT2
    have s2 : Real.log (4001 / 2) ^ 2 ≤ ((76011524283 : ℝ) / 10000000000) ^ 2 :=
      pow_le_pow_left₀ l4 l3 2
    norm_num at s2 ⊢
    linarith

lemma pi_facts :
    (3.14159265358979323846 : ℝ) ^ 2 ≤ π ^ 2 ∧ π ^ 2 ≤ (3.14159265358979323847 : ℝ) ^ 2 ∧
    (3.14159265358979323846 : ℝ) ^ 4 ≤ π ^ 4 ∧ π ^ 4 ≤ (3.14159265358979323847 : ℝ) ^ 4 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  refine ⟨pow_le_pow_left₀ (by norm_num) h1.le 2, pow_le_pow_left₀ Real.pi_pos.le h2.le 2,
    pow_le_pow_left₀ (by norm_num) h1.le 4, pow_le_pow_left₀ Real.pi_pos.le h2.le 4⟩

/-- `6T/π² ∈ [1.209337366215, 1.209337368647]`. -/
lemma q1_bounds : (1209337366215 : ℝ) / 10 ^ 12 ≤ 6 * DerivAnalytic.T / π ^ 2 ∧
    6 * DerivAnalytic.T / π ^ 2 ≤ (1209337368647 : ℝ) / 10 ^ 12 := by
  obtain ⟨t1, t2⟩ := T_bounds
  obtain ⟨p1, p2, -, -⟩ := pi_facts
  have hπ0 : 0 < π ^ 2 := by positivity
  rw [le_div_iff₀ hπ0, div_le_iff₀ hπ0]
  constructor <;> nlinarith

/-- `36S²/π⁴ ∈ [0.324855533430, 0.324855534124]`. -/
lemma q2_bounds : (324855533430 : ℝ) / 10 ^ 12 ≤ 36 * Two.S ^ 2 / π ^ 4 ∧
    36 * Two.S ^ 2 / π ^ 4 ≤ (324855534124 : ℝ) / 10 ^ 12 := by
  obtain ⟨s1, s2⟩ := S_bounds
  obtain ⟨-, -, p3, p4⟩ := pi_facts
  have hπ0 : 0 < π ^ 4 := by positivity
  have sq1 : ((937548254 : ℝ) / 10 ^ 9) ^ 2 ≤ Two.S ^ 2 := pow_le_pow_left₀ (by norm_num) s1 2
  have sq2 : Two.S ^ 2 ≤ ((937548255 : ℝ) / 10 ^ 9) ^ 2 :=
    pow_le_pow_left₀ (le_trans (by norm_num) s1) s2 2
  rw [le_div_iff₀ hπ0, div_le_iff₀ hπ0]
  constructor <;> nlinarith

/-- `π²/12 ∈ [0.822467033424, 0.822467033425]`. -/
lemma q3_bounds : (822467033424 : ℝ) / 10 ^ 12 ≤ π ^ 2 / 12 ∧
    π ^ 2 / 12 ≤ (822467033425 : ℝ) / 10 ^ 12 := by
  obtain ⟨p1, p2, -, -⟩ := pi_facts
  constructor <;> norm_num at p1 p2 ⊢ <;> linarith

/-- `(ζ'/ζ)'(-1) = -0.937985 ± 10⁻⁶`. -/
theorem deriv_logDeriv_neg_one : ZetaLogDerivValues.v1.deriv_logDeriv_neg_one := by
  refine ⟨6 * DerivAnalytic.T / π ^ 2 - 36 * Two.S ^ 2 / π ^ 4 - 1 - π ^ 2 / 12, ?_,
    DerivAnalytic.deriv_logDeriv_neg_one_eq⟩
  obtain ⟨a1, a2⟩ := q1_bounds
  obtain ⟨b1, b2⟩ := q2_bounds
  obtain ⟨c1, c2⟩ := q3_bounds
  rw [IEANTN.margin, pow_zero, one_mul, abs_le]
  constructor <;> linarith

end ZetaLogDerivValues.v1.DerivNegOne
