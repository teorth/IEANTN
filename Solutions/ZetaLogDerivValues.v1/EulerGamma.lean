/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bassem Abi-Farah
-/
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import LeanCert.Tactic.LeanCert

/-!
# `γ = 0.5772156…` to within `2 × 10⁻⁷`, kernel-checked

Mathlib only has `1/2 < γ < 2/3`. LeanCert has a tighter bracket, but proves it with
`native_decide`, and Comparator does not permit that axiom. Hence this file.

## Route

Let `b n = H n - log (n + 1/2)` and `δ n = b (n-1) - b n = log ((n+1/2)/(n-1/2)) - 1/n`.
`Real.hasSum_log_one_add_inv` at `a = n - 1/2` gives `log((n+1/2)/(n-1/2))` as
`∑ 2/(2k+1) y^(2k+1)` with `y = 1/(2n)`, so

  `1/(12n³) ≤ δ n ≤ 1/(3n(4n²-1))`,

and both bounds telescope:

  `(1/n² - 1/(n+1)²)/24 ≤ δ n ≤ (1/(n-1/2)² - 1/(n+1/2)²)/24`.

Summed from `N+1` to `M`, and combined with Mathlib's sandwich
`H M - log (M+1) < γ < H M - log M` at a large `M`, this gives at `N = 50`

  `b 50 - 1/(24·50.5²) - 1/(2M+1) < γ < b 50 - 1/(24·51²) + 1/(24(M+1)²) + 1/(2M)`,

i.e. `γ ∈ [0.577215662, 0.577215984]`. `H 50` is an explicit rational and `log 50.5` a
LeanCert bracket.
-/

namespace ZetaLogDerivValues.v1.EulerGamma

open Real

/-- `b n = H n - log (n + 1/2)`. -/
noncomputable def b (n : ℕ) : ℝ := (harmonic n : ℝ) - Real.log ((n : ℝ) + 1 / 2)

/-- The two-sided bound on `log(1 + a⁻¹)` at `a = x - 1/2`, `x ≥ 1`. -/
lemma log_step_bounds (x : ℝ) (hx : 1 ≤ x) :
    1 / x + 1 / (12 * x ^ 3) ≤ Real.log (1 + (x - 1 / 2)⁻¹) ∧
    Real.log (1 + (x - 1 / 2)⁻¹) ≤ 1 / x + 1 / (3 * x * (4 * x ^ 2 - 1)) := by
  have ha : 0 < x - 1 / 2 := by linarith
  have hs := hasSum_log_one_add_inv ha
  have hy : 1 / (2 * (x - 1 / 2) + 1) = 1 / (2 * x) := by ring_nf
  rw [hy] at hs
  set y : ℝ := 1 / (2 * x) with hydef
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 / 2 := by
    rw [hydef, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hterm0 : ∀ k : ℕ, 0 ≤ (2 : ℝ) * (1 / (2 * k + 1)) * y ^ (2 * k + 1) := fun k ↦ by
    positivity
  constructor
  · have h := sum_le_hasSum (Finset.range 2) (fun k _ ↦ hterm0 k) hs
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    have e : (0 : ℝ) + 2 * (1 / (2 * ((0 : ℕ) : ℝ) + 1)) * y ^ (2 * 0 + 1)
        + 2 * (1 / (2 * ((1 : ℕ) : ℝ) + 1)) * y ^ (2 * 1 + 1) = 1 / x + 1 / (12 * x ^ 3) := by
      rw [hydef]; push_cast; field_simp; ring
    linarith
  · -- dominate by `u k = (2/3) y (y²)^k + [k = 0] (4/3) y`
    have hq : y ^ 2 < 1 := by nlinarith
    have hg : HasSum (fun k : ℕ ↦ (2 / 3 * y) * (y ^ 2) ^ k) ((2 / 3 * y) * (1 - y ^ 2)⁻¹) :=
      (hasSum_geometric_of_lt_one (by positivity) hq).mul_left _
    have hd : HasSum (fun k : ℕ ↦ if k = 0 then 4 / 3 * y else 0) (4 / 3 * y) :=
      hasSum_ite_eq 0 _
    have hu := hg.add hd
    have hle : ∀ k : ℕ, (2 : ℝ) * (1 / (2 * k + 1)) * y ^ (2 * k + 1)
        ≤ (2 / 3 * y) * (y ^ 2) ^ k + (if k = 0 then 4 / 3 * y else 0) := by
      intro k
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp; ring_nf; linarith
      · simp only [Nat.pos_iff_ne_zero.mp hk, ↓reduceIte, add_zero]
        have hpow : y ^ (2 * k + 1) = y * (y ^ 2) ^ k := by rw [pow_succ, pow_mul]; ring
        rw [hpow]
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have hc : 2 * (1 / (2 * (k : ℝ) + 1)) ≤ 2 / 3 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have hp : 0 ≤ y * (y ^ 2) ^ k := by positivity
        nlinarith
    have h := hasSum_le hle hs hu
    have e : (2 / 3 * y) * (1 - y ^ 2)⁻¹ + 4 / 3 * y = 1 / x + 1 / (3 * x * (4 * x ^ 2 - 1)) := by
      have h4 : 4 * x ^ 2 - 1 ≠ 0 := by nlinarith
      have hx0 : x ≠ 0 := by linarith
      clear_value y
      subst hydef
      have h' : 1 - (1 / (2 * x)) ^ 2 = (4 * x ^ 2 - 1) / (4 * x ^ 2) := by field_simp; ring
      rw [h']
      generalize hD : 4 * x ^ 2 - 1 = D at *
      have hx2 : 4 * x ^ 2 = D + 1 := by linarith
      rw [hx2, inv_div]
      have hD1 : D + 1 ≠ 0 := by rw [← hx2]; positivity
      field_simp
      ring
    linarith

/-- `log (1 + (x - 1/2)⁻¹) = log (x + 1/2) - log (x - 1/2)`. -/
lemma log_ratio (x : ℝ) (hx : 1 ≤ x) :
    Real.log (1 + (x - 1 / 2)⁻¹) = Real.log (x + 1 / 2) - Real.log (x - 1 / 2) := by
  have ha : 0 < x - 1 / 2 := by linarith
  rw [← Real.log_div (by linarith) ha.ne']
  congr 1
  have hne := ha.ne'
  have e : x + 1 / 2 = (x - 1 / 2) + 1 := by ring
  rw [e]
  generalize x - 1 / 2 = a at *
  field_simp

/-- One step of the telescope, `b (n-1) - b n`, written at `n + 1`. -/
lemma step (n : ℕ) :
    (1 / ((n : ℝ) + 1) ^ 2 - 1 / ((n : ℝ) + 2) ^ 2) / 24 ≤ b n - b (n + 1) ∧
    b n - b (n + 1) ≤ (1 / ((n : ℝ) + 1 / 2) ^ 2 - 1 / ((n : ℝ) + 3 / 2) ^ 2) / 24 := by
  set x : ℝ := (n : ℝ) + 1 with hx
  have hx1 : 1 ≤ x := by rw [hx]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  obtain ⟨hlo, hhi⟩ := log_step_bounds x hx1
  rw [log_ratio x hx1] at hlo hhi
  have hd : b n - b (n + 1) = Real.log (x + 1 / 2) - Real.log (x - 1 / 2) - 1 / x := by
    simp only [b, harmonic_succ]
    push_cast
    have e1 : (n : ℝ) + 1 / 2 = x - 1 / 2 := by rw [hx]; ring
    have e2 : ((n : ℝ) + 1) + 1 / 2 = x + 1 / 2 := by rw [hx]
    rw [e1, e2, ← hx]
    ring
  rw [hd]
  have hx0 : 0 < x := by linarith
  constructor
  · have key : (1 / x ^ 2 - 1 / (x + 1) ^ 2) / 24 ≤ 1 / (12 * x ^ 3) := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 24)]
      have : 1 / x ^ 2 - 1 / (x + 1) ^ 2 = (2 * x + 1) / (x ^ 2 * (x + 1) ^ 2) := by
        field_simp; ring
      rw [this, div_le_iff₀ (by positivity)]
      field_simp
      nlinarith [sq_nonneg x]
    have e2 : (n : ℝ) + 2 = x + 1 := by rw [hx]; ring
    rw [e2]
    linarith
  · have hm : 0 < x - 1 / 2 := by linarith
    have key : 1 / (3 * x * (4 * x ^ 2 - 1))
        ≤ (1 / (x - 1 / 2) ^ 2 - 1 / (x + 1 / 2) ^ 2) / 24 := by
      have e1 : x + 1 / 2 = (x - 1 / 2) + 1 := by ring
      have e2 : x = (x - 1 / 2) + 1 / 2 := by ring
      rw [e1]
      conv_lhs => rw [e2]
      generalize x - 1 / 2 = a at hm ⊢
      have ha0 : a ≠ 0 := hm.ne'
      have ha1 : a + 1 ≠ 0 := by positivity
      have ha2 : 2 * a + 1 ≠ 0 := by positivity
      have l : 1 / (3 * (a + 1 / 2) * (4 * (a + 1 / 2) ^ 2 - 1))
          = 1 / (6 * a * (a + 1) * (2 * a + 1)) := by
        congr 1; ring
      have r : (1 / a ^ 2 - 1 / (a + 1) ^ 2) / 24 = (2 * a + 1) / (24 * a ^ 2 * (a + 1) ^ 2) := by
        field_simp; ring
      rw [l, r, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg a, mul_pos hm hm, mul_pos (mul_pos hm hm) hm]
    have e1 : (n : ℝ) + 1 / 2 = x - 1 / 2 := by rw [hx]; ring
    have e2 : (n : ℝ) + 3 / 2 = x + 1 / 2 := by rw [hx]; ring
    rw [e1, e2]
    linarith

/-- The telescoped bounds, `N ≤ M`. -/
lemma telescope (N M : ℕ) (hNM : N ≤ M) :
    (1 / ((N : ℝ) + 1) ^ 2 - 1 / ((M : ℝ) + 1) ^ 2) / 24 ≤ b N - b M ∧
    b N - b M ≤ (1 / ((N : ℝ) + 1 / 2) ^ 2 - 1 / ((M : ℝ) + 1 / 2) ^ 2) / 24 := by
  induction M, hNM using Nat.le_induction with
  | base => simp
  | succ M _ ih =>
    obtain ⟨s1, s2⟩ := step M
    obtain ⟨i1, i2⟩ := ih
    push_cast
    have e1 : (M : ℝ) + 1 + 1 = M + 2 := by ring
    have e2 : (M : ℝ) + 1 + 1 / 2 = M + 3 / 2 := by ring
    rw [e1, e2]
    constructor <;> linarith

/-- `log (1 + t) ≤ t`. -/
lemma log_one_add_le (t : ℝ) (ht : 0 ≤ t) : Real.log (1 + t) ≤ t := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + t); linarith

/-- The general sandwich, in terms of `b N`, valid for every `M ≥ max N 1`. -/
lemma gamma_sandwich (N M : ℕ) (hNM : N ≤ M) (hM : 1 ≤ M) :
    b N - (1 / ((N : ℝ) + 1 / 2) ^ 2) / 24 - 1 / (2 * (M : ℝ) + 1) < eulerMascheroniConstant ∧
    eulerMascheroniConstant
      < b N - (1 / ((N : ℝ) + 1) ^ 2) / 24 + (1 / ((M : ℝ) + 1) ^ 2) / 24 + 1 / (2 * (M : ℝ)) := by
  obtain ⟨t1, t2⟩ := telescope N M hNM
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hsq1 : 0 ≤ 1 / ((M : ℝ) + 1 / 2) ^ 2 := by positivity
  constructor
  · have h := eulerMascheroniSeq_lt_eulerMascheroniConstant M
    rw [eulerMascheroniSeq] at h
    -- log (M+1) = log (M+1/2) + log (1 + 1/(2M+1))
    have hl : Real.log ((M : ℝ) + 1)
        = Real.log ((M : ℝ) + 1 / 2) + Real.log (1 + 1 / (2 * (M : ℝ) + 1)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp; ring
    have hb := log_one_add_le (1 / (2 * (M : ℝ) + 1)) (by positivity)
    have hbM : b M = (harmonic M : ℝ) - Real.log ((M : ℝ) + 1 / 2) := rfl
    linarith
  · have h := eulerMascheroniConstant_lt_eulerMascheroniSeq' M
    simp only [eulerMascheroniSeq', show M ≠ 0 by omega, ↓reduceIte] at h
    have hl : Real.log ((M : ℝ) + 1 / 2)
        = Real.log (M : ℝ) + Real.log (1 + 1 / (2 * (M : ℝ))) := by
      rw [← Real.log_mul hM0.ne' (by positivity)]
      congr 1; field_simp
    have hb := log_one_add_le (1 / (2 * (M : ℝ))) (by positivity)
    have hbM : b M = (harmonic M : ℝ) - Real.log ((M : ℝ) + 1 / 2) := rfl
    linarith

lemma harmonic_50 :
    harmonic 50 = (13943237577224054960759 : ℚ) / 3099044504245996706400 := by
  simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma log_505_ge : (3921973336 : ℝ) / 1000000000 ≤ Real.log (101 / 2) := by
  leancert (trust := kernel)

lemma log_505_le : Real.log (101 / 2) ≤ (3921973337 : ℝ) / 1000000000 := by
  leancert (trust := kernel)

/-- **`γ ∈ [0.577215662, 0.577215984]`.** -/
theorem gamma_bounds :
    (577215662 : ℝ) / 10 ^ 9 ≤ eulerMascheroniConstant ∧
    eulerMascheroniConstant ≤ (577215984 : ℝ) / 10 ^ 9 := by
  obtain ⟨h1, h2⟩ := gamma_sandwich 50 (10 ^ 10) (by norm_num) (by norm_num)
  have hH : ((harmonic 50 : ℚ) : ℝ) = (13943237577224054960759 : ℝ) / 3099044504245996706400 := by
    rw [harmonic_50]; push_cast; ring
  have hb : b 50 = (13943237577224054960759 : ℝ) / 3099044504245996706400 - Real.log (101 / 2) := by
    rw [b, hH]; norm_num
  rw [hb] at h1 h2
  have l1 := log_505_ge
  have l2 := log_505_le
  push_cast at h1 h2
  norm_num at h1 h2
  constructor <;> linarith

end ZetaLogDerivValues.v1.EulerGamma
