/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Chebyshev
import Pocklington

/-!
# Certified integer log bounds and Chebyshev `ψ` gap checker

Provides:
1. Rational lower and upper bounds on `Real.log n` from `log((1 + t)/(1 - t))` at `2 ^ k ≤ n`,
   scaled by `10 ^ 6`.
2. Monotonicity of `x ↦ x ± 0.0220646 * x / Real.log x` on `[89909, ∞)`.
3. A single-pass pure-`ℕ` gap checker `checkBlock` verifying both lower (`5.5b*`) and upper
   (`5.5a*`) bounds across `(11776, 211949]` from anchor bounds at `x₀ = 11776` and `x₁ = 211949`.
-/

namespace Schoenfeld1976PsiLog.LogBounds

open Real Schoenfeld1976PsiLog.Pocklington

/-- Fixed-point scale `10 ^ 6`. -/
def SCALE : ℕ := 1000000

/-- Lower bound `6931471803 / 10^10 ≤ Real.log 2`. -/
def LOG2_LB : ℕ := 6931471803

/-- Upper bound `Real.log 2 ≤ 6931471808 / 10^10`. -/
def LOG2_UB : ℕ := 6931471808

/-- Left anchor `x₀ = 11776`, lower bound `(11776 - 87.899) * 10^6 ≤ ψ(11776) * 10^6`. -/
def X0 : ℕ := 11776
def PSI_X0_LB : ℕ := 11688101000

/-- Right anchor `x₁ = 211949`, upper bound `ψ(211949) * 10^6 ≤ (211949 + 368.304) * 10^6`. -/
def X1 : ℕ := 211949
def PSI_X1_UB : ℕ := 212317304000

/-- Scaled lower bound on `Real.log p` for `2 ^ k ≤ p`. -/
def logLbScaled (k p : ℕ) : ℕ :=
  let c := 2 ^ k
  let u := p - c
  let v := p + c
  let t0 := (k * LOG2_LB) / 10000
  let t1 := (2 * SCALE * u) / v
  let t3 := (2 * SCALE * u * u * u) / (3 * v * v * v)
  let t5 := (2 * SCALE * u * u * u * u * u) / (5 * v * v * v * v * v)
  t0 + t1 + t3 + t5

/-- Scaled upper bound on `Real.log n` for `2 ^ k ≤ n`. -/
def logUbScaled (k n : ℕ) : ℕ :=
  let c := 2 ^ k
  let u := n - c
  let v := n + c
  let t0 := (k * LOG2_UB + 9999) / 10000
  let t1 := (2 * SCALE * u + v - 1) / v
  let t3 := (2 * SCALE * u * u * u + 3 * v * v * v - 1) / (3 * v * v * v)
  let den5 := 20 * n * c * v * v * v
  let t5 := (2 * SCALE * u * u * u * u * u + den5 - 1) / den5
  t0 + t1 + t3 + t5

/-- `floor(log₂ n)` for `n ≥ 1`, sufficient for `n ≤ 2^20`. -/
def log2Nat (n : ℕ) : ℕ :=
  if n < 2 ^ 17 then
    if n < 2 ^ 16 then
      if n < 2 ^ 15 then
        if n < 2 ^ 14 then 13 else 14
      else 15
    else 16
  else 17

private theorem two_pow_log2Nat_le {n : ℕ} (h1 : 2 ^ 13 ≤ n) (h2 : n < 2 ^ 18) :
    2 ^ log2Nat n ≤ n := by
  unfold log2Nat
  split_ifs <;> omega

/-! ### Analytic `log((1 + t) / (1 - t))` Taylor bounds on `[0, 1)` -/

private theorem log_ratio_ge_poly5 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5) ≤ Real.log ((1 + t) / (1 - t)) := by
  let g : ℝ → ℝ := fun x ↦ Real.log ((1 + x) / (1 - x)) - 2 * (x + x ^ 3 / 3 + x ^ 5 / 5)
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt g (2 * x ^ 6 / (1 - x ^ 2)) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 ht1
    have h1p : (1 + x : ℝ) ≠ 0 := by linarith
    have h1m : (1 - x : ℝ) ≠ 0 := by linarith
    have hdiv : HasDerivAt (fun y : ℝ ↦ (1 + y) / (1 - y))
        ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) x :=
      ((hasDerivAt_id x).const_add 1).div ((hasDerivAt_id x).const_sub 1) h1m
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log ((1 + y) / (1 - y)))
        (((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) / ((1 + x) / (1 - x))) x :=
      hdiv.log (div_ne_zero h1p h1m)
    have hpoly : HasDerivAt (fun y : ℝ ↦ 2 * (y + y ^ 3 / 3 + y ^ 5 / 5))
        (2 * (1 + 3 * x ^ 2 / 3 + 5 * x ^ 4 / 5)) x := by
      have h1 := hasDerivAt_id x
      have h3 := (hasDerivAt_pow 3 x).div_const 3
      have h5 := (hasDerivAt_pow 5 x).div_const 5
      simpa using ((h1.add h3).add h5).const_mul 2
    have hsub := hlog.sub hpoly
    have hval : ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) / ((1 + x) / (1 - x)) -
        2 * (1 + 3 * x ^ 2 / 3 + 5 * x ^ 4 / 5) = 2 * x ^ 6 / (1 - x ^ 2) := by
      have h1mx2 : 1 - x ^ 2 ≠ 0 := by nlinarith
      field_simp [h1p, h1m, h1mx2]
      ring
    rw [← hval]
    exact hsub
  have hmono : MonotoneOn g (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
    · exact fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hderiv x hx').deriv]
      have hx1 : x < 1 := lt_of_le_of_lt hx'.2 ht1
      have hden : 0 < 1 - x ^ 2 := by nlinarith [hx'.1]
      positivity
  have h0 : g 0 ≤ g t := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0
  simp only [g] at h0
  linarith

private theorem log_ratio_le_poly5_rem {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log ((1 + t) / (1 - t)) ≤ 2 * (t + t ^ 3 / 3 + t ^ 5 / (5 * (1 - t ^ 2))) := by
  let g : ℝ → ℝ := fun x ↦
    2 * (x + x ^ 3 / 3 + x ^ 5 / (5 * (1 - x ^ 2))) - Real.log ((1 + x) / (1 - x))
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt g (4 * x ^ 6 / (5 * (1 - x ^ 2) ^ 2)) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 ht1
    have h1p : (1 + x : ℝ) ≠ 0 := by linarith
    have h1m : (1 - x : ℝ) ≠ 0 := by linarith
    have h1mx2 : 1 - x ^ 2 ≠ 0 := by nlinarith
    have hdiv : HasDerivAt (fun y : ℝ ↦ (1 + y) / (1 - y))
        ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) x :=
      ((hasDerivAt_id x).const_add 1).div ((hasDerivAt_id x).const_sub 1) h1m
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log ((1 + y) / (1 - y)))
        (((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) / ((1 + x) / (1 - x))) x :=
      hdiv.log (div_ne_zero h1p h1m)
    have hden : HasDerivAt (fun y : ℝ ↦ 5 * (1 - y ^ 2)) (5 * (-(2 * x))) x := by
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
      simpa using (hsq.const_sub 1).const_mul 5
    have hrem : HasDerivAt (fun y : ℝ ↦ y ^ 5 / (5 * (1 - y ^ 2)))
        ((5 * x ^ 4 * (5 * (1 - x ^ 2)) - x ^ 5 * (5 * -(2 * x))) / (5 * (1 - x ^ 2)) ^ 2) x := by
      have h5 : HasDerivAt (fun y : ℝ ↦ y ^ 5) (5 * x ^ 4) x := by
        simpa using hasDerivAt_pow 5 x
      exact h5.div hden (mul_ne_zero (by norm_num) h1mx2)
    have hpoly : HasDerivAt (fun y : ℝ ↦ 2 * (y + y ^ 3 / 3 + y ^ 5 / (5 * (1 - y ^ 2))))
        (2 * (1 + 3 * x ^ 2 / 3 +
          (5 * x ^ 4 * (5 * (1 - x ^ 2)) - x ^ 5 * (5 * -(2 * x))) / (5 * (1 - x ^ 2)) ^ 2)) x := by
      have h1 := hasDerivAt_id x
      have h3 := (hasDerivAt_pow 3 x).div_const 3
      simpa using ((h1.add h3).add hrem).const_mul 2
    have hsub := hpoly.sub hlog
    have hval : 2 * (1 + 3 * x ^ 2 / 3 +
          (5 * x ^ 4 * (5 * (1 - x ^ 2)) - x ^ 5 * (5 * -(2 * x))) / (5 * (1 - x ^ 2)) ^ 2) -
        ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) / ((1 + x) / (1 - x)) =
        4 * x ^ 6 / (5 * (1 - x ^ 2) ^ 2) := by
      field_simp [h1p, h1m, h1mx2]
      ring
    rw [← hval]
    exact hsub
  have hmono : MonotoneOn g (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
    · exact fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hderiv x hx').deriv]
      positivity
  have h0 : g 0 ≤ g t := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0
  simp only [g] at h0
  linarith

private theorem nat_div_le_real_div (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem real_div_le_nat_ceil_div (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have h : a ≤ (a + b - 1) / b * b := by
    have h1 := Nat.div_add_mod (a + b - 1) b
    have h2 := Nat.mod_lt (a + b - 1) hb
    have hmul : b * ((a + b - 1) / b) = (a + b - 1) / b * b := Nat.mul_comm _ _
    omega
  exact_mod_cast h

/-- Soundness of `logLbScaled`: `(logLbScaled k p : ℝ) / 10^6 ≤ Real.log p`. -/
theorem logLbScaled_le_log {k p : ℕ} (hkp : 2 ^ k ≤ p) :
    (logLbScaled k p : ℝ) / (SCALE : ℝ) ≤ Real.log (p : ℝ) := by
  have hc_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le hc_pos (by exact_mod_cast hkp)
  set c : ℕ := 2 ^ k
  set u : ℕ := p - c
  set v : ℕ := p + c
  have hu_cast : (u : ℝ) = (p : ℝ) - (c : ℝ) := Nat.cast_sub hkp
  have hv_cast : (v : ℝ) = (p : ℝ) + (c : ℝ) := Nat.cast_add p c
  have hc_npos : 0 < c := Nat.two_pow_pos k
  have hv_pos : 0 < v := by omega
  have hv_rpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv_pos
  set t : ℝ := (u : ℝ) / (v : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := by
    rw [div_lt_one hv_rpos, hu_cast, hv_cast]; linarith
  have hratio : (1 + t) / (1 - t) = (p : ℝ) / (c : ℝ) := by
    have h1mt : 1 - t = 2 * (c : ℝ) / (v : ℝ) := by
      rw [show t = (u : ℝ) / (v : ℝ) from rfl, hu_cast, hv_cast]
      field_simp [hv_rpos.ne']; ring
    have h1pt : 1 + t = 2 * (p : ℝ) / (v : ℝ) := by
      rw [show t = (u : ℝ) / (v : ℝ) from rfl, hu_cast, hv_cast]
      field_simp [hv_rpos.ne']; ring
    rw [h1pt, h1mt]
    field_simp [hv_rpos.ne', hc_pos.ne']
  have hlog_split : Real.log (p : ℝ) = (k : ℝ) * Real.log 2 + Real.log ((1 + t) / (1 - t)) := by
    rw [hratio, Real.log_div hp_pos.ne' hc_pos.ne']
    have hlc : Real.log (c : ℝ) = (k : ℝ) * Real.log 2 := by
      rw [show (c : ℝ) = (2 : ℝ) ^ k by push_cast [c]; rfl, Real.log_pow]
    linarith
  have hpoly := log_ratio_ge_poly5 ht0 ht1
  have hlog2 : (LOG2_LB : ℝ) / 10000000000 ≤ Real.log 2 := by
    norm_num [LOG2_LB]; linarith [Real.log_two_gt_d9]
  have ht0_le : (((k * LOG2_LB) / 10000 : ℕ) : ℝ) / (SCALE : ℝ) ≤ (k : ℝ) * Real.log 2 := by
    have h1 := nat_div_le_real_div (k * LOG2_LB) 10000 (by norm_num)
    push_cast at h1
    have h2 : ((k : ℝ) * (LOG2_LB : ℝ) / 10000) / (SCALE : ℝ) =
        (k : ℝ) * ((LOG2_LB : ℝ) / 10000000000) := by norm_num [SCALE]; ring
    calc (((k * LOG2_LB) / 10000 : ℕ) : ℝ) / (SCALE : ℝ)
        ≤ ((k : ℝ) * (LOG2_LB : ℝ) / 10000) / (SCALE : ℝ) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = (k : ℝ) * ((LOG2_LB : ℝ) / 10000000000) := h2
      _ ≤ (k : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg k)
  have ht1_le : (((2 * SCALE * u) / v : ℕ) : ℝ) / (SCALE : ℝ) ≤ 2 * t := by
    have h1 := nat_div_le_real_div (2 * SCALE * u) v hv_pos
    push_cast at h1
    calc (((2 * SCALE * u) / v : ℕ) : ℝ) / (SCALE : ℝ)
        ≤ (2 * (SCALE : ℝ) * (u : ℝ) / (v : ℝ)) / (SCALE : ℝ) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = 2 * t := by rw [show t = (u : ℝ) / (v : ℝ) from rfl]; field_simp [show (SCALE : ℝ) ≠ 0 by norm_num [SCALE]]
  have ht3_le : (((2 * SCALE * u * u * u) / (3 * v * v * v) : ℕ) : ℝ) / (SCALE : ℝ) ≤
      2 * (t ^ 3 / 3) := by
    have h1 := nat_div_le_real_div (2 * SCALE * u * u * u) (3 * v * v * v) (by positivity)
    push_cast at h1
    calc (((2 * SCALE * u * u * u) / (3 * v * v * v) : ℕ) : ℝ) / (SCALE : ℝ)
        ≤ (2 * (SCALE : ℝ) * (u : ℝ) * (u : ℝ) * (u : ℝ) / (3 * (v : ℝ) * (v : ℝ) * (v : ℝ))) / (SCALE : ℝ) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = 2 * (t ^ 3 / 3) := by
          rw [show t = (u : ℝ) / (v : ℝ) from rfl]
          field_simp [show (SCALE : ℝ) ≠ 0 by norm_num [SCALE], hv_rpos.ne']
  have ht5_le : (((2 * SCALE * u * u * u * u * u) / (5 * v * v * v * v * v) : ℕ) : ℝ) / (SCALE : ℝ) ≤
      2 * (t ^ 5 / 5) := by
    have h1 := nat_div_le_real_div (2 * SCALE * u * u * u * u * u) (5 * v * v * v * v * v) (by positivity)
    push_cast at h1
    calc (((2 * SCALE * u * u * u * u * u) / (5 * v * v * v * v * v) : ℕ) : ℝ) / (SCALE : ℝ)
        ≤ (2 * (SCALE : ℝ) * (u : ℝ) * (u : ℝ) * (u : ℝ) * (u : ℝ) * (u : ℝ) /
            (5 * (v : ℝ) * (v : ℝ) * (v : ℝ) * (v : ℝ) * (v : ℝ))) / (SCALE : ℝ) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = 2 * (t ^ 5 / 5) := by
          rw [show t = (u : ℝ) / (v : ℝ) from rfl]
          field_simp [show (SCALE : ℝ) ≠ 0 by norm_num [SCALE], hv_rpos.ne']
  unfold logLbScaled
  simp only [Nat.cast_add, add_div]
  change (((k * LOG2_LB) / 10000 : ℕ) : ℝ) / (SCALE : ℝ) +
      (((2 * SCALE * u) / v : ℕ) : ℝ) / (SCALE : ℝ) +
      (((2 * SCALE * u * u * u) / (3 * v * v * v) : ℕ) : ℝ) / (SCALE : ℝ) +
      (((2 * SCALE * u * u * u * u * u) / (5 * v * v * v * v * v) : ℕ) : ℝ) / (SCALE : ℝ) ≤
      Real.log (p : ℝ)
  linarith

/-- Soundness of `logUbScaled`: `Real.log n ≤ (logUbScaled k n : ℝ) / 10^6`. -/
theorem log_le_logUbScaled {k n : ℕ} (hkn : 2 ^ k ≤ n) :
    Real.log (n : ℝ) ≤ (logUbScaled k n : ℝ) / (SCALE : ℝ) := by
  have hc_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hc_pos (by exact_mod_cast hkn)
  set c : ℕ := 2 ^ k
  set u : ℕ := n - c
  set v : ℕ := n + c
  have hu_cast : (u : ℝ) = (n : ℝ) - (c : ℝ) := Nat.cast_sub hkn
  have hv_cast : (v : ℝ) = (n : ℝ) + (c : ℝ) := Nat.cast_add n c
  have hc_npos : 0 < c := Nat.two_pow_pos k
  have hv_pos : 0 < v := by omega
  have hv_rpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv_pos
  set t : ℝ := (u : ℝ) / (v : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := by
    rw [div_lt_one hv_rpos, hu_cast, hv_cast]; linarith
  have hratio : (1 + t) / (1 - t) = (n : ℝ) / (c : ℝ) := by
    have h1mt : 1 - t = 2 * (c : ℝ) / (v : ℝ) := by
      rw [show t = (u : ℝ) / (v : ℝ) from rfl, hu_cast, hv_cast]
      field_simp [hv_rpos.ne']; ring
    have h1pt : 1 + t = 2 * (n : ℝ) / (v : ℝ) := by
      rw [show t = (u : ℝ) / (v : ℝ) from rfl, hu_cast, hv_cast]
      field_simp [hv_rpos.ne']; ring
    rw [h1pt, h1mt]
    field_simp [hv_rpos.ne', hc_pos.ne']
  have hlog_split : Real.log (n : ℝ) = (k : ℝ) * Real.log 2 + Real.log ((1 + t) / (1 - t)) := by
    rw [hratio, Real.log_div hn_pos.ne' hc_pos.ne']
    have hlc : Real.log (c : ℝ) = (k : ℝ) * Real.log 2 := by
      rw [show (c : ℝ) = (2 : ℝ) ^ k by push_cast [c]; rfl, Real.log_pow]
    linarith
  have hpoly := log_ratio_le_poly5_rem ht0 ht1
  have hlog2 : Real.log 2 ≤ (LOG2_UB : ℝ) / 10000000000 := by
    norm_num [LOG2_UB]; linarith [Real.log_two_lt_d9]
  have ht0_ge : (k : ℝ) * Real.log 2 ≤ (((k * LOG2_UB + 9999) / 10000 : ℕ) : ℝ) / (SCALE : ℝ) := by
    have h1 := real_div_le_nat_ceil_div (k * LOG2_UB) 10000 (by norm_num)
    push_cast at h1
    have h2 : ((k : ℝ) * (LOG2_UB : ℝ) / 10000) / (SCALE : ℝ) =
        (k : ℝ) * ((LOG2_UB : ℝ) / 10000000000) := by norm_num [SCALE]; ring
    calc (k : ℝ) * Real.log 2
        ≤ (k : ℝ) * ((LOG2_UB : ℝ) / 10000000000) :=
          mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg k)
      _ = ((k : ℝ) * (LOG2_UB : ℝ) / 10000) / (SCALE : ℝ) := h2.symm
      _ ≤ (((k * LOG2_UB + 9999) / 10000 : ℕ) : ℝ) / (SCALE : ℝ) :=
          div_le_div_of_nonneg_right h1 (by positivity)
  have ht1_ge : 2 * t ≤ (((2 * SCALE * u + v - 1) / v : ℕ) : ℝ) / (SCALE : ℝ) := by
    have h1 := real_div_le_nat_ceil_div (2 * SCALE * u) v hv_pos
    push_cast at h1
    calc 2 * t = (2 * (SCALE : ℝ) * (u : ℝ) / (v : ℝ)) / (SCALE : ℝ) := by
          rw [show t = (u : ℝ) / (v : ℝ) from rfl]; field_simp [show (SCALE : ℝ) ≠ 0 by norm_num [SCALE]]
      _ ≤ (((2 * SCALE * u + v - 1) / v : ℕ) : ℝ) / (SCALE : ℝ) :=
          div_le_div_of_nonneg_right h1 (by positivity)
  have ht3_ge : 2 * (t ^ 3 / 3) ≤
      (((2 * SCALE * u * u * u + 3 * v * v * v - 1) / (3 * v * v * v) : ℕ) : ℝ) / (SCALE : ℝ) := by
    have h1 := real_div_le_nat_ceil_div (2 * SCALE * u * u * u) (3 * v * v * v) (by positivity)
    push_cast at h1
    calc 2 * (t ^ 3 / 3)
        = (2 * (SCALE : ℝ) * (u : ℝ) * (u : ℝ) * (u : ℝ) /
            (3 * (v : ℝ) * (v : ℝ) * (v : ℝ))) / (SCALE : ℝ) := by
          rw [show t = (u : ℝ) / (v : ℝ) from rfl]
          field_simp [show (SCALE : ℝ) ≠ 0 by norm_num [SCALE], hv_rpos.ne']
      _ ≤ (((2 * SCALE * u * u * u + 3 * v * v * v - 1) / (3 * v * v * v) : ℕ) : ℝ) / (SCALE : ℝ) :=
          div_le_div_of_nonneg_right h1 (by positivity)
  have hden5_pos : 0 < 20 * n * c * v * v * v := by
    have hc_npos : 0 < c := by positivity
    have hn_npos : 0 < n := by omega
    positivity
  have ht5_ge : 2 * (t ^ 5 / (5 * (1 - t ^ 2))) ≤
      (((2 * SCALE * u * u * u * u * u + 20 * n * c * v * v * v - 1) /
        (20 * n * c * v * v * v) : ℕ) : ℝ) / (SCALE : ℝ) := by
    have h1 := real_div_le_nat_ceil_div (2 * SCALE * u * u * u * u * u)
      (20 * n * c * v * v * v) hden5_pos
    push_cast at h1
    have h1mt2 : 1 - t ^ 2 = 4 * (n : ℝ) * (c : ℝ) / (v : ℝ) ^ 2 := by
      rw [show t = (u : ℝ) / (v : ℝ) from rfl, hu_cast, hv_cast]
      field_simp [hv_rpos.ne']
      ring
    calc 2 * (t ^ 5 / (5 * (1 - t ^ 2)))
        = (2 * (SCALE : ℝ) * (u : ℝ) * (u : ℝ) * (u : ℝ) * (u : ℝ) * (u : ℝ) /
            (20 * (n : ℝ) * (c : ℝ) * (v : ℝ) * (v : ℝ) * (v : ℝ))) / (SCALE : ℝ) := by
          rw [h1mt2, show t = (u : ℝ) / (v : ℝ) from rfl]
          field_simp [show (SCALE : ℝ) ≠ 0 by norm_num [SCALE], hv_rpos.ne', hn_pos.ne', hc_pos.ne']
          ring
      _ ≤ (((2 * SCALE * u * u * u * u * u + 20 * n * c * v * v * v - 1) /
            (20 * n * c * v * v * v) : ℕ) : ℝ) / (SCALE : ℝ) :=
          div_le_div_of_nonneg_right h1 (by positivity)
  unfold logUbScaled
  simp only [Nat.cast_add, add_div]
  change Real.log (n : ℝ) ≤
      (((k * LOG2_UB + 9999) / 10000 : ℕ) : ℝ) / (SCALE : ℝ) +
      (((2 * SCALE * u + v - 1) / v : ℕ) : ℝ) / (SCALE : ℝ) +
      (((2 * SCALE * u * u * u + 3 * v * v * v - 1) / (3 * v * v * v) : ℕ) : ℝ) / (SCALE : ℝ) +
      (((2 * SCALE * u * u * u * u * u + 20 * n * c * v * v * v - 1) /
        (20 * n * c * v * v * v) : ℕ) : ℝ) / (SCALE : ℝ)
  linarith

/-! ### Monotonicity of `x ↦ x ± 0.0220646 * x / log x` on `[10, ∞)` -/

theorem mono_sub_c_x_div_log :
    MonotoneOn (fun x : ℝ ↦ x - 0.0220646 * x / Real.log x) (Set.Ici 10) := by
  have hderiv : ∀ x ∈ Set.Ici (10 : ℝ),
      HasDerivAt (fun y : ℝ ↦ y - 0.0220646 * y / Real.log y)
        (1 - 0.0220646 * (Real.log x - 1) / (Real.log x) ^ 2) x := by
    intro x hx
    have hxpos : (0 : ℝ) < x := by linarith [Set.mem_Ici.mp hx]
    have hlog1 : (1 : ℝ) < Real.log x := by
      have he : Real.exp 1 < x := by linarith [Real.exp_one_lt_d9, Set.mem_Ici.mp hx]
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) he
    have hlog0 : Real.log x ≠ 0 := by linarith
    have h1 := hasDerivAt_id x
    have hnum : HasDerivAt (fun y : ℝ ↦ 0.0220646 * y) (0.0220646 * 1) x :=
      h1.const_mul 0.0220646
    have hq := hnum.div (Real.hasDerivAt_log hxpos.ne') hlog0
    have hsub := h1.sub hq
    have hval : 1 - (0.0220646 * 1 * Real.log x - 0.0220646 * x * x⁻¹) / (Real.log x) ^ 2 =
        1 - 0.0220646 * (Real.log x - 1) / (Real.log x) ^ 2 := by
      field_simp [hxpos.ne', hlog0]
    rw [← hval]
    exact hsub
  refine monotoneOn_of_deriv_nonneg (convex_Ici 10) ?_ ?_ ?_
  · exact fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  · exact fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' := interior_subset hx
    rw [(hderiv x hx').deriv]
    have hlog1 : (1 : ℝ) < Real.log x := by
      have he : Real.exp 1 < x := by linarith [Real.exp_one_lt_d9, Set.mem_Ici.mp hx']
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) he
    have hsq : (0 : ℝ) < (Real.log x) ^ 2 := sq_pos_of_pos (by linarith)
    have hnum_le : 0.0220646 * (Real.log x - 1) ≤ (Real.log x) ^ 2 := by nlinarith
    have hdiv_le : 0.0220646 * (Real.log x - 1) / (Real.log x) ^ 2 ≤ 1 :=
      (div_le_one hsq).mpr hnum_le
    linarith

theorem mono_add_c_x_div_log :
    MonotoneOn (fun x : ℝ ↦ x + 0.0220646 * x / Real.log x) (Set.Ici 10) := by
  have hderiv : ∀ x ∈ Set.Ici (10 : ℝ),
      HasDerivAt (fun y : ℝ ↦ y + 0.0220646 * y / Real.log y)
        (1 + 0.0220646 * (Real.log x - 1) / (Real.log x) ^ 2) x := by
    intro x hx
    have hxpos : (0 : ℝ) < x := by linarith [Set.mem_Ici.mp hx]
    have hlog1 : (1 : ℝ) < Real.log x := by
      have he : Real.exp 1 < x := by linarith [Real.exp_one_lt_d9, Set.mem_Ici.mp hx]
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) he
    have hlog0 : Real.log x ≠ 0 := by linarith
    have h1 := hasDerivAt_id x
    have hnum : HasDerivAt (fun y : ℝ ↦ 0.0220646 * y) (0.0220646 * 1) x :=
      h1.const_mul 0.0220646
    have hq := hnum.div (Real.hasDerivAt_log hxpos.ne') hlog0
    have hadd := h1.add hq
    have hval : 1 + (0.0220646 * 1 * Real.log x - 0.0220646 * x * x⁻¹) / (Real.log x) ^ 2 =
        1 + 0.0220646 * (Real.log x - 1) / (Real.log x) ^ 2 := by
      field_simp [hxpos.ne', hlog0]
    rw [← hval]
    exact hadd
  refine monotoneOn_of_deriv_nonneg (convex_Ici 10) ?_ ?_ ?_
  · exact fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  · exact fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' := interior_subset hx
    rw [(hderiv x hx').deriv]
    have hlog1 : (1 : ℝ) < Real.log x := by
      have he : Real.exp 1 < x := by linarith [Real.exp_one_lt_d9, Set.mem_Ici.mp hx']
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) he
    positivity

/-! ### Chebyshev `ψ` single-step inequality and gap checker -/

theorem psi_nat_mono {a b : ℕ} (hab : a ≤ b) : Chebyshev.psi (a : ℝ) ≤ Chebyshev.psi (b : ℝ) := by
  unfold Chebyshev.psi
  simp only [Nat.floor_natCast]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right hab)
    (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)

theorem psi_eq_psi_floor (x : ℝ) : Chebyshev.psi x = Chebyshev.psi (⌊x⌋₊ : ℝ) := by
  unfold Chebyshev.psi
  simp only [Nat.floor_natCast]

theorem psi_add_vonMangoldt_le {a b : ℕ} (hab : a < b) :
    Chebyshev.psi (a : ℝ) + ArithmeticFunction.vonMangoldt b ≤ Chebyshev.psi (b : ℝ) := by
  unfold Chebyshev.psi
  simp only [Nat.floor_natCast]
  have hsub : Finset.Ioc 0 a ⊆ Finset.Ioc 0 b := Finset.Ioc_subset_Ioc_right hab.le
  have hsplit : ∑ n ∈ Finset.Ioc 0 b, ArithmeticFunction.vonMangoldt n =
      (∑ n ∈ Finset.Ioc 0 a, ArithmeticFunction.vonMangoldt n) +
      ∑ n ∈ Finset.Ioc a b, ArithmeticFunction.vonMangoldt n := by
    rw [← Finset.sum_union (by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_Ioc] at hm1 hm2
      omega)]
    congr 1
    ext m
    simp only [Finset.mem_Ioc, Finset.mem_union]
    omega
  rw [hsplit]
  have hb_mem : b ∈ Finset.Ioc a b := Finset.mem_Ioc.mpr ⟨hab, le_rfl⟩
  have hle : ArithmeticFunction.vonMangoldt b ≤
      ∑ n ∈ Finset.Ioc a b, ArithmeticFunction.vonMangoldt n :=
    Finset.single_le_sum (f := fun n ↦ ArithmeticFunction.vonMangoldt n)
      (fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg) hb_mem
  linarith

/-- Checks a single prime/prime-power gap `[prev_n, e.val)` for BOTH `(5.5b*)` (lower on
`[89909, 200950]`) and `(5.5a*)` (upper on `[161971, 195070]`), advancing `(prev_n, pref_sum)`. -/
def checkStep (sTotal : ℕ) (st : ℕ × ℕ) (e : PsiEntry) : Option (ℕ × ℕ) :=
  let prev := st.1
  let pref := st.2
  let cur := e.val
  if prev < cur && checkEntry e then
    let okLeft :=
      if prev ≤ 200950 && 89909 < cur then
        let m := min 200950 cur
        let lu := logUbScaled (log2Nat m) m
        let flb := (220646 * m * 100000) / lu
        decide (m * SCALE < PSI_X0_LB + pref + flb)
      else true
    let okRight :=
      if prev ≤ 195070 && 161971 < cur then
        let m := max 161971 prev
        let lu := logUbScaled (log2Nat m) m
        let flb := (220646 * m * 100000) / lu
        decide (PSI_X1_UB + pref < sTotal + m * SCALE + flb)
      else true
    if okLeft && okRight then
      some (cur, pref + logLbScaled e.k e.base)
    else none
  else none

/-- Structurally recursive fold of `checkStep` over a list of certified entries (zero `Monad` overhead). -/
def checkBlock (sTotal : ℕ) : ℕ × ℕ → List PsiEntry → Option (ℕ × ℕ)
  | st, [] => some st
  | st, e :: rest =>
    match checkStep sTotal st e with
    | none => none
    | some st1 => checkBlock sTotal st1 rest

theorem checkBlock_append (sTotal : ℕ) (st0 st1 st2 : ℕ × ℕ) (l1 l2 : List PsiEntry)
    (h1 : checkBlock sTotal st0 l1 = some st1)
    (h2 : checkBlock sTotal st1 l2 = some st2) :
    checkBlock sTotal st0 (l1 ++ l2) = some st2 := by
  induction l1 generalizing st0 with
  | nil =>
    simp only [checkBlock, Option.some.injEq] at h1
    subst h1
    exact h2
  | cons e rest ih =>
    simp only [List.cons_append, checkBlock] at h1 ⊢
    cases hstep : checkStep sTotal st0 e with
    | none => simp [hstep] at h1
    | some st' =>
      rw [hstep] at h1
      exact ih st' h1

private theorem flb_div_scale_le {m : ℕ} (hm1 : 2 ^ 13 ≤ m) (hm2 : m < 2 ^ 18) :
    (((220646 * m * 100000) / logUbScaled (log2Nat m) m : ℕ) : ℝ) / (SCALE : ℝ) ≤
      0.0220646 * (m : ℝ) / Real.log (m : ℝ) := by
  have hk := two_pow_log2Nat_le hm1 hm2
  have hlu := log_le_logUbScaled hk
  have hm_pos : (1 : ℝ) < (m : ℝ) := by
    have : (8192 : ℕ) ≤ m := by omega
    exact_mod_cast (by omega : 1 < m)
  have hlog_pos : (0 : ℝ) < Real.log (m : ℝ) := Real.log_pos hm_pos
  set lu : ℕ := logUbScaled (log2Nat m) m
  have hlu_rpos : (0 : ℝ) < (lu : ℝ) := by
    have : (0 : ℝ) < (lu : ℝ) / (SCALE : ℝ) := lt_of_lt_of_le hlog_pos hlu
    have hsc : (0 : ℝ) < (SCALE : ℝ) := by norm_num [SCALE]
    exact (div_pos_iff_of_pos_right hsc).mp this
  have hlu_pos : 0 < lu := by exact_mod_cast hlu_rpos
  have hdiv := nat_div_le_real_div (220646 * m * 100000) lu hlu_pos
  push_cast at hdiv
  calc (((220646 * m * 100000) / lu : ℕ) : ℝ) / (SCALE : ℝ)
      ≤ ((220646 * (m : ℝ) * 100000) / (lu : ℝ)) / (SCALE : ℝ) :=
        div_le_div_of_nonneg_right hdiv (by positivity)
    _ = 0.0220646 * (m : ℝ) / ((lu : ℝ) / (SCALE : ℝ)) := by
        field_simp [show (SCALE : ℝ) ≠ 0 by norm_num [SCALE], hlu_rpos.ne']
        norm_num [SCALE]
    _ ≤ 0.0220646 * (m : ℝ) / Real.log (m : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hlog_pos hlu

/-- Master soundness theorem for `checkBlock`: proves BOTH `(5.5b*)` lower bound on
`[89909, 200950]` and `(5.5a*)` upper bound on `[161971, 195070]` in a single pass. -/
theorem checkBlock_sound (sTotal : ℕ) :
    ∀ (es : List PsiEntry) (n0 p0 nEnd pEnd : ℕ),
      checkBlock sTotal (n0, p0) es = some (nEnd, pEnd) →
      (PSI_X0_LB + p0 : ℝ) / (SCALE : ℝ) ≤ Chebyshev.psi (n0 : ℝ) →
      Chebyshev.psi (nEnd : ℝ) + ((sTotal : ℝ) / (SCALE : ℝ)) ≤
        (PSI_X1_UB + pEnd : ℝ) / (SCALE : ℝ) →
      (Chebyshev.psi (n0 : ℝ) + ((sTotal : ℝ) / (SCALE : ℝ)) ≤
          (PSI_X1_UB + p0 : ℝ) / (SCALE : ℝ)) ∧
        (∀ x : ℝ, (n0 : ℝ) ≤ x → x < (nEnd : ℝ) → 89909 ≤ x → x ≤ 200950 →
          -(0.0220646 * x / Real.log x) < Chebyshev.psi x - x) ∧
        (∀ x : ℝ, (n0 : ℝ) ≤ x → x < (nEnd : ℝ) → 161971 ≤ x → x ≤ 195070 →
          Chebyshev.psi x - x < 0.0220646 * x / Real.log x) := by
  intro es
  induction es with
  | nil =>
    intro n0 p0 nEnd pEnd hchk _ hhi
    simp only [checkBlock] at hchk
    cases hchk
    refine ⟨hhi, ?_, ?_⟩
    · intro x hx1 hx2; linarith
    · intro x hx1 hx2; linarith
  | cons e rest ih =>
    intro n0 p0 nEnd pEnd hchk hlo hhi
    simp only [checkBlock] at hchk
    cases hstep : checkStep sTotal (n0, p0) e with
    | none => simp [hstep] at hchk
    | some st1 =>
      rw [hstep] at hchk
      dsimp only at hchk
      simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq, Bool.ite_eq_true_distrib,
        Option.ite_none_right_eq_some, Option.some.injEq] at hstep
      rcases hstep with ⟨⟨hprev_lt, hent⟩, ⟨hokL, hokR⟩, hst1⟩
      subst hst1
      obtain ⟨hvm, h2k⟩ := vonMangoldt_of_checkEntry hent
      have hw_le : (logLbScaled e.k e.base : ℝ) / (SCALE : ℝ) ≤
          ArithmeticFunction.vonMangoldt e.val := by
        rw [hvm]
        exact logLbScaled_le_log h2k
      have hstep_psi := psi_add_vonMangoldt_le hprev_lt
      have hlo1 : (PSI_X0_LB + ((p0 + logLbScaled e.k e.base : ℕ) : ℝ)) / (SCALE : ℝ) ≤
          Chebyshev.psi (e.val : ℝ) := by
        have : (PSI_X0_LB + ((p0 + logLbScaled e.k e.base : ℕ) : ℝ)) / (SCALE : ℝ) =
            (PSI_X0_LB + p0 : ℝ) / (SCALE : ℝ) +
              (logLbScaled e.k e.base : ℝ) / (SCALE : ℝ) := by push_cast; ring
        linarith
      obtain ⟨hhi1, hrestL, hrestR⟩ :=
        ih e.val (p0 + logLbScaled e.k e.base) nEnd pEnd hchk hlo1 hhi
      have hhi0 : Chebyshev.psi (n0 : ℝ) + (sTotal : ℝ) / (SCALE : ℝ) ≤
          (PSI_X1_UB + p0 : ℝ) / (SCALE : ℝ) := by
        have : (PSI_X1_UB + ((p0 + logLbScaled e.k e.base : ℕ) : ℝ)) / (SCALE : ℝ) =
            (PSI_X1_UB + p0 : ℝ) / (SCALE : ℝ) +
              (logLbScaled e.k e.base : ℝ) / (SCALE : ℝ) := by push_cast; ring
        linarith
      refine ⟨hhi0, ?_, ?_⟩
      · intro x hx_ge hx_lt hx89 hx200
        by_cases hxe : x < (e.val : ℝ)
        · have hprev_le_200 : n0 ≤ 200950 := by
            have : (n0 : ℝ) ≤ 200950 := le_trans hx_ge hx200
            exact_mod_cast this
          have h89_lt_cur : 89909 < e.val := by
            have : (89909 : ℝ) < (e.val : ℝ) := lt_of_le_of_lt hx89 hxe
            exact_mod_cast this
          have hokL' : min 200950 e.val * SCALE <
              PSI_X0_LB + p0 +
                (220646 * min 200950 e.val * 100000) /
                  logUbScaled (log2Nat (min 200950 e.val)) (min 200950 e.val) := by
            simp only [hprev_le_200, h89_lt_cur, true_and, ↓reduceIte] at hokL
            exact hokL
          set m : ℕ := min 200950 e.val
          have hm_ge : (89909 : ℕ) ≤ m := by omega
          have hm_le : m ≤ 200950 := Nat.min_le_left _ _
          have hx_le_m : x ≤ (m : ℝ) := by
            simp only [m, Nat.cast_min, Nat.cast_ofNat]
            exact le_min hx200 hxe.le
          have hflb := flb_div_scale_le (m := m) (by omega) (by omega)
          have hokL_r : (m : ℝ) < (PSI_X0_LB + p0 : ℝ) / (SCALE : ℝ) +
              (((220646 * m * 100000) / logUbScaled (log2Nat m) m : ℕ) : ℝ) / (SCALE : ℝ) := by
            have hsc : (0 : ℝ) < (SCALE : ℝ) := by norm_num [SCALE]
            rw [← add_div, lt_div_iff₀ hsc]
            have hcast : ((m * SCALE : ℕ) : ℝ) <
                ((PSI_X0_LB + p0 + (220646 * m * 100000) / logUbScaled (log2Nat m) m : ℕ) : ℝ) :=
              by exact_mod_cast hokL'
            simp only [Nat.cast_mul, Nat.cast_add] at hcast
            linarith
          have hmono := mono_sub_c_x_div_log
            (by linarith : (10 : ℝ) ≤ x)
            (by exact_mod_cast (by omega : 10 ≤ m) : (10 : ℝ) ≤ (m : ℝ))
            hx_le_m
          have hpsi_ge : Chebyshev.psi (n0 : ℝ) ≤ Chebyshev.psi x := by
            rw [psi_eq_psi_floor x]
            exact psi_nat_mono (Nat.le_floor hx_ge)
          linarith
        · exact hrestL x (not_lt.mp hxe) hx_lt hx89 hx200
      · intro x hx_ge hx_lt hx161 hx195
        by_cases hxe : x < (e.val : ℝ)
        · have hprev_le_195 : n0 ≤ 195070 := by
            have : (n0 : ℝ) ≤ 195070 := le_trans hx_ge hx195
            exact_mod_cast this
          have h161_lt_cur : 161971 < e.val := by
            have : (161971 : ℝ) < (e.val : ℝ) := lt_of_le_of_lt hx161 hxe
            exact_mod_cast this
          have hokR' : PSI_X1_UB + p0 <
              sTotal + max 161971 n0 * SCALE +
                (220646 * max 161971 n0 * 100000) /
                  logUbScaled (log2Nat (max 161971 n0)) (max 161971 n0) := by
            simp only [hprev_le_195, h161_lt_cur, true_and, ↓reduceIte] at hokR
            exact hokR
          set m : ℕ := max 161971 n0
          have hm_ge : (161971 : ℕ) ≤ m := Nat.le_max_left _ _
          have hm_le : m ≤ 195070 := by omega
          have hm_le_x : (m : ℝ) ≤ x := by
            simp only [m, Nat.cast_max, Nat.cast_ofNat]
            exact max_le hx161 hx_ge
          have hflb := flb_div_scale_le (m := m) (by omega) (by omega)
          have hokR_r : (PSI_X1_UB + p0 : ℝ) / (SCALE : ℝ) - (sTotal : ℝ) / (SCALE : ℝ) <
              (m : ℝ) +
                (((220646 * m * 100000) / logUbScaled (log2Nat m) m : ℕ) : ℝ) / (SCALE : ℝ) := by
            have hsc : (0 : ℝ) < (SCALE : ℝ) := by norm_num [SCALE]
            have hcast : ((PSI_X1_UB + p0 : ℕ) : ℝ) <
                ((sTotal + m * SCALE + (220646 * m * 100000) / logUbScaled (log2Nat m) m : ℕ) : ℝ) :=
              by exact_mod_cast hokR'
            simp only [Nat.cast_add, Nat.cast_mul] at hcast
            have hdiv : ((PSI_X1_UB : ℝ) + (p0 : ℝ)) / (SCALE : ℝ) <
                ((sTotal : ℝ) + (m : ℝ) * (SCALE : ℝ) +
                  (((220646 * m * 100000) / logUbScaled (log2Nat m) m : ℕ) : ℝ)) / (SCALE : ℝ) :=
              div_lt_div_of_pos_right hcast hsc
            have hrhs : ((sTotal : ℝ) + (m : ℝ) * (SCALE : ℝ) +
                (((220646 * m * 100000) / logUbScaled (log2Nat m) m : ℕ) : ℝ)) / (SCALE : ℝ) =
                (sTotal : ℝ) / (SCALE : ℝ) + (m : ℝ) +
                  (((220646 * m * 100000) / logUbScaled (log2Nat m) m : ℕ) : ℝ) / (SCALE : ℝ) := by
              field_simp [hsc.ne']
            linarith
          have hmono := mono_add_c_x_div_log
            (by exact_mod_cast (by omega : 10 ≤ m) : (10 : ℝ) ≤ (m : ℝ))
            (by linarith : (10 : ℝ) ≤ x)
            hm_le_x
          have hfl_lt : ⌊x⌋₊ < e.val := (Nat.floor_lt (by linarith)).mpr hxe
          have hpsi_le : Chebyshev.psi x + ArithmeticFunction.vonMangoldt e.val ≤
              Chebyshev.psi (e.val : ℝ) := by
            rw [psi_eq_psi_floor x]
            exact psi_add_vonMangoldt_le hfl_lt
          have hpsi_ub : Chebyshev.psi x ≤
              (PSI_X1_UB + p0 : ℝ) / (SCALE : ℝ) - (sTotal : ℝ) / (SCALE : ℝ) := by
            have : (PSI_X1_UB + ((p0 + logLbScaled e.k e.base : ℕ) : ℝ)) / (SCALE : ℝ) =
                (PSI_X1_UB + p0 : ℝ) / (SCALE : ℝ) +
                  (logLbScaled e.k e.base : ℝ) / (SCALE : ℝ) := by push_cast; ring
            linarith
          linarith
        · exact hrestR x (not_lt.mp hxe) hx_lt hx161 hx195

end Schoenfeld1976PsiLog.LogBounds
