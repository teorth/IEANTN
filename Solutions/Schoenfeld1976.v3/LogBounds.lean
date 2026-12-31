/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard, Teddy Tennant
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Chebyshev

/-!
# Integer logarithm bounds

Adapted from Joshua Pinckard's `Solutions/Schoenfeld1976PsiLog.v1/LogBounds.lean`.
We keep the scaled logarithm bounds for the prime sum and the tangent point, and
specialize the monotonicity argument to the constant in (5.6*).
-/

namespace Schoenfeld1976.v3.LogBounds

open Real

/-- Fixed-point scale `10 ^ 6`. -/
def SCALE : ℕ := 1000000

/-- Lower bound `6931471803 / 10^10 ≤ Real.log 2`. -/
def LOG2_LB : ℕ := 6931471803

/-- Upper bound `Real.log 2 ≤ 6931471808 / 10^10`. -/
def LOG2_UB : ℕ := 6931471808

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

/-! ### Monotonicity of `x ↦ x - 0.0239922 * x / log x` on `[10, ∞)` -/

theorem mono_sub_c_x_div_log :
    MonotoneOn (fun x : ℝ ↦ x - 0.0239922 * x / Real.log x) (Set.Ici 10) := by
  have hderiv : ∀ x ∈ Set.Ici (10 : ℝ),
      HasDerivAt (fun y : ℝ ↦ y - 0.0239922 * y / Real.log y)
        (1 - 0.0239922 * (Real.log x - 1) / (Real.log x) ^ 2) x := by
    intro x hx
    have hxpos : (0 : ℝ) < x := by linarith [Set.mem_Ici.mp hx]
    have hlog1 : (1 : ℝ) < Real.log x := by
      have he : Real.exp 1 < x := by linarith [Real.exp_one_lt_d9, Set.mem_Ici.mp hx]
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) he
    have hlog0 : Real.log x ≠ 0 := by linarith
    have h1 := hasDerivAt_id x
    have hnum : HasDerivAt (fun y : ℝ ↦ 0.0239922 * y) (0.0239922 * 1) x :=
      h1.const_mul 0.0239922
    have hq := hnum.div (Real.hasDerivAt_log hxpos.ne') hlog0
    have hsub := h1.sub hq
    have hval : 1 - (0.0239922 * 1 * Real.log x - 0.0239922 * x * x⁻¹) / (Real.log x) ^ 2 =
        1 - 0.0239922 * (Real.log x - 1) / (Real.log x) ^ 2 := by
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
    have hnum_le : 0.0239922 * (Real.log x - 1) ≤ (Real.log x) ^ 2 := by nlinarith
    have hdiv_le : 0.0239922 * (Real.log x - 1) / (Real.log x) ^ 2 ≤ 1 :=
      (div_le_one hsq).mpr hnum_le
    linarith

end Schoenfeld1976.v3.LogBounds
