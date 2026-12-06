/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenzhuo Zhao
-/
import Hiary.Basic
import Hiary.EulerMaclaurin6
import Hiary.GammaIntegral
import Hiary.OscillatoryIBP

/-!
# Helpers for the Approximate Functional Equation (`Hiary/ApproxFuncEq.lean`)

Provides:
1. Polynomial integral bounds for `1 - smoothStep` and `smoothStep` on `[c, N + 1]` and `[N, c]`.
2. Stationary-phase convergence bridge `norm_oscMode_sub_universal_le` connecting `oscMode`
   (`1 ≤ k ≤ N`) to `universalOscConst t`.
3. Infinite-series tail bounds (`tsum_add_rpow_le` and explicit `ζ(2)`/`ζ(3)`/shifted sums),
   the combined EM6 + mode-0 + right-tail bound, and the `2nd`-IBP tail bounds for Cases A & B.
-/

namespace Hiary

open Complex Real MeasureTheory intervalIntegral Filter
open scoped BigOperators Topology

/-! ### Shared continuity and norm helpers for oscillatory integrands -/

private lemma hasDerivAt_one_sub_smoothStep_antideriv (u : ℝ) :
    HasDerivAt (fun x : ℝ => x - (5 / 2 : ℝ) * x ^ 4 + 3 * x ^ 5 - x ^ 6)
      (1 - (10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5)) u := by
  have hx := hasDerivAt_id' u
  have hx4 := hasDerivAt_pow 4 u
  have hx5 := hasDerivAt_pow 5 u
  have hx6 := hasDerivAt_pow 6 u
  refine (((hx.sub (hx4.const_mul (5 / 2 : ℝ))).add (hx5.const_mul 3)).sub hx6).congr_deriv ?_
  norm_num; ring

private lemma hasDerivAt_smoothStep_antideriv (u : ℝ) :
    HasDerivAt (fun x : ℝ => (5 / 2 : ℝ) * x ^ 4 - 3 * x ^ 5 + x ^ 6)
      (10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5) u := by
  have hx4 := hasDerivAt_pow 4 u
  have hx5 := hasDerivAt_pow 5 u
  have hx6 := hasDerivAt_pow 6 u
  refine (((hx4.const_mul (5 / 2 : ℝ)).sub (hx5.const_mul 3)).add hx6).congr_deriv ?_
  norm_num; ring

private lemma norm_cpow_half_mul_cexp_I {x θ : ℝ} (hx : 0 < x) :
    ‖((x : ℂ) ^ (-(1 / 2 : ℂ))) * Complex.exp (Complex.I * (θ : ℂ))‖ =
      x ^ (-(1 / 2 : ℝ)) := by
  have hexp : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
    rw [Complex.norm_exp, show (Complex.I * (θ : ℂ)).re = 0 by simp [Complex.mul_re],
      Real.exp_zero]
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, hexp, mul_one]
  norm_num

private lemma continuousOn_oscBase (t : ℝ) (k : ℤ) {a : ℝ} (b : ℝ) (ha : 0 < a) :
    ContinuousOn
      (fun x : ℝ => ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
        Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * x - t * Real.log x)))
      (Set.Icc a b) := fun x hx => by
  have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
  have h1 : ContinuousWithinAt (fun y : ℝ => (y : ℂ) ^ (-(1 / 2 : ℂ))) (Set.Icc a b) x :=
    (hasDerivAt_ofReal_cpow_const hx0.ne' (by norm_num : -(1 / 2 : ℂ) ≠ 0)).continuousAt
      |>.continuousWithinAt
  have h2 : ContinuousWithinAt
      (fun y : ℝ => Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * y - t * Real.log y)))
      (Set.Icc a b) x := by
    have hd : HasDerivAt (fun y : ℝ => 2 * Real.pi * (k : ℝ) * y - t * Real.log y)
        (2 * Real.pi * (k : ℝ) - t / x) x := by
      have h := ((hasDerivAt_id' x).const_mul (2 * Real.pi * (k : ℝ))).sub
        ((Real.hasDerivAt_log hx0.ne').const_mul t)
      exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv
        (by simp [div_eq_mul_inv])
    have hcexp : ContinuousWithinAt _ (Set.Icc a b) x :=
      (hd.ofReal_comp.const_mul Complex.I).cexp.continuousAt.continuousWithinAt
    refine hcexp.congr (fun y _ => ?_) ?_
    · push_cast; rfl
    · push_cast; rfl
  exact h1.mul h2

private lemma continuousOn_cutoff_mul_oscBase (t : ℝ) (k : ℤ) {a : ℝ} (b : ℝ)
    (ha : 0 < a) (g : ℝ → ℝ) (hg : Continuous g) :
    ContinuousOn
      (fun x : ℝ => ((g x : ℝ) : ℂ) * ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
        Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * x - t * Real.log x)))
      (Set.Icc a b) := by
  have h := (Complex.continuous_ofReal.comp hg).continuousOn.mul (continuousOn_oscBase t k b ha)
  exact h.congr fun x _ => by simp only [Pi.mul_apply, Function.comp_apply]; ring

/-! ### Smoothstep and cutoff-window integral bounds -/

/-- Exact tail integral `∫ u in a..1, (1 - smoothStep u)` for `0 ≤ a ≤ 1`. -/
lemma integral_one_sub_smoothStep_tail {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∫ u in a..1, (1 - smoothStep u) =
      1 / 2 - (a - (5 / 2 : ℝ) * a ^ 4 + 3 * a ^ 5 - a ^ 6) := by
  let F : ℝ → ℝ := fun x => x - (5 / 2 : ℝ) * x ^ 4 + 3 * x ^ 5 - x ^ 6
  have hcongr :
      ∫ u in a..1, (1 - smoothStep u) =
        ∫ u in a..1, (1 - (10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5)) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le ha1] at hu
    rw [smoothStep_eq_poly (ha0.trans hu.1) hu.2]
  have hint :
      ∫ u in a..1, (1 - (10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5)) = F 1 - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hasDerivAt_one_sub_smoothStep_antideriv u)
      (Continuous.intervalIntegrable (by fun_prop) a 1)
  rw [hcongr, hint]
  dsimp [F]; norm_num

/-- Exact prefix integral `∫ u in 0..a, smoothStep u` for `0 ≤ a ≤ 1`. -/
lemma integral_smoothStep_prefix {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∫ u in (0 : ℝ)..a, smoothStep u = (5 / 2 : ℝ) * a ^ 4 - 3 * a ^ 5 + a ^ 6 := by
  let F : ℝ → ℝ := fun x => (5 / 2 : ℝ) * x ^ 4 - 3 * x ^ 5 + x ^ 6
  have hcongr :
      ∫ u in (0 : ℝ)..a, smoothStep u =
        ∫ u in (0 : ℝ)..a, (10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le ha0] at hu
    rw [smoothStep_eq_poly hu.1 (hu.2.trans ha1)]
  have hint :
      ∫ u in (0 : ℝ)..a, (10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5) = F a - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hasDerivAt_smoothStep_antideriv u)
      (Continuous.intervalIntegrable (by fun_prop) 0 a)
  rw [hcongr, hint]
  dsimp [F]; norm_num

/-- Norm bound on `∫ x in c..(N+1), (1 - cutoffWindow N M x) * x^(-1/2) * exp(...)` for
`N ≤ c ≤ N + 1`. -/
lemma norm_integral_one_sub_cutoff_ge {t : ℝ} {N M : ℕ} (hN : 1 ≤ N) (hNM : N + 2 ≤ M)
    (k : ℤ) {c : ℝ} (hcN : (N : ℝ) ≤ c) (hcN1 : c ≤ (N : ℝ) + 1) :
    ‖∫ x in c..((N : ℝ) + 1), ((1 - cutoffWindow N M x : ℝ) : ℂ) *
        ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
        Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * x - t * Real.log x))‖ ≤
      (1 / 2 - ((c - N) - (5 / 2 : ℝ) * (c - N) ^ 4 + 3 * (c - N) ^ 5 - (c - N) ^ 6)) /
        Real.sqrt c := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hc_pos : 0 < c := lt_of_lt_of_le hN_pos hcN
  let f : ℝ → ℂ := fun x =>
    ((1 - cutoffWindow N M x : ℝ) : ℂ) * ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
      Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * x - t * Real.log x))
  have hf_int : IntervalIntegrable f volume c ((N : ℝ) + 1) :=
    (continuousOn_cutoff_mul_oscBase t k ((N : ℝ) + 1) hc_pos _
      (continuous_const.sub (continuous_cutoffWindow N M))).intervalIntegrable_of_Icc hcN1
  have hg_int : IntervalIntegrable (fun x => (Real.sqrt c)⁻¹ * (1 - cutoffWindow N M x))
      volume c ((N : ℝ) + 1) :=
    Continuous.intervalIntegrable
      (continuous_const.mul (continuous_const.sub (continuous_cutoffWindow N M))) c _
  have hmono :
      ∫ x in c..((N : ℝ) + 1), ‖f x‖ ≤
        ∫ x in c..((N : ℝ) + 1), (Real.sqrt c)⁻¹ * (1 - cutoffWindow N M x) := by
    refine intervalIntegral.integral_mono_on hcN1 hf_int.norm hg_int fun x hx => ?_
    have hx_pos : 0 < x := lt_of_lt_of_le hc_pos hx.1
    have hw_nn : 0 ≤ 1 - cutoffWindow N M x := sub_nonneg.2 (cutoffWindow_le_one N M x)
    have hpow_le : x ^ (-(1 / 2 : ℝ)) ≤ (Real.sqrt c)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hc_pos.le]
      exact Real.rpow_le_rpow_of_nonpos hc_pos hx.1 (by norm_num)
    have hbase : ‖((x : ℂ) ^ (-(1 / 2 : ℂ))) *
        Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * x - t * Real.log x))‖ =
        x ^ (-(1 / 2 : ℝ)) := by
      simpa using norm_cpow_half_mul_cexp_I (θ := 2 * Real.pi * (k : ℝ) * x - t * Real.log x)
        hx_pos
    dsimp [f]
    rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_nn, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbase.le.trans hpow_le) hw_nn
  have hcut :
      ∫ x in c..((N : ℝ) + 1), (1 - cutoffWindow N M x) =
        1 / 2 - ((c - N) - (5 / 2 : ℝ) * (c - N) ^ 4 + 3 * (c - N) ^ 5 - (c - N) ^ 6) := by
    have hcongr :
        ∫ x in c..((N : ℝ) + 1), (1 - cutoffWindow N M x) =
          ∫ x in c..((N : ℝ) + 1), (1 - smoothStep (x - N)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hcN1] at hx
      rw [cutoffWindow_eq_left hNM hx.2]
    rw [hcongr, intervalIntegral.integral_comp_sub_right (fun u => 1 - smoothStep u) (N : ℝ),
      add_sub_cancel_left]
    exact integral_one_sub_smoothStep_tail (sub_nonneg.2 hcN) (by linarith)
  calc ‖∫ x in c..((N : ℝ) + 1), f x‖
      ≤ ∫ x in c..((N : ℝ) + 1), ‖f x‖ := intervalIntegral.norm_integral_le_integral_norm hcN1
    _ ≤ ∫ x in c..((N : ℝ) + 1), (Real.sqrt c)⁻¹ * (1 - cutoffWindow N M x) := hmono
    _ = (Real.sqrt c)⁻¹ * ∫ x in c..((N : ℝ) + 1), (1 - cutoffWindow N M x) :=
        intervalIntegral.integral_const_mul _ _
    _ = (1 / 2 - ((c - N) - (5 / 2 : ℝ) * (c - N) ^ 4 + 3 * (c - N) ^ 5 - (c - N) ^ 6)) /
          Real.sqrt c := by rw [hcut, inv_mul_eq_div]

/-- Norm bound on `∫ x in c..(N+1), (1 - cutoffWindow N M x) * x^(-1/2) * exp(...)` for
`1 ≤ c ≤ N`. -/
lemma norm_integral_one_sub_cutoff_le {t : ℝ} {N M : ℕ} (hN : 1 ≤ N) (hNM : N + 2 ≤ M)
    (k : ℤ) {c : ℝ} (hc1 : 1 ≤ c) (hcN : c ≤ (N : ℝ)) :
    ‖∫ x in c..((N : ℝ) + 1), ((1 - cutoffWindow N M x : ℝ) : ℂ) *
        ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
        Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * x - t * Real.log x))‖ ≤
      2 * (Real.sqrt N - Real.sqrt c) + 1 / (2 * Real.sqrt N) := by
  have hc_pos : 0 < c := by linarith
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le hc_pos hcN
  let f : ℝ → ℂ := fun x =>
    ((1 - cutoffWindow N M x : ℝ) : ℂ) * ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
      Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * x - t * Real.log x))
  have hf_int1 : IntervalIntegrable f volume c (N : ℝ) :=
    (continuousOn_cutoff_mul_oscBase t k (N : ℝ) hc_pos _
      (continuous_const.sub (continuous_cutoffWindow N M))).intervalIntegrable_of_Icc hcN
  have hf_int2 : IntervalIntegrable f volume (N : ℝ) ((N : ℝ) + 1) :=
    (continuousOn_cutoff_mul_oscBase t k ((N : ℝ) + 1) hN_pos _
      (continuous_const.sub (continuous_cutoffWindow N M))).intervalIntegrable_of_Icc
      (by linarith)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hf_int1 hf_int2
  have hleft : ‖∫ x in c..(N : ℝ), f x‖ ≤ 2 * (Real.sqrt N - Real.sqrt c) := by
    have hrpow_int : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume c (N : ℝ) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
    have hmono : ∫ x in c..(N : ℝ), ‖f x‖ ≤ ∫ x in c..(N : ℝ), x ^ (-(1 / 2 : ℝ)) := by
      refine intervalIntegral.integral_mono_on hcN hf_int1.norm hrpow_int fun x hx => ?_
      have hx_pos : 0 < x := lt_of_lt_of_le hc_pos hx.1
      have hbase : ‖((x : ℂ) ^ (-(1 / 2 : ℂ))) *
          Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * x - t * Real.log x))‖ =
          x ^ (-(1 / 2 : ℝ)) := by
        simpa using norm_cpow_half_mul_cexp_I (θ := 2 * Real.pi * (k : ℝ) * x - t * Real.log x)
          hx_pos
      dsimp [f]
      rw [mul_assoc, norm_mul, cutoffWindow_eq_zero_of_le hx.2, sub_zero, Complex.ofReal_one,
        norm_one, one_mul]
      exact hbase.le
    have hrpow_val : ∫ x in c..(N : ℝ), x ^ (-(1 / 2 : ℝ)) =
        2 * (Real.sqrt N - Real.sqrt c) := by
      rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))),
        show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      ring
    exact (intervalIntegral.norm_integral_le_integral_norm hcN).trans (hmono.trans_eq hrpow_val)
  have hright := norm_integral_one_sub_cutoff_ge (t := t) hN hNM k (c := N) le_rfl (by linarith)
  have hright' : ‖∫ x in (N : ℝ)..((N : ℝ) + 1), f x‖ ≤ 1 / (2 * Real.sqrt N) := by
    refine hright.trans_eq ?_
    simp only [sub_self]
    ring
  rw [← hsplit]
  exact (norm_add_le _ _).trans (add_le_add hleft hright')

/-- Norm bound on `∫ x in N..c, cutoffWindow N M x * x^(-1/2) * exp(...)` for
`N ≤ c ≤ N + 1`. -/
lemma norm_integral_cutoff_prefix_le {t : ℝ} {N M : ℕ} (hN : 1 ≤ N) (hNM : N + 2 ≤ M)
    (k : ℤ) {c : ℝ} (hcN : (N : ℝ) ≤ c) (hcN1 : c ≤ (N : ℝ) + 1) :
    ‖∫ x in (N : ℝ)..c, ((cutoffWindow N M x : ℝ) : ℂ) *
        ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
        Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * x - t * Real.log x))‖ ≤
      ((5 / 2 : ℝ) * (c - N) ^ 4 - 3 * (c - N) ^ 5 + (c - N) ^ 6) / Real.sqrt N := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let f : ℝ → ℂ := fun x =>
    ((cutoffWindow N M x : ℝ) : ℂ) * ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
      Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * x - t * Real.log x))
  have hf_int : IntervalIntegrable f volume (N : ℝ) c :=
    (continuousOn_cutoff_mul_oscBase t k c hN_pos _ (continuous_cutoffWindow N M))
      |>.intervalIntegrable_of_Icc hcN
  have hg_int : IntervalIntegrable (fun x => (Real.sqrt N)⁻¹ * cutoffWindow N M x)
      volume (N : ℝ) c :=
    Continuous.intervalIntegrable (continuous_const.mul (continuous_cutoffWindow N M)) _ c
  have hmono :
      ∫ x in (N : ℝ)..c, ‖f x‖ ≤
        ∫ x in (N : ℝ)..c, (Real.sqrt N)⁻¹ * cutoffWindow N M x := by
    refine intervalIntegral.integral_mono_on hcN hf_int.norm hg_int fun x hx => ?_
    have hx_pos : 0 < x := lt_of_lt_of_le hN_pos hx.1
    have hw_nn : 0 ≤ cutoffWindow N M x := cutoffWindow_nonneg N M x
    have hpow_le : x ^ (-(1 / 2 : ℝ)) ≤ (Real.sqrt N)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hN_pos.le]
      exact Real.rpow_le_rpow_of_nonpos hN_pos hx.1 (by norm_num)
    have hbase : ‖((x : ℂ) ^ (-(1 / 2 : ℂ))) *
        Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * x - t * Real.log x))‖ =
        x ^ (-(1 / 2 : ℝ)) := by
      simpa using norm_cpow_half_mul_cexp_I (θ := 2 * Real.pi * (k : ℝ) * x - t * Real.log x)
        hx_pos
    dsimp [f]
    rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_nn, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbase.le.trans hpow_le) hw_nn
  have hcut :
      ∫ x in (N : ℝ)..c, cutoffWindow N M x =
        (5 / 2 : ℝ) * (c - N) ^ 4 - 3 * (c - N) ^ 5 + (c - N) ^ 6 := by
    have hcongr : ∫ x in (N : ℝ)..c, cutoffWindow N M x =
        ∫ x in (N : ℝ)..c, smoothStep (x - N) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hcN] at hx
      exact cutoffWindow_eq_left hNM (hx.2.trans hcN1)
    rw [hcongr, intervalIntegral.integral_comp_sub_right (fun u => smoothStep u) (N : ℝ),
      sub_self]
    exact integral_smoothStep_prefix (sub_nonneg.2 hcN) (by linarith)
  calc ‖∫ x in (N : ℝ)..c, f x‖
      ≤ ∫ x in (N : ℝ)..c, ‖f x‖ := intervalIntegral.norm_integral_le_integral_norm hcN
    _ ≤ ∫ x in (N : ℝ)..c, (Real.sqrt N)⁻¹ * cutoffWindow N M x := hmono
    _ = (Real.sqrt N)⁻¹ * ∫ x in (N : ℝ)..c, cutoffWindow N M x :=
        intervalIntegral.integral_const_mul _ _
    _ = ((5 / 2 : ℝ) * (c - N) ^ 4 - 3 * (c - N) ^ 5 + (c - N) ^ 6) / Real.sqrt N := by
        rw [hcut, inv_mul_eq_div]

/-- Norm bound on `∫ x in N..c, cutoffWindow N M x * x^(-1/2) * exp(...)` for
`N + 1 ≤ c ≤ M - 1`. -/
lemma norm_integral_cutoff_mid_le {t : ℝ} {N M : ℕ} (hN : 1 ≤ N) (hNM : N + 2 ≤ M)
    (k : ℤ) {c : ℝ} (hc1 : (N : ℝ) + 1 ≤ c) (hcM : c ≤ (M : ℝ) - 1) :
    ‖∫ x in (N : ℝ)..c, ((cutoffWindow N M x : ℝ) : ℂ) *
        ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
        Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * x - t * Real.log x))‖ ≤
      (1 / 2 + (c - ((N : ℝ) + 1))) / Real.sqrt N := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let f : ℝ → ℂ := fun x =>
    ((cutoffWindow N M x : ℝ) : ℂ) * ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
      Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * x - t * Real.log x))
  have hf_int1 : IntervalIntegrable f volume (N : ℝ) ((N : ℝ) + 1) :=
    (continuousOn_cutoff_mul_oscBase t k ((N : ℝ) + 1) hN_pos (cutoffWindow N M)
      (continuous_cutoffWindow N M)).intervalIntegrable_of_Icc (by linarith : (N : ℝ) ≤ N + 1)
  have hf_int2 : IntervalIntegrable f volume ((N : ℝ) + 1) c :=
    (continuousOn_cutoff_mul_oscBase t k c (by linarith : (0 : ℝ) < (N : ℝ) + 1)
      (cutoffWindow N M) (continuous_cutoffWindow N M)).intervalIntegrable_of_Icc hc1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hf_int1 hf_int2
  have hleft := norm_integral_cutoff_prefix_le (t := t) hN hNM k (c := (N : ℝ) + 1)
    (by linarith) le_rfl
  have hleft' : ‖∫ x in (N : ℝ)..((N : ℝ) + 1), f x‖ ≤ (1 / 2 : ℝ) / Real.sqrt N := by
    refine hleft.trans_eq ?_
    simp only [add_sub_cancel_left]; norm_num
  have hright : ‖∫ x in ((N : ℝ) + 1)..c, f x‖ ≤ (c - ((N : ℝ) + 1)) / Real.sqrt N := by
    have hr_int : IntervalIntegrable f volume ((N : ℝ) + 1) c := hf_int2
    have hc_int : IntervalIntegrable (fun _ : ℝ => (Real.sqrt N)⁻¹) volume ((N : ℝ) + 1) c :=
      continuous_const.intervalIntegrable _ _
    have hmono :
        ∫ x in ((N : ℝ) + 1)..c, ‖f x‖ ≤ ∫ _ in ((N : ℝ) + 1)..c, (Real.sqrt N)⁻¹ := by
      refine intervalIntegral.integral_mono_on hc1 hr_int.norm hc_int fun x hx => ?_
      have hx_pos : 0 < x := lt_of_lt_of_le (by linarith) hx.1
      have hw1 : cutoffWindow N M x = 1 := cutoffWindow_eq_one hNM hx.1 (hx.2.trans hcM)
      have hbase : ‖((x : ℂ) ^ (-(1 / 2 : ℂ))) *
          Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * x - t * Real.log x))‖ =
          x ^ (-(1 / 2 : ℝ)) := by
        simpa using norm_cpow_half_mul_cexp_I (θ := 2 * Real.pi * (k : ℝ) * x - t * Real.log x)
          hx_pos
      dsimp [f]
      rw [mul_assoc, norm_mul, hw1, Complex.ofReal_one, norm_one, one_mul]
      refine hbase.le.trans ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hN_pos.le]
      exact Real.rpow_le_rpow_of_nonpos hN_pos (by linarith [hx.1]) (by norm_num)
    have hconst : ∫ _ in ((N : ℝ) + 1)..c, (Real.sqrt N)⁻¹ =
        (c - ((N : ℝ) + 1)) / Real.sqrt N := by
      rw [intervalIntegral.integral_const, smul_eq_mul, inv_eq_one_div, mul_one_div]
    exact (intervalIntegral.norm_integral_le_integral_norm hc1).trans (hmono.trans_eq hconst)
  rw [← hsplit]
  refine (norm_add_le _ _).trans ?_
  calc ‖∫ x in (N : ℝ)..((N : ℝ) + 1), f x‖ + ‖∫ x in ((N : ℝ) + 1)..c, f x‖
      ≤ (1 / 2 : ℝ) / Real.sqrt N + (c - ((N : ℝ) + 1)) / Real.sqrt N :=
        add_le_add hleft' hright
    _ = (1 / 2 + (c - ((N : ℝ) + 1))) / Real.sqrt N := by ring

/-! ### Stationary-phase bridge (`oscMode` to `universalOscConst`) -/

/-- Bridges `oscMode t N M k` (`1 ≤ k ≤ N`) to `universalOscConst t` with tail bounds. -/
theorem norm_oscMode_sub_universal_le {t : ℝ} (ht : 0 < t) {N M k : ℕ}
    (hN : 1 ≤ N) (hNM : N + 2 ≤ M) (hk : 1 ≤ k) {c : ℝ}
    (hc0 : 0 < c) (hcN : c ≤ (N : ℝ) + 1) (hφ_lo : 2 * Real.pi * k * c < t)
    (hφ_hi : t < 2 * Real.pi * k * ((M : ℝ) - 1))
    {B_mid : ℝ}
    (h_mid : ‖∫ x in c..((N : ℝ) + 1), ((1 - cutoffWindow N M x : ℝ) : ℂ) *
        ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
        Complex.exp (Complex.I * (2 * Real.pi * k * x - t * Real.log x))‖ ≤ B_mid) :
    ‖oscMode t N M (k : ℤ) -
        universalOscConst t *
          Complex.exp (-(t : ℂ) * Complex.I * ((Real.log (t / (2 * Real.pi)) - 1 : ℝ) : ℂ)) *
          ((k : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      2 * Real.sqrt c / (t - 2 * Real.pi * k * c) + B_mid +
        2 * Real.sqrt ((M : ℝ) - 1) / (2 * Real.pi * k * ((M : ℝ) - 1) - t) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  let α : ℝ := t / (2 * Real.pi * k)
  have hα : 0 < α := by positivity
  let f : ℝ → ℂ := fun x =>
    ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
      Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * x - t * Real.log x))
  let phase : ℂ :=
    Complex.exp (-(t : ℂ) * Complex.I * ((Real.log (t / (2 * Real.pi)) - 1 : ℝ) : ℂ)) *
      ((k : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I))
  let I_univ : ℝ → ℂ := fun L =>
    ((Real.sqrt (t / (2 * Real.pi)) : ℝ) : ℂ) * Complex.exp (-(t : ℂ) * Complex.I) *
      ∫ u in Real.exp (-L)..Real.exp L,
        ((u : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)) *
          Complex.exp ((t : ℂ) * Complex.I * u)
  have h_cov : ∀ L : ℝ, ∫ x in (α * Real.exp (-L))..(α * Real.exp L), f x =
      phase * I_univ L := fun L => by
    have hmul := intervalIntegral.integral_comp_mul_left f hα.ne'
      (a := Real.exp (-L)) (b := Real.exp L)
    have hsmul : ∫ x in (α * Real.exp (-L))..(α * Real.exp L), f x =
        (α : ℂ) * ∫ u in Real.exp (-L)..Real.exp L, f (α * u) := by
      have h1 := congrArg (fun z : ℂ => (α : ℂ) * z) hmul
      dsimp at h1
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hα.ne', Complex.ofReal_one,
        one_mul] at h1
      exact h1.symm
    have hcongr : ∫ u in Real.exp (-L)..Real.exp L, f (α * u) =
        ((α : ℂ) ^ (-(1 / 2 : ℂ)) * Complex.exp (-(t : ℂ) * Complex.I * Real.log α)) *
          ∫ u in Real.exp (-L)..Real.exp L,
            ((u : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)) *
              Complex.exp ((t : ℂ) * Complex.I * u) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu => ?_
      have hu_pos : 0 < u := by
        rcases le_or_gt (Real.exp (-L)) (Real.exp L) with hle | hlt
        · rw [Set.uIcc_of_le hle] at hu; exact lt_of_lt_of_le (Real.exp_pos _) hu.1
        · rw [Set.uIcc_of_ge hlt.le] at hu; exact lt_of_lt_of_le (Real.exp_pos _) hu.1
      have hcpow1 : ((α * u : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) =
          (α : ℂ) ^ (-(1 / 2 : ℂ)) * (u : ℂ) ^ (-(1 / 2 : ℂ)) := by
        rw [Complex.ofReal_mul]
        exact Complex.mul_cpow_ofReal_nonneg hα.le hu_pos.le _
      have hcpow2 : (u : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) =
          (u : ℂ) ^ (-(1 / 2 : ℂ)) * Complex.exp (-(t : ℂ) * Complex.I * Real.log u) := by
        have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu_pos.ne'
        rw [Complex.cpow_def_of_ne_zero hu0, Complex.cpow_def_of_ne_zero hu0,
          ← Complex.ofReal_log hu_pos.le, ← Complex.exp_add]
        congr 1; ring
      have harg : 2 * Real.pi * (k : ℝ) * (α * u) - t * Real.log (α * u) =
          t * u - t * Real.log α - t * Real.log u := by
        have h2pk : 2 * Real.pi * (k : ℝ) * α = t := by dsimp [α]; field_simp
        rw [← mul_assoc, h2pk, Real.log_mul hα.ne' hu_pos.ne']; ring
      dsimp [f]
      rw [hcpow1, hcpow2,
        show (2 * (Real.pi : ℂ) * (k : ℂ) * ((α * u : ℝ) : ℂ) -
            (t : ℂ) * ((Real.log (α * u) : ℝ) : ℂ)) =
          ((2 * Real.pi * (k : ℝ) * (α * u) - t * Real.log (α * u) : ℝ) : ℂ) by
            push_cast; ring, harg]
      have hexp :
          Complex.exp (Complex.I * ((t * u - t * Real.log α - t * Real.log u : ℝ) : ℂ)) =
            Complex.exp (-(t : ℂ) * Complex.I * Real.log α) *
              Complex.exp (-(t : ℂ) * Complex.I * Real.log u) *
              Complex.exp ((t : ℂ) * Complex.I * u) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hexp]; ring
    have hpref :
        (α : ℂ) * ((α : ℂ) ^ (-(1 / 2 : ℂ)) * Complex.exp (-(t : ℂ) * Complex.I * Real.log α)) =
          phase * (((Real.sqrt (t / (2 * Real.pi)) : ℝ) : ℂ) *
            Complex.exp (-(t : ℂ) * Complex.I)) := by
      have hα_sqrt : (α : ℂ) * (α : ℂ) ^ (-(1 / 2 : ℂ)) = ((Real.sqrt α : ℝ) : ℂ) := by
        rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cpow hα.le, ← Complex.ofReal_mul]
        congr 1
        calc α * α ^ (-(1 / 2 : ℝ))
            = α ^ (1 : ℝ) * α ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
          _ = α ^ (1 + -(1 / 2 : ℝ)) := (Real.rpow_add hα 1 (-(1 / 2 : ℝ))).symm
          _ = Real.sqrt α := by rw [Real.sqrt_eq_rpow]; norm_num
      have hsqrt_split : Real.sqrt α = Real.sqrt (t / (2 * Real.pi)) * (Real.sqrt k)⁻¹ := by
        dsimp [α]
        rw [show t / (2 * Real.pi * k) = (t / (2 * Real.pi)) / k by ring,
          Real.sqrt_div (by positivity), div_eq_mul_inv]
      have hlog_split : Real.log α = Real.log (t / (2 * Real.pi)) - Real.log k := by
        dsimp [α]
        rw [show t / (2 * Real.pi * k) = (t / (2 * Real.pi)) / k by ring,
          Real.log_div (by positivity) hk_pos.ne']
      have hk_pow := cexp_pos_mul_log_half_eq_cpow hk t
      have hk_exp :
          Complex.exp (2 * Real.pi * Complex.I * ((t / (2 * Real.pi)) * Real.log k)) =
            Complex.exp ((t : ℂ) * Complex.I * Real.log k) := by
        congr 1
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
        field_simp
      rw [hk_exp, div_eq_mul_inv, ← Complex.ofReal_inv] at hk_pow
      rw [← mul_assoc, hα_sqrt, hsqrt_split, hlog_split]
      have hexp2 :
          Complex.exp (-(t : ℂ) * Complex.I *
              ((Real.log (t / (2 * Real.pi)) - Real.log k : ℝ) : ℂ)) =
            Complex.exp (-(t : ℂ) * Complex.I * ((Real.log (t / (2 * Real.pi)) - 1 : ℝ) : ℂ)) *
              Complex.exp (-(t : ℂ) * Complex.I) *
              Complex.exp ((t : ℂ) * Complex.I * Real.log k) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [Complex.ofReal_mul, hexp2]
      dsimp [phase]
      rw [← hk_pow]
      ring
    rw [hsmul, hcongr, ← mul_assoc, hpref, mul_assoc]
  have h_tendsto : Tendsto (fun L : ℝ =>
      ‖oscMode t N M (k : ℤ) - ∫ x in (α * Real.exp (-L))..(α * Real.exp L), f x‖)
      atTop (nhds ‖oscMode t N M (k : ℤ) -
        universalOscConst t *
          Complex.exp (-(t : ℂ) * Complex.I * ((Real.log (t / (2 * Real.pi)) - 1 : ℝ) : ℂ)) *
          ((k : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖) := by
    have hL : Tendsto (fun L : ℝ => phase * I_univ L) atTop (nhds (phase * universalOscConst t)) :=
      (tendsto_universalOscIntegral ht).const_mul phase
    have hL' : Tendsto (fun L : ℝ =>
        oscMode t N M (k : ℤ) - ∫ x in (α * Real.exp (-L))..(α * Real.exp L), f x)
        atTop (nhds (oscMode t N M (k : ℤ) -
          universalOscConst t *
            Complex.exp (-(t : ℂ) * Complex.I * ((Real.log (t / (2 * Real.pi)) - 1 : ℝ) : ℂ)) *
            ((k : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)))) := by
      simp_rw [h_cov]
      rw [mul_assoc (universalOscConst t), mul_comm (universalOscConst t) phase]
      exact tendsto_const_nhds.sub hL
    exact hL'.norm
  have h_ev : ∀ᶠ L in atTop,
      ‖oscMode t N M (k : ℤ) - ∫ x in (α * Real.exp (-L))..(α * Real.exp L), f x‖ ≤
        2 * Real.sqrt c / (t - 2 * Real.pi * k * c) + B_mid +
          2 * Real.sqrt ((M : ℝ) - 1) / (2 * Real.pi * k * ((M : ℝ) - 1) - t) := by
    have hL1 : ∀ᶠ L in atTop, α * Real.exp (-L) ≤ min c N := by
      have h0 : Tendsto (fun L : ℝ => α * Real.exp (-L)) atTop (nhds 0) := by
        simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul α
      exact h0.eventually (Iic_mem_nhds (lt_min hc0 (by exact_mod_cast (by omega : 0 < N))))
    have hL2 : ∀ᶠ L in atTop, (M : ℝ) ≤ α * Real.exp L :=
      (Tendsto.const_mul_atTop hα Real.tendsto_exp_atTop).eventually_ge_atTop (M : ℝ)
    filter_upwards [hL1, hL2] with L hε_le hR_ge
    let ε := α * Real.exp (-L)
    let R := α * Real.exp L
    have hε0 : 0 < ε := mul_pos hα (Real.exp_pos _)
    have hεc : ε ≤ c := hε_le.trans (min_le_left _ _)
    have hεN : ε ≤ N := hε_le.trans (min_le_right _ _)
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hNM_le : (N : ℝ) ≤ M := by exact_mod_cast (by omega : N ≤ M)
    have hN1M1 : (N : ℝ) + 1 ≤ (M : ℝ) - 1 := by
      have : (N : ℝ) + 2 ≤ M := by exact_mod_cast hNM
      linarith
    have hM1R : (M : ℝ) - 1 ≤ R := by linarith
    have hw_cont : ∀ a b : ℝ, 0 < a →
        ContinuousOn (fun x => ((cutoffWindow N M x : ℝ) : ℂ) * f x) (Set.Icc a b) :=
      fun a b ha => (continuousOn_cutoff_mul_oscBase t (k : ℤ) b ha (cutoffWindow N M)
        (continuous_cutoffWindow N M)).congr fun x _ => by dsimp [f]; push_cast; ring
    have h1w_cont : ∀ a b : ℝ, 0 < a →
        ContinuousOn (fun x => ((1 - cutoffWindow N M x : ℝ) : ℂ) * f x) (Set.Icc a b) :=
      fun a b ha => (continuousOn_cutoff_mul_oscBase t (k : ℤ) b ha
        (fun x => 1 - cutoffWindow N M x)
        (continuous_const.sub (continuous_cutoffWindow N M))).congr fun x _ => by
          dsimp [f]; push_cast; ring
    have hosc_eq : oscMode t N M (k : ℤ) =
        ∫ x in ε..R, ((cutoffWindow N M x : ℝ) : ℂ) * f x := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hw_cont ε N hε0).intervalIntegrable_of_Icc hεN)
        ((hw_cont N M hN_pos).intervalIntegrable_of_Icc hNM_le)
      have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hw_cont ε M hε0).intervalIntegrable_of_Icc (hεN.trans hNM_le))
        ((hw_cont M R (lt_of_lt_of_le hN_pos hNM_le)).intervalIntegrable_of_Icc hR_ge)
      have hz1 : ∫ x in ε..(N : ℝ), ((cutoffWindow N M x : ℝ) : ℂ) * f x = 0 := by
        trans ∫ _ in ε..(N : ℝ), (0 : ℂ)
        · refine intervalIntegral.integral_congr fun x hx => ?_
          rw [Set.uIcc_of_le hεN] at hx
          simp [cutoffWindow_eq_zero_of_le hx.2]
        · simp
      have hz2 : ∫ x in (M : ℝ)..R, ((cutoffWindow N M x : ℝ) : ℂ) * f x = 0 := by
        trans ∫ _ in (M : ℝ)..R, (0 : ℂ)
        · refine intervalIntegral.integral_congr fun x hx => ?_
          rw [Set.uIcc_of_le hR_ge] at hx
          simp [cutoffWindow_eq_zero_of_ge hx.1]
        · simp
      have hmode : oscMode t N M (k : ℤ) =
          ∫ x in (N : ℝ)..(M : ℝ), ((cutoffWindow N M x : ℝ) : ℂ) * f x := by
        dsimp [oscMode, f]
        refine intervalIntegral.integral_congr fun x _ => ?_
        push_cast; ring
      rw [← h2, ← h1, hz1, hz2, zero_add, add_zero, hmode]
    have hdiff_eq : (∫ x in ε..R, f x) - oscMode t N M (k : ℤ) =
        (∫ x in ε..c, ((1 - cutoffWindow N M x : ℝ) : ℂ) * f x) +
          (∫ x in c..((N : ℝ) + 1), ((1 - cutoffWindow N M x : ℝ) : ℂ) * f x) +
          (∫ x in ((M : ℝ) - 1)..R, ((1 - cutoffWindow N M x : ℝ) : ℂ) * f x) := by
      have hsub : (∫ x in ε..R, f x) - oscMode t N M (k : ℤ) =
          ∫ x in ε..R, ((1 - cutoffWindow N M x : ℝ) : ℂ) * f x := by
        have hf_int : IntervalIntegrable f volume ε R :=
          (continuousOn_oscBase t (k : ℤ) R hε0).intervalIntegrable_of_Icc
            (hεN.trans (hNM_le.trans hR_ge))
        have hwf_int : IntervalIntegrable (fun x => ((cutoffWindow N M x : ℝ) : ℂ) * f x)
            volume ε R :=
          (hw_cont ε R hε0).intervalIntegrable_of_Icc (hεN.trans (hNM_le.trans hR_ge))
        rw [hosc_eq, ← intervalIntegral.integral_sub hf_int hwf_int]
        refine intervalIntegral.integral_congr fun x _ => ?_
        push_cast; ring
      have hcM1 : c ≤ (M : ℝ) - 1 := hcN.trans hN1M1
      have hcR : c ≤ R := hcM1.trans hM1R
      have hsp1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((h1w_cont ε c hε0).intervalIntegrable_of_Icc hεc)
        ((h1w_cont c R hc0).intervalIntegrable_of_Icc hcR)
      have hsp2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((h1w_cont c ((N : ℝ) + 1) hc0).intervalIntegrable_of_Icc hcN)
        ((h1w_cont ((N : ℝ) + 1) R (by linarith)).intervalIntegrable_of_Icc
          (hN1M1.trans hM1R))
      have hsp3 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((h1w_cont ((N : ℝ) + 1) ((M : ℝ) - 1) (by linarith)).intervalIntegrable_of_Icc hN1M1)
        ((h1w_cont ((M : ℝ) - 1) R (by linarith)).intervalIntegrable_of_Icc hM1R)
      have hz_mid : ∫ x in ((N : ℝ) + 1)..((M : ℝ) - 1),
          ((1 - cutoffWindow N M x : ℝ) : ℂ) * f x = 0 := by
        trans ∫ _ in ((N : ℝ) + 1)..((M : ℝ) - 1), (0 : ℂ)
        · refine intervalIntegral.integral_congr fun x hx => ?_
          rw [Set.uIcc_of_le hN1M1] at hx
          simp [cutoffWindow_eq_one hNM hx.1 hx.2]
        · simp
      rw [hsub, ← hsp1, ← hsp2, ← hsp3, hz_mid, zero_add, add_assoc]
    have hnorm_eq : ‖oscMode t N M (k : ℤ) - ∫ x in ε..R, f x‖ =
        ‖(∫ x in ε..R, f x) - oscMode t N M (k : ℤ)‖ := norm_sub_rev _ _
    rw [hnorm_eq, hdiff_eq]
    have h_l := norm_left_tail_le ht hN hNM hε0 hεN hεc hcN hφ_lo
    have h_r := norm_right_tail_le ht hN hNM hφ_hi hR_ge
    have h_l' : ‖∫ x in ε..c, ((1 - cutoffWindow N M x : ℝ) : ℂ) * f x‖ ≤
        2 * Real.sqrt c / (t - 2 * Real.pi * k * c) := by
      convert h_l using 2; refine intervalIntegral.integral_congr fun x _ => ?_; dsimp [f]; ring
    have h_m' : ‖∫ x in c..((N : ℝ) + 1), ((1 - cutoffWindow N M x : ℝ) : ℂ) * f x‖ ≤ B_mid := by
      convert h_mid using 2; refine intervalIntegral.integral_congr fun x _ => ?_; dsimp [f]; ring
    have h_r' : ‖∫ x in ((M : ℝ) - 1)..R, ((1 - cutoffWindow N M x : ℝ) : ℂ) * f x‖ ≤
        2 * Real.sqrt ((M : ℝ) - 1) / (2 * Real.pi * k * ((M : ℝ) - 1) - t) := by
      convert h_r using 2; refine intervalIntegral.integral_congr fun x _ => ?_; dsimp [f]; ring
    exact (norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add h_l' h_m')) h_r')
  exact le_of_tendsto h_tendsto h_ev

/-! ### Infinite series and tail bounds -/

/-- General shifted `p`-series bound (`a > 0`, `p > 1`): summability and tail-integral bound. -/
lemma tsum_add_rpow_le {a : ℝ} (ha : 0 < a) {p : ℝ} (hp : 1 < p) :
    Summable (fun j : ℕ => ((j : ℝ) + a) ^ (-p)) ∧
      ∑' j : ℕ, ((j : ℝ) + a) ^ (-p) ≤ a ^ (-p) + a ^ (1 - p) / (p - 1) := by
  have hp_pos : 0 < p - 1 := sub_pos.2 hp
  have hs0 : Summable (fun j : ℕ => ((j : ℝ) + a) ^ (-p)) := by
    have htail : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ (-p)) := by
      have h := Real.summable_nat_rpow_inv.2 hp
      rw [← summable_nat_add_iff 1] at h
      refine h.congr fun j => ?_
      push_cast; rw [Real.rpow_neg (by positivity)]
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (by positivity) _) ?_ htail
    intro j
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
  refine ⟨hs0, ?_⟩
  rw [hs0.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add]
  have hanti : AntitoneOn (fun x : ℝ => (x + a) ^ (-p)) (Set.Ici ((0 : ℕ) : ℝ)) :=
    fun x hx y _ hxy =>
      Real.rpow_le_rpow_of_nonpos (by linarith [Set.mem_Ici.1 hx, ha]) (by linarith) (by linarith)
  have hintg : IntegrableOn (fun x : ℝ => (x + a) ^ (-p)) (Set.Ioi ((0 : ℕ) : ℝ)) := by
    have hI := integrableOn_Ioi_rpow_of_lt (by linarith : -p < -1) ha
    have hInd : Integrable ((Set.Ioi a).indicator (fun y : ℝ => y ^ (-p))) volume :=
      hI.integrable_indicator measurableSet_Ioi
    have hComp : Integrable (fun x : ℝ => (Set.Ioi a).indicator (fun y : ℝ => y ^ (-p)) (x + a))
        volume := hInd.comp_add_right a
    refine hComp.integrableOn.congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hmem : x + a ∈ Set.Ioi a := by rw [Set.mem_Ioi]; linarith [Set.mem_Ioi.1 hx]
    exact Set.indicator_of_mem hmem (fun y : ℝ => y ^ (-p))
  have hnonneg : ∀ x ∈ Set.Ioi ((0 : ℕ) : ℝ), 0 ≤ (x + a) ^ (-p) := fun x hx =>
    Real.rpow_nonneg (by linarith [Set.mem_Ioi.1 hx, ha]) _
  have htail := AntitoneOn.tsum_comp_add_le_integral
    (f := fun x : ℝ => (x + a) ^ (-p)) 0 hanti hintg hnonneg
  have htail_eq :
      ∑' k : ℕ, (((k + 0 + 1 : ℕ) : ℝ) + a) ^ (-p) =
        ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) + a) ^ (-p) := by
    refine tsum_congr fun k => ?_; simp
  have hint_le : ∫ x in Set.Ioi ((0 : ℕ) : ℝ), (x + a) ^ (-p) ≤ a ^ (1 - p) / (p - 1) := by
    have ht_lim : Tendsto (fun B : ℝ => ∫ x in ((0 : ℕ) : ℝ)..B, (x + a) ^ (-p)) atTop
        (nhds (∫ x in Set.Ioi ((0 : ℕ) : ℝ), (x + a) ^ (-p))) :=
      intervalIntegral_tendsto_integral_Ioi ((0 : ℕ) : ℝ) hintg tendsto_id
    refine le_of_tendsto ht_lim (eventually_ge_atTop (0 : ℝ) |>.mono fun B hB => ?_)
    rw [intervalIntegral.integral_comp_add_right (fun y => y ^ (-p)) a, Nat.cast_zero, zero_add]
    have h0 : (0 : ℝ) ∉ Set.uIcc a (B + a) := by
      rw [Set.uIcc_of_le (by linarith)]; rintro ⟨h1, _⟩; linarith
    rw [integral_rpow (Or.inr ⟨by linarith, h0⟩)]
    have hbn : 0 ≤ (B + a) ^ (-(p - 1)) := Real.rpow_nonneg (by linarith) _
    rw [show -p + 1 = -(p - 1) by ring, show 1 - p = -(p - 1) by ring]
    have h1 : ((B + a) ^ (-(p - 1)) - a ^ (-(p - 1))) / (-(p - 1)) =
        (a ^ (-(p - 1)) - (B + a) ^ (-(p - 1))) / (p - 1) := by
      rw [div_neg]; ring
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith) hp_pos.le
  rw [htail_eq] at htail
  have htail' : ∑' j : ℕ, (((j + 1 : ℕ) : ℝ) + a) ^ (-p) ≤ a ^ (1 - p) / (p - 1) :=
    htail.trans (by simpa using hint_le)
  have htail'' : ∑' j : ℕ, (((j + 1 : ℕ) : ℝ) + a) ^ (-p) =
      ∑' j : ℕ, ((j : ℝ) + 1 + a) ^ (-p) :=
    tsum_congr fun j => by push_cast; rfl
  linarith

private lemma tsum_shift_peel1 {a p B : ℝ} (ha : 0 < a) (hp : 1 < p)
    (hB : a ^ (-p) + (a + 1) ^ (-p) + (a + 1) ^ (1 - p) / (p - 1) ≤ B) :
    Summable (fun j : ℕ => ((j : ℝ) + a) ^ (-p)) ∧
      ∑' j : ℕ, ((j : ℝ) + a) ^ (-p) ≤ B := by
  obtain ⟨hs, hle⟩ := tsum_add_rpow_le (a := a + 1) (by linarith) hp
  have hs' : Summable (fun j : ℕ => ((j : ℝ) + a) ^ (-p)) := by
    rw [← summable_nat_add_iff 1]
    exact hs.congr fun j => by push_cast; ring_nf
  refine ⟨hs', ?_⟩
  rw [hs'.tsum_eq_zero_add]
  have hshift : ∑' j : ℕ, (((j + 1 : ℕ) : ℝ) + a) ^ (-p) =
      ∑' j : ℕ, ((j : ℝ) + (a + 1)) ^ (-p) :=
    tsum_congr fun j => by push_cast; ring_nf
  rw [hshift]
  simp only [Nat.cast_zero, zero_add]
  linarith

lemma tsum_inv_sq_le :
    Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-(2 : ℝ))) ∧
      ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(2 : ℝ)) ≤ 7 / 4 :=
  tsum_shift_peel1 (by norm_num) (by norm_num) (by norm_num)

lemma tsum_inv_cube_le :
    Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-(3 : ℝ))) ∧
      ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ)) ≤ 5 / 4 :=
  tsum_shift_peel1 (by norm_num) (by norm_num) (by norm_num)

lemma tsum_shift_four_fifths_sq_le :
    Summable (fun j : ℕ => ((j : ℝ) + 9 / 5) ^ (-(2 : ℝ))) ∧
      ∑' j : ℕ, ((j : ℝ) + 9 / 5) ^ (-(2 : ℝ)) ≤ 4 / 5 :=
  tsum_shift_peel1 (by norm_num) (by norm_num) (by norm_num)

lemma tsum_shift_four_fifths_cube_le :
    Summable (fun j : ℕ => ((j : ℝ) + 9 / 5) ^ (-(3 : ℝ))) ∧
      ∑' j : ℕ, ((j : ℝ) + 9 / 5) ^ (-(3 : ℝ)) ≤ 33 / 100 := by
  obtain ⟨hs, hle⟩ := tsum_add_rpow_le (a := (9 / 5 : ℝ)) (by norm_num) (p := 3) (by norm_num)
  exact ⟨hs, hle.trans (by norm_num)⟩

lemma tsum_shift_three_quarters_sq_le :
    Summable (fun j : ℕ => ((j : ℝ) + 3 / 4) ^ (-(2 : ℝ))) ∧
      ∑' j : ℕ, ((j : ℝ) + 3 / 4) ^ (-(2 : ℝ)) ≤ 268 / 100 :=
  tsum_shift_peel1 (by norm_num) (by norm_num) (by norm_num)

lemma tsum_shift_three_quarters_cube_le :
    Summable (fun j : ℕ => ((j : ℝ) + 3 / 4) ^ (-(3 : ℝ))) ∧
      ∑' j : ℕ, ((j : ℝ) + 3 / 4) ^ (-(3 : ℝ)) ≤ 273 / 100 :=
  tsum_shift_peel1 (by norm_num) (by norm_num) (by norm_num)

/-- Left-tail sum over `1 ≤ k ≤ N - 2` for `N ≥ 4` and `2π N^2 ≤ t`. -/
lemma sum_left_tails_le {t : ℝ} {N : ℕ} (hN : 4 ≤ N) (ht : 2 * Real.pi * (N : ℝ) ^ 2 ≤ t) :
    ∑ k ∈ Finset.Icc 1 (N - 2),
        2 * Real.sqrt ((N : ℝ) + 1) / (t - 2 * Real.pi * (k : ℝ) * ((N : ℝ) + 1)) ≤
      (1 + Real.log ((N : ℝ) - 1)) / (Real.pi * Real.sqrt ((N : ℝ) + 1)) := by
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.2 hN1_pos
  have hterm : ∀ k ∈ Finset.Icc 1 (N - 2),
      2 * Real.sqrt ((N : ℝ) + 1) / (t - 2 * Real.pi * (k : ℝ) * ((N : ℝ) + 1)) ≤
        (1 / (Real.pi * Real.sqrt ((N : ℝ) + 1))) * ((N - 1 - k : ℕ) : ℝ)⁻¹ := fun k hk => by
    rw [Finset.mem_Icc] at hk
    have hj_pos : (0 : ℝ) < ((N - 1 - k : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < N - 1 - k)
    have hden_ge : 2 * Real.pi * ((N - 1 - k : ℕ) : ℝ) * ((N : ℝ) + 1) ≤
        t - 2 * Real.pi * (k : ℝ) * ((N : ℝ) + 1) := by
      have hk_eq : (k : ℝ) + ((N - 1 - k : ℕ) : ℝ) = (N : ℝ) - 1 := by
        have h1 : k + (N - 1 - k) = N - 1 := by omega
        have h2 : ((k + (N - 1 - k) : ℕ) : ℝ) = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at h2
        exact h2
      have hprod : ((N : ℝ) - 1) * ((N : ℝ) + 1) ≤ (N : ℝ) ^ 2 := by nlinarith
      have hsum : ((N - 1 - k : ℕ) : ℝ) * ((N : ℝ) + 1) + (k : ℝ) * ((N : ℝ) + 1) ≤
          (N : ℝ) ^ 2 := by
        calc ((N - 1 - k : ℕ) : ℝ) * ((N : ℝ) + 1) + (k : ℝ) * ((N : ℝ) + 1)
            = ((k : ℝ) + ((N - 1 - k : ℕ) : ℝ)) * ((N : ℝ) + 1) := by ring
          _ = ((N : ℝ) - 1) * ((N : ℝ) + 1) := by rw [hk_eq]
          _ ≤ (N : ℝ) ^ 2 := hprod
      nlinarith [Real.pi_pos]
    have hden_pos : 0 < 2 * Real.pi * ((N - 1 - k : ℕ) : ℝ) * ((N : ℝ) + 1) := by positivity
    have hdiv : 2 * Real.sqrt ((N : ℝ) + 1) / (t - 2 * Real.pi * (k : ℝ) * ((N : ℝ) + 1)) ≤
        2 * Real.sqrt ((N : ℝ) + 1) / (2 * Real.pi * ((N - 1 - k : ℕ) : ℝ) * ((N : ℝ) + 1)) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
    have hsq : Real.sqrt ((N : ℝ) + 1) ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt hN1_pos.le
    calc 2 * Real.sqrt ((N : ℝ) + 1) / (t - 2 * Real.pi * (k : ℝ) * ((N : ℝ) + 1))
        ≤ 2 * Real.sqrt ((N : ℝ) + 1) / (2 * Real.pi * ((N - 1 - k : ℕ) : ℝ) * ((N : ℝ) + 1)) :=
          hdiv
      _ = 2 * Real.sqrt ((N : ℝ) + 1) /
            (2 * Real.pi * ((N - 1 - k : ℕ) : ℝ) * Real.sqrt ((N : ℝ) + 1) ^ 2) := by rw [hsq]
      _ = (1 / (Real.pi * Real.sqrt ((N : ℝ) + 1))) * ((N - 1 - k : ℕ) : ℝ)⁻¹ := by field_simp
  have hsum1 : ∑ k ∈ Finset.Icc 1 (N - 2),
      2 * Real.sqrt ((N : ℝ) + 1) / (t - 2 * Real.pi * (k : ℝ) * ((N : ℝ) + 1)) ≤
      (1 / (Real.pi * Real.sqrt ((N : ℝ) + 1))) *
        ∑ k ∈ Finset.Icc 1 (N - 2), ((N - 1 - k : ℕ) : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hreindex : ∑ k ∈ Finset.Icc 1 (N - 2), ((N - 1 - k : ℕ) : ℝ)⁻¹ =
      ∑ j ∈ Finset.Icc 1 (N - 2), ((j : ℝ)⁻¹) := by
    refine Finset.sum_bij (fun k _ => N - 1 - k) (fun k hk => ?_) (fun k₁ hk₁ k₂ hk₂ heq => ?_)
      (fun j hj => ?_) (fun _ _ => rfl)
    · rw [Finset.mem_Icc] at hk ⊢; omega
    · rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · rw [Finset.mem_Icc] at hj
      exact ⟨N - 1 - j, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
  have hharm := harmonic_le_log_add_half (N := N - 2) (by omega)
  have hlog_le : Real.log (((N - 2 : ℕ) : ℝ) + 1 / 2) - Real.log (3 / 2) ≤
      Real.log ((N : ℝ) - 1) := by
    have hN2 : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ N)]; norm_num
    have h1 : Real.log (((N - 2 : ℕ) : ℝ) + 1 / 2) ≤ Real.log ((N : ℝ) - 1) := by
      refine Real.log_le_log (by rw [hN2]; linarith [show (4 : ℝ) ≤ N by exact_mod_cast hN]) ?_
      rw [hN2]; linarith
    have h2 : 0 ≤ Real.log (3 / 2) := Real.log_nonneg (by norm_num)
    linarith
  rw [hreindex] at hsum1
  refine hsum1.trans ?_
  rw [one_div, mul_comm ((Real.pi * Real.sqrt ((N : ℝ) + 1))⁻¹), ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (hharm.trans (by linarith)) (by positivity)

private lemma em6_err_le {t : ℝ} (ht : 114 ≤ t) {M : ℕ} (hM_lo : t ^ 2 ≤ (M : ℝ)) :
    ‖riemannZeta (1 / 2 + t * Complex.I) - em6Main M (1 / 2 + t * Complex.I)‖ ≤ 0.001 / t := by
  have ht0 : 0 < t := by linarith
  have hM_ge : (12996 : ℝ) ≤ M := by nlinarith
  have hM1_t : (0.99 * t) ^ 2 ≤ (M : ℝ) - 1 := by nlinarith
  let s : ℂ := 1 / 2 + (t : ℂ) * Complex.I
  have hs : s ∈ QP0 := ⟨by simp [s], by simp [s, ht0]⟩
  have hem6 := zeta_em6_error hs (N := M) (by exact_mod_cast (by linarith : (2 : ℝ) ≤ M))
  have hs_re : s.re = 1 / 2 := by simp [s]
  have hb : ∀ j : ℕ, j ≤ 5 → ‖s + (j : ℂ)‖ ≤ 1.05 * t := fun j hj => by
    have hj5 : (j : ℝ) ≤ 5 := by exact_mod_cast hj
    have h_eq : s + (j : ℂ) = ((1 / 2 + (j : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      dsimp [s]; push_cast; ring
    have hre : ‖s + (j : ℂ)‖ ≤ ‖((1 / 2 + (j : ℝ) : ℝ) : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := by
      rw [h_eq]; exact norm_add_le _ _
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht0.le, Complex.norm_I, mul_one] at hre
    linarith
  have hP6 : ‖P6 s‖ ≤ (1.05 * t) ^ 6 := by
    dsimp [P6]; simp only [norm_mul]
    have h0 := hb 0 (by omega); have h1 := hb 1 (by omega); have h2 := hb 2 (by omega)
    have h3 := hb 3 (by omega); have h4 := hb 4 (by omega); have h5 := hb 5 (by omega)
    have h0' : ‖s‖ ≤ 1.05 * t := by simpa using h0
    have hp01 : ‖s‖ * ‖s + 1‖ ≤ (1.05 * t) ^ 2 := by
      nlinarith [norm_nonneg s, norm_nonneg (s + 1), h0']
    have h2' : ‖s + 2‖ ≤ 1.05 * t := by simpa using h2
    have h3' : ‖s + 3‖ ≤ 1.05 * t := by simpa using h3
    have h4' : ‖s + 4‖ ≤ 1.05 * t := by simpa using h4
    have h5' : ‖s + 5‖ ≤ 1.05 * t := by simpa using h5
    have hp23 : ‖s + 2‖ * ‖s + 3‖ ≤ (1.05 * t) ^ 2 := by
      rw [sq]; exact mul_le_mul h2' h3' (norm_nonneg _) (by positivity)
    have hp45 : ‖s + 4‖ * ‖s + 5‖ ≤ (1.05 * t) ^ 2 := by
      rw [sq]; exact mul_le_mul h4' h5' (norm_nonneg _) (by positivity)
    calc ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ‖s + 4‖ * ‖s + 5‖
        = (‖s‖ * ‖s + 1‖) * (‖s + 2‖ * ‖s + 3‖) * (‖s + 4‖ * ‖s + 5‖) := by ring
      _ ≤ (1.05 * t) ^ 2 * (1.05 * t) ^ 2 * (1.05 * t) ^ 2 :=
          mul_le_mul (mul_le_mul hp01 hp23 (by positivity) (by positivity))
            hp45 (by positivity) (by positivity)
      _ = (1.05 * t) ^ 6 := by ring
  have hM1_pow : ((M - 1 : ℕ) : ℝ) ^ (-(s.re + 5)) ≤ (0.99 * t) ^ (-(11 : ℝ)) := by
    have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub (by exact_mod_cast (by linarith : (1 : ℝ) ≤ M) : 1 ≤ M)]; norm_num
    rw [hcast, hs_re, show -(1 / 2 + 5 : ℝ) = -(11 / 2 : ℝ) by norm_num]
    calc ((M : ℝ) - 1) ^ (-(11 / 2 : ℝ))
        ≤ ((0.99 * t) ^ 2) ^ (-(11 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hM1_t (by norm_num)
      _ = (0.99 * t) ^ (-(11 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  refine hem6.trans ?_
  rw [hs_re]
  have hM1_pow' : ((M - 1 : ℕ) : ℝ) ^ (-(1 / 2 + 5 : ℝ)) ≤ (0.99 * t) ^ (-(11 : ℝ)) := by
    simpa [hs_re] using hM1_pow
  have hdiv : ‖P6 s‖ / (30240 * (1 / 2 + 5)) * ((M - 1 : ℕ) : ℝ) ^ (-(1 / 2 + 5 : ℝ)) ≤
      (1.05 * t) ^ 6 / 166320 * (0.99 * t) ^ (-(11 : ℝ)) :=
    mul_le_mul (show ‖P6 s‖ / (30240 * (1 / 2 + 5)) ≤ (1.05 * t) ^ 6 / 166320 by linarith [hP6])
      hM1_pow' (by positivity) (by positivity)
  refine hdiv.trans ?_
  rw [show (-(11 : ℝ)) = -((11 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
    Real.rpow_natCast]
  have ht4 : (114 : ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) ht 4
  have hsimp : (1.05 * t) ^ 6 / 166320 * ((0.99 * t) ^ 11)⁻¹ =
      (1.05 ^ 6 / (166320 * 0.99 ^ 11)) * (t ^ 4)⁻¹ / t := by
    field_simp
  rw [hsimp]
  have h1 : (t ^ 4)⁻¹ ≤ ((114 : ℝ) ^ 4)⁻¹ := inv_anti₀ (by positivity) ht4
  have h2 : (1.05 ^ 6 / (166320 * 0.99 ^ 11)) * (t ^ 4)⁻¹ ≤ 0.001 := by
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (by norm_num)
  exact div_le_div_of_nonneg_right h2 ht0.le

private lemma em6_fac_le {t : ℝ} (ht : 114 ≤ t) {M : ℕ} (hM_lo : t ^ 2 ≤ (M : ℝ)) :
    ‖((M : ℂ) ^ (-(1 / 2 : ℂ) - t * Complex.I)) *
        (1 / 2 + (1 / 2 + t * Complex.I) / (12 * (M : ℂ)) -
          (1 / 2 + t * Complex.I) * ((1 / 2 : ℂ) + t * Complex.I + 1) *
            ((1 / 2 : ℂ) + t * Complex.I + 2) / (720 * (M : ℂ) ^ 3))‖ ≤
      0.51 / t := by
  have ht0 : 0 < t := by linarith
  have hM_pos : (0 : ℝ) < M := by nlinarith
  have hsqrt_M : t ≤ Real.sqrt (M : ℝ) := by
    rw [← Real.sqrt_sq ht0.le]; exact Real.sqrt_le_sqrt hM_lo
  let s : ℂ := 1 / 2 + (t : ℂ) * Complex.I
  have hMpow_norm : ‖(M : ℂ) ^ (-(1 / 2 : ℂ) - t * Complex.I)‖ = (Real.sqrt M)⁻¹ := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hM_pos]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.div_ofNat_re,
      Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_zero]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hM_pos.le]
  have hsk : ∀ j : ℕ, j ≤ 2 → ‖s + (j : ℂ)‖ ≤ 1.05 * t := fun j hj => by
    have hj2 : (j : ℝ) ≤ 2 := by exact_mod_cast hj
    have h_eq : s + (j : ℂ) = ((1 / 2 + (j : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      dsimp [s]; push_cast; ring
    have hre : ‖s + (j : ℂ)‖ ≤ ‖((1 / 2 + (j : ℝ) : ℝ) : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := by
      rw [h_eq]; exact norm_add_le _ _
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht0.le, Complex.norm_I, mul_one] at hre
    linarith
  have hs0 : ‖s‖ ≤ 1.05 * t := by simpa using hsk 0 (by omega)
  have hs1 : ‖s + 1‖ ≤ 1.05 * t := by simpa using hsk 1 (by omega)
  have hs2 : ‖s + 2‖ ≤ 1.05 * t := by simpa using hsk 2 (by omega)
  have hterm1 : ‖s / (12 * (M : ℂ))‖ ≤ 0.001 := by
    rw [norm_div, norm_mul, Complex.norm_natCast, show ‖(12 : ℂ)‖ = 12 by norm_num,
      div_le_iff₀ (by positivity)]
    have hMt : 114 * t ≤ (M : ℝ) := by nlinarith
    nlinarith
  have hterm2 : ‖s * (s + 1) * (s + 2) / (720 * (M : ℂ) ^ 3)‖ ≤ 0.001 := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast,
      show ‖(720 : ℂ)‖ = 720 by norm_num, div_le_iff₀ (by positivity)]
    have hprod : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ (1.05 * t) ^ 3 :=
      calc ‖s‖ * ‖s + 1‖ * ‖s + 2‖
          ≤ (1.05 * t) * (1.05 * t) * (1.05 * t) :=
            mul_le_mul (mul_le_mul hs0 hs1 (norm_nonneg _) (by positivity))
              hs2 (norm_nonneg _) (by positivity)
        _ = (1.05 * t) ^ 3 := by ring
    have ht6 : t ^ 6 ≤ (M : ℝ) ^ 3 := by
      simpa [show (t ^ 2) ^ 3 = t ^ 6 by ring] using pow_le_pow_left₀ (by positivity) hM_lo 3
    have ht3 : (114 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ht 3
    have hcmp : (1.05 * t) ^ 3 ≤ 0.001 * (720 * t ^ 6) := by
      have : (1.05 : ℝ) ^ 3 ≤ 0.001 * 720 * (114 : ℝ) ^ 3 := by norm_num
      nlinarith
    nlinarith
  have hbr : ‖1 / 2 + s / (12 * (M : ℂ)) - s * (s + 1) * (s + 2) / (720 * (M : ℂ) ^ 3)‖ ≤
      0.502 := by
    have h1 := norm_sub_le (1 / 2 + s / (12 * (M : ℂ)))
      (s * (s + 1) * (s + 2) / (720 * (M : ℂ) ^ 3))
    have h2 := norm_add_le (1 / 2 : ℂ) (s / (12 * (M : ℂ)))
    rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at h2
    linarith [hterm1, hterm2, h1, h2]
  rw [norm_mul, hMpow_norm]
  calc (Real.sqrt M)⁻¹ *
        ‖1 / 2 + s / (12 * (M : ℂ)) - s * (s + 1) * (s + 2) / (720 * (M : ℂ) ^ 3)‖
      ≤ t⁻¹ * 0.502 := mul_le_mul (inv_anti₀ ht0 hsqrt_M) hbr (norm_nonneg _) (by positivity)
    _ ≤ 0.51 / t := by rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_right (by norm_num) ht0.le

private lemma right_tails_sum_le {t : ℝ} (ht : 114 ≤ t) {N M : ℕ} (hN : 1 ≤ N)
    (hM_lo : t ^ 2 ≤ (M : ℝ)) :
    ∑ k ∈ Finset.Icc 1 N,
        2 * Real.sqrt ((M : ℝ) - 1) / (2 * Real.pi * k * ((M : ℝ) - 1) - t) ≤
      0.41 * (1 + Real.log N) / t := by
  have ht0 : 0 < t := by linarith
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hM1_t : (0.99 * t) ^ 2 ≤ (M : ℝ) - 1 := by nlinarith
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by nlinarith
  have hsqrt_M1 : 0.99 * t ≤ Real.sqrt ((M : ℝ) - 1) := by
    rw [← Real.sqrt_sq (x := 0.99 * t) (by positivity)]; exact Real.sqrt_le_sqrt hM1_t
  have hMt : 113 * t ≤ (M : ℝ) - 1 := by nlinarith
  have hterm : ∀ k ∈ Finset.Icc 1 N,
      2 * Real.sqrt ((M : ℝ) - 1) / (2 * Real.pi * k * ((M : ℝ) - 1) - t) ≤
        (0.41 / t) * ((k : ℝ)⁻¹) := fun k hk => by
    rw [Finset.mem_Icc] at hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    have hden_ge : 5 * (k : ℝ) * ((M : ℝ) - 1) ≤ 2 * Real.pi * k * ((M : ℝ) - 1) - t := by
      have hpi3 : (3 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      have hkM : t ≤ (k : ℝ) * ((M : ℝ) - 1) := by nlinarith [hk1, hMt, ht0]
      nlinarith [hk1, hMt, hpi3, hM1_pos, hkM, ht0]
    have hden_pos : 0 < 5 * (k : ℝ) * ((M : ℝ) - 1) := by positivity
    have h1 : 2 * Real.sqrt ((M : ℝ) - 1) / (2 * Real.pi * k * ((M : ℝ) - 1) - t) ≤
        2 * Real.sqrt ((M : ℝ) - 1) / (5 * (k : ℝ) * ((M : ℝ) - 1)) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
    have h2 : 2 * Real.sqrt ((M : ℝ) - 1) / (5 * (k : ℝ) * ((M : ℝ) - 1)) =
        (2 / (5 * Real.sqrt ((M : ℝ) - 1))) * ((k : ℝ)⁻¹) := by
      have hsq : Real.sqrt ((M : ℝ) - 1) ^ 2 = (M : ℝ) - 1 := Real.sq_sqrt hM1_pos.le
      calc 2 * Real.sqrt ((M : ℝ) - 1) / (5 * (k : ℝ) * ((M : ℝ) - 1))
          = 2 * Real.sqrt ((M : ℝ) - 1) / (5 * (k : ℝ) * Real.sqrt ((M : ℝ) - 1) ^ 2) := by
              rw [hsq]
        _ = (2 / (5 * Real.sqrt ((M : ℝ) - 1))) * ((k : ℝ)⁻¹) := by field_simp
    rw [h2] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [div_le_div_iff₀ (by positivity) ht0]
    linarith
  have hsum_le : ∑ k ∈ Finset.Icc 1 N,
      2 * Real.sqrt ((M : ℝ) - 1) / (2 * Real.pi * k * ((M : ℝ) - 1) - t) ≤
      (0.41 / t) * ∑ k ∈ Finset.Icc 1 N, ((k : ℝ)⁻¹) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
  have hharm := harmonic_le_log_add_half hN
  have hlog_le : Real.log ((N : ℝ) + 1 / 2) - Real.log (3 / 2) ≤ Real.log N := by
    have h1 : Real.log ((N : ℝ) + 1 / 2) ≤ Real.log ((3 / 2 : ℝ) * N) :=
      Real.log_le_log (by positivity) (by linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN])
    rw [Real.log_mul (by norm_num) hN_pos.ne'] at h1
    linarith
  refine hsum_le.trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hharm.trans (by linarith)) (by norm_num)) ht0.le

/-- Combined bound for EM6 remainder, `em6Factor` leftover, `mode_zero_em_cancel`, and
right tails `1 ≤ k ≤ N`. -/
lemma em6_mode0_right_tails_le {t : ℝ} (ht : 114 ≤ t) {N M : ℕ}
    (hN : 4 ≤ N) (hN_hi : (N : ℝ) ^ 2 ≤ t / (2 * Real.pi))
    (hM_lo : t ^ 2 ≤ (M : ℝ)) (hNM : N + 2 ≤ M) :
    ‖riemannZeta (1 / 2 + t * Complex.I) - em6Main M (1 / 2 + t * Complex.I)‖ +
        ‖((M : ℂ) ^ (-(1 / 2 : ℂ) - t * Complex.I)) *
            ((M : ℂ) / ((1 / 2 : ℂ) + t * Complex.I - 1)) + oscMode t N M 0‖ +
        ‖((M : ℂ) ^ (-(1 / 2 : ℂ) - t * Complex.I)) *
            (1 / 2 + (1 / 2 + t * Complex.I) / (12 * (M : ℂ)) -
              (1 / 2 + t * Complex.I) * ((1 / 2 : ℂ) + t * Complex.I + 1) *
                ((1 / 2 : ℂ) + t * Complex.I + 2) / (720 * (M : ℂ) ^ 3))‖ +
        ∑ k ∈ Finset.Icc 1 N,
          2 * Real.sqrt ((M : ℝ) - 1) / (2 * Real.pi * k * ((M : ℝ) - 1) - t) ≤
      (8 / 100 : ℝ) / Real.sqrt (N : ℝ) := by
  have ht0 : 0 < t := by linarith
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hM1_t : (0.99 * t) ^ 2 ≤ (M : ℝ) - 1 := by nlinarith
  have hsqrt_M1 : 0.99 * t ≤ Real.sqrt ((M : ℝ) - 1) := by
    rw [← Real.sqrt_sq (x := 0.99 * t) (by positivity)]; exact Real.sqrt_le_sqrt hM1_t
  have hem6_num := em6_err_le ht hM_lo
  have hfac_num := em6_fac_le ht hM_lo
  have hmode0 := mode_zero_em_cancel ht0 (by omega : 1 ≤ N) hNM
  have hmode0' :
      ‖((M : ℂ) ^ (-(1 / 2 : ℂ) - t * Complex.I)) *
          ((M : ℂ) / ((1 / 2 : ℂ) + t * Complex.I - 1)) + oscMode t N M 0‖ ≤
        Real.sqrt ((N : ℝ) + 1) / t + 0.51 / t := by
    refine hmode0.trans (add_le_add le_rfl ?_)
    rw [one_div]
    calc (2 * Real.sqrt ((M : ℝ) - 1))⁻¹ ≤ (2 * (0.99 * t))⁻¹ :=
          inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hsqrt_M1 (by norm_num))
      _ ≤ 0.51 / t := by
          rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) ht0]; linarith
  have hrtails := right_tails_sum_le ht (by omega : 1 ≤ N) hM_lo
  have hsqrt_N : 0 < Real.sqrt N := Real.sqrt_pos.2 hN_pos
  have hlogN_le : Real.log N ≤ Real.sqrt N := by
    have hq : 0 < (N : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hN_pos _
    have hlog4 := log_le_linear_at (x := (N : ℝ) ^ ((1 : ℝ) / 4)) (c := 1) hq zero_lt_one
    rw [Real.log_one, div_one, zero_add] at hlog4
    have hlog_eq : Real.log N = 4 * Real.log ((N : ℝ) ^ ((1 : ℝ) / 4)) := by
      rw [Real.log_rpow hN_pos]; ring
    have hsq_eq : Real.sqrt N = ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
    have hle : 4 * ((N : ℝ) ^ ((1 : ℝ) / 4) - 1) ≤ ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
      nlinarith [sq_nonneg ((N : ℝ) ^ ((1 : ℝ) / 4) - 2)]
    linarith
  have hsqrt_N1 : Real.sqrt ((N : ℝ) + 1) ≤ 1.12 * Real.sqrt N := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1.12 * Real.sqrt N)]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, Real.sq_sqrt hN_pos.le]
    nlinarith
  have hsqrt_le_halfN : Real.sqrt N ≤ (N : ℝ) / 2 := by
    have h1 : 2 ≤ Real.sqrt N := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN_pos.le
    nlinarith
  have hnum_le :
      (0.001 / t + (Real.sqrt ((N : ℝ) + 1) / t + 0.51 / t) + 0.51 / t +
        0.41 * (1 + Real.log N) / t) * Real.sqrt N ≤ 2.246 * N / t := by
    have h_inner :
        (0.001 + Real.sqrt ((N : ℝ) + 1) + 0.51 + 0.51 + 0.41 * (1 + Real.log N)) *
          Real.sqrt N ≤ 2.246 * N := by
      have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN_pos.le
      nlinarith
    calc (0.001 / t + (Real.sqrt ((N : ℝ) + 1) / t + 0.51 / t) + 0.51 / t +
            0.41 * (1 + Real.log N) / t) * Real.sqrt N
        = ((0.001 + Real.sqrt ((N : ℝ) + 1) + 0.51 + 0.51 + 0.41 * (1 + Real.log N)) *
            Real.sqrt N) / t := by ring
      _ ≤ 2.246 * N / t := div_le_div_of_nonneg_right h_inner ht0.le
  have hfrac_le : 2.246 * (N : ℝ) / t ≤ 8 / 100 := by
    rw [div_le_iff₀ ht0]
    rcases eq_or_lt_of_le hN with rfl | hN5
    · norm_num; linarith
    · have hN5' : (5 : ℝ) ≤ N := by exact_mod_cast hN5
      have hpi314 : (3.14 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d4]
      have ht_ge : 2 * Real.pi * (N : ℝ) ^ 2 ≤ t := by
        linarith [(le_div_iff₀ (by positivity)).1 hN_hi]
      nlinarith
  have h_tot :
      0.001 / t + (Real.sqrt ((N : ℝ) + 1) / t + 0.51 / t) + 0.51 / t +
        0.41 * (1 + Real.log N) / t ≤ (8 / 100 : ℝ) / Real.sqrt N := by
    rw [le_div_iff₀ hsqrt_N]
    exact hnum_le.trans hfrac_le
  linarith [hem6_num, hmode0', hfac_num, hrtails]

/-! ### 2nd-IBP tail bounds (`k ≤ -1` and `k ≥ N + 3`) -/

private lemma ibp2_coeffs_le {t : ℝ} (ht : 114 ≤ t) {N M : ℕ} (hN : 4 ≤ N)
    (hN_hi : (N : ℝ) ^ 2 ≤ t / (2 * Real.pi)) (hM_lo : t ^ 2 ≤ (M : ℝ))
    {c_top : ℝ} (hc_top : 0 ≤ c_top) (ht_hi : t ≤ 2 * Real.pi * ((N : ℝ) + c_top) ^ 2) :
    ((15 / 4 : ℝ) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) + ((M : ℝ) - 1) ^ (-(1 / 2 : ℝ))) +
        (13 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 2 : ℝ)) + ((M : ℝ) - 1) ^ (-(3 / 2 : ℝ))) ≤
        (475 / 100 : ℝ) / Real.sqrt N ∧
      t * (4 * (N : ℝ) ^ (-(5 / 2 : ℝ)) + 3 * ((M : ℝ) - 1) ^ (-(5 / 2 : ℝ))) ≤
        2 * Real.pi * (1 + c_top / 4) ^ 2 * 4.001 / Real.sqrt N := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hpi3 : (3 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have ht_ge : 2 * Real.pi * (N : ℝ) ^ 2 ≤ t := by
    linarith [(le_div_iff₀ (by positivity)).1 hN_hi]
  have hM1_ge : 100 * (N : ℝ) ^ 2 ≤ (M : ℝ) - 1 := by
    have ht_ge6 : 6 * (N : ℝ) ^ 2 ≤ t := by nlinarith
    have hsq : 36 * (N : ℝ) ^ 4 ≤ t ^ 2 := by nlinarith
    have hN2_ge : 16 ≤ (N : ℝ) ^ 2 := by nlinarith [hN4]
    have hN4_ge : 16 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 := by nlinarith [hN2_ge, sq_nonneg (N : ℝ)]
    nlinarith [ht]
  have hN_m12 : (N : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt N)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hN_pos.le]
  have hM1_m12 : ((M : ℝ) - 1) ^ (-(1 / 2 : ℝ)) ≤ (1 / 40 : ℝ) * (Real.sqrt N)⁻¹ := by
    have h1 : (1600 : ℝ) * N ≤ (M : ℝ) - 1 := by nlinarith
    have h2 : ((M : ℝ) - 1) ^ (-(1 / 2 : ℝ)) ≤ ((1600 : ℝ) * N) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
    rw [Real.mul_rpow (by norm_num) hN_pos.le, show (1600 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 40 by
      rw [show (1600 : ℝ) = 40 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num, hN_m12] at h2
    exact h2
  have hN_m32 : (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (1 / 4 : ℝ) * (Real.sqrt N)⁻¹ := by
    rw [show (-(3 / 2 : ℝ)) = (-1 : ℝ) + -(1 / 2 : ℝ) by norm_num, Real.rpow_add hN_pos,
      Real.rpow_neg_one, hN_m12]
    have hinv : (N : ℝ)⁻¹ ≤ 1 / 4 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hN4
    exact mul_le_mul_of_nonneg_right hinv (by positivity)
  have hM1_m32 : ((M : ℝ) - 1) ^ (-(3 / 2 : ℝ)) ≤ (1 / 1000 : ℝ) * (Real.sqrt N)⁻¹ := by
    have h1 : (100 : ℝ) * N ≤ (M : ℝ) - 1 := by nlinarith
    have h2 : ((M : ℝ) - 1) ^ (-(3 / 2 : ℝ)) ≤ ((100 : ℝ) * N) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
    have h3 : ((100 : ℝ) * N) ^ (-(3 / 2 : ℝ)) = (1 / 1000 : ℝ) * (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) hN_pos.le]
      have h100 : (100 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / 1000 := by
        rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h100]
    nlinarith [hN_m32, show (0 : ℝ) ≤ (Real.sqrt N)⁻¹ by positivity]
  have hc2 : ((15 / 4 : ℝ) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) + ((M : ℝ) - 1) ^ (-(1 / 2 : ℝ))) +
      (13 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 2 : ℝ)) + ((M : ℝ) - 1) ^ (-(3 / 2 : ℝ))) ≤
      (475 / 100 : ℝ) / Real.sqrt N := by
    rw [hN_m12, div_eq_mul_inv (475 / 100 : ℝ)]
    linarith [hM1_m12, hN_m32, hM1_m32, show (0 : ℝ) ≤ (Real.sqrt N)⁻¹ by positivity]
  have hN_m52 : (N : ℝ) ^ (-(5 / 2 : ℝ)) = (N : ℝ) ^ (-2 : ℝ) * (Real.sqrt N)⁻¹ := by
    rw [show (-(5 / 2 : ℝ)) = (-2 : ℝ) + -(1 / 2 : ℝ) by norm_num, Real.rpow_add hN_pos, hN_m12]
  have hM1_m52 : ((M : ℝ) - 1) ^ (-(5 / 2 : ℝ)) ≤ (1 / 100000 : ℝ) * (N : ℝ) ^ (-(5 / 2 : ℝ)) := by
    have h1 : (100 : ℝ) * N ≤ (M : ℝ) - 1 := by nlinarith
    have h2 : ((M : ℝ) - 1) ^ (-(5 / 2 : ℝ)) ≤ ((100 : ℝ) * N) ^ (-(5 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
    rw [Real.mul_rpow (by norm_num) hN_pos.le, show (100 : ℝ) ^ (-(5 / 2 : ℝ)) = 1 / 100000 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num] at h2
    exact h2
  have htm2 : t * (N : ℝ) ^ (-2 : ℝ) ≤ 2 * Real.pi * (1 + c_top / 4) ^ 2 := by
    have hNc : (N : ℝ) + c_top ≤ (1 + c_top / 4) * N := by nlinarith [hN4, hc_top]
    have hsq : ((N : ℝ) + c_top) ^ 2 ≤ ((1 + c_top / 4) * N) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hNc 2
    have ht_le : t ≤ 2 * Real.pi * (1 + c_top / 4) ^ 2 * N ^ 2 := by
      nlinarith [Real.pi_pos, hsq]
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN_pos.le, Real.rpow_natCast,
      mul_inv_le_iff₀ (pow_pos hN_pos 2)]
    linarith
  have hc3 : t * (4 * (N : ℝ) ^ (-(5 / 2 : ℝ)) + 3 * ((M : ℝ) - 1) ^ (-(5 / 2 : ℝ))) ≤
      2 * Real.pi * (1 + c_top / 4) ^ 2 * 4.001 / Real.sqrt N := by
    have hsum : 4 * (N : ℝ) ^ (-(5 / 2 : ℝ)) + 3 * ((M : ℝ) - 1) ^ (-(5 / 2 : ℝ)) ≤
        4.001 * ((N : ℝ) ^ (-2 : ℝ) * (Real.sqrt N)⁻¹) := by
      rw [← hN_m52]; linarith [show (0 : ℝ) ≤ (N : ℝ) ^ (-(5 / 2 : ℝ)) by positivity]
    have h1 : t * (4 * (N : ℝ) ^ (-(5 / 2 : ℝ)) + 3 * ((M : ℝ) - 1) ^ (-(5 / 2 : ℝ))) ≤
        (t * (N : ℝ) ^ (-2 : ℝ)) * (4.001 * (Real.sqrt N)⁻¹) := by
      calc t * (4 * (N : ℝ) ^ (-(5 / 2 : ℝ)) + 3 * ((M : ℝ) - 1) ^ (-(5 / 2 : ℝ)))
          ≤ t * (4.001 * ((N : ℝ) ^ (-2 : ℝ) * (Real.sqrt N)⁻¹)) :=
            mul_le_mul_of_nonneg_left hsum (by linarith)
        _ = (t * (N : ℝ) ^ (-2 : ℝ)) * (4.001 * (Real.sqrt N)⁻¹) := by ring
    refine h1.trans ?_
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right htm2 (by positivity)).trans_eq (by ring)
  exact ⟨hc2, hc3⟩

private lemma ibp2_series_le {f : ℕ → ℂ} {a C2 C3 S2 S3 : ℝ} (ha : 0 < a)
    (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3)
    (hs2 : Summable (fun j : ℕ => ((j : ℝ) + a) ^ (-(2 : ℝ))))
    (hsum2 : ∑' j : ℕ, ((j : ℝ) + a) ^ (-(2 : ℝ)) ≤ S2)
    (hs3 : Summable (fun j : ℕ => ((j : ℝ) + a) ^ (-(3 : ℝ))))
    (hsum3 : ∑' j : ℕ, ((j : ℝ) + a) ^ (-(3 : ℝ)) ≤ S3)
    (hf : ∀ j : ℕ, ‖f j‖ ≤ C2 / (2 * Real.pi * ((j : ℝ) + a)) ^ 2 +
        C3 / (2 * Real.pi * ((j : ℝ) + a)) ^ 3) :
    Summable (fun j : ℕ => ‖f j‖) ∧
      ∑' j : ℕ, ‖f j‖ ≤ C2 * S2 / (2 * Real.pi) ^ 2 + C3 * S3 / (2 * Real.pi) ^ 3 := by
  let g2 : ℕ → ℝ := fun j => (C2 / (2 * Real.pi) ^ 2) * ((j : ℝ) + a) ^ (-(2 : ℝ))
  let g3 : ℕ → ℝ := fun j => (C3 / (2 * Real.pi) ^ 3) * ((j : ℝ) + a) ^ (-(3 : ℝ))
  have hg2 : Summable g2 := hs2.mul_left _
  have hg3 : Summable g3 := hs3.mul_left _
  have hle : ∀ j : ℕ, ‖f j‖ ≤ g2 j + g3 j := fun j => by
    have hja : 0 < (j : ℝ) + a := by positivity
    refine (hf j).trans_eq ?_
    dsimp [g2, g3]
    rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hja.le, Real.rpow_natCast,
      show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hja.le, Real.rpow_natCast]
    field_simp
  have hs_f : Summable (fun j : ℕ => ‖f j‖) :=
    (hg2.add hg3).of_nonneg_of_le (fun _ => norm_nonneg _) hle
  refine ⟨hs_f, ?_⟩
  have htsum : ∑' j : ℕ, ‖f j‖ ≤ ∑' j : ℕ, (g2 j + g3 j) :=
    hs_f.tsum_le_tsum hle (hg2.add hg3)
  rw [hg2.tsum_add hg3, tsum_mul_left, tsum_mul_left] at htsum
  have hb2 : (C2 / (2 * Real.pi) ^ 2) * ∑' j : ℕ, ((j : ℝ) + a) ^ (-(2 : ℝ)) ≤
      C2 * S2 / (2 * Real.pi) ^ 2 := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum2 hC2) (by positivity)
  have hb3 : (C3 / (2 * Real.pi) ^ 3) * ∑' j : ℕ, ((j : ℝ) + a) ^ (-(3 : ℝ)) ≤
      C3 * S3 / (2 * Real.pi) ^ 3 := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum3 hC3) (by positivity)
  exact htsum.trans (add_le_add hb2 hb3)

private lemma ibp2_tails_bound {t : ℝ} (ht : 114 ≤ t) {N M : ℕ} (hN : 4 ≤ N)
    (hN_hi : (N : ℝ) ^ 2 ≤ t / (2 * Real.pi)) (hM_lo : t ^ 2 ≤ (M : ℝ)) (hNM : N + 2 ≤ M)
    {c_top a_pos C3 S2_pos S3_pos B_tot : ℝ} (hc_top : 0 ≤ c_top)
    (ha_pos : 0 < a_pos) (hC3_bound : 0 ≤ C3)
    (ht_hi : t ≤ 2 * Real.pi * ((N : ℝ) + c_top) ^ 2)
    (hC3_top : 2 * Real.pi * (1 + c_top / 4) ^ 2 * 4.001 ≤ C3)
    (htx_pos : ∀ x ∈ Set.Icc (N : ℝ) (M : ℝ),
      2 * Real.pi * a_pos ≤ 2 * Real.pi * ((N : ℝ) + 3) - t / x)
    (hs2_pos : Summable (fun j : ℕ => ((j : ℝ) + a_pos) ^ (-(2 : ℝ))))
    (hsum2_pos : ∑' j : ℕ, ((j : ℝ) + a_pos) ^ (-(2 : ℝ)) ≤ S2_pos)
    (hs3_pos : Summable (fun j : ℕ => ((j : ℝ) + a_pos) ^ (-(3 : ℝ))))
    (hsum3_pos : ∑' j : ℕ, ((j : ℝ) + a_pos) ^ (-(3 : ℝ)) ≤ S3_pos)
    (hnum : (475 / 100 : ℝ) * (7 / 4 + S2_pos) / (2 * 3.1415) ^ 2 +
        C3 * (5 / 4 + S3_pos) / (2 * 3.1415) ^ 3 ≤ B_tot) :
    Summable (fun j : ℕ => ‖oscMode t N M (-((j + 1 : ℕ) : ℤ))‖) ∧
      Summable (fun j : ℕ => ‖oscMode t N M ((N + 3 + j : ℕ) : ℤ)‖) ∧
      ∑' j : ℕ, ‖oscMode t N M (-((j + 1 : ℕ) : ℤ))‖ +
          ∑' j : ℕ, ‖oscMode t N M ((N + 3 + j : ℕ) : ℤ)‖ ≤
        B_tot / Real.sqrt (N : ℝ) := by
  have ht0 : 0 < t := by linarith
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨hc2, hc3⟩ := ibp2_coeffs_le ht hN hN_hi hM_lo hc_top ht_hi
  have hc3' : t * (4 * (N : ℝ) ^ (-(5 / 2 : ℝ)) + 3 * ((M : ℝ) - 1) ^ (-(5 / 2 : ℝ))) ≤
      C3 / Real.sqrt N :=
    hc3.trans (div_le_div_of_nonneg_right hC3_top (Real.sqrt_nonneg _))
  have hneg_pt : ∀ j : ℕ,
      ‖oscMode t N M (-((j + 1 : ℕ) : ℤ))‖ ≤
        ((475 / 100 : ℝ) / Real.sqrt N) / (2 * Real.pi * ((j : ℝ) + 1)) ^ 2 +
        (C3 / Real.sqrt N) / (2 * Real.pi * ((j : ℝ) + 1)) ^ 3 := fun j => by
    let D : ℝ := 2 * Real.pi * ((j : ℝ) + 1)
    have hD : 0 < D := by positivity
    have hφ : ∀ x ∈ Set.Icc (N : ℝ) (M : ℝ),
        D ≤ -(2 * Real.pi * ((-((j + 1 : ℕ) : ℤ) : ℝ)) - t / x) := fun x hx => by
      have htx : 0 ≤ t / x := div_nonneg ht0.le (lt_of_lt_of_le hN_pos hx.1).le
      dsimp [D]; push_cast; linarith
    have hibp := norm_oscMode_le_ibp2 ht0 hN1 hNM (k := -((j + 1 : ℕ) : ℤ)) hD
      (Or.inr (by simpa using hφ))
    exact hibp.trans (add_le_add (div_le_div_of_nonneg_right hc2 (by positivity))
      (div_le_div_of_nonneg_right hc3' (by positivity)))
  have hpos_pt : ∀ j : ℕ,
      ‖oscMode t N M ((N + 3 + j : ℕ) : ℤ)‖ ≤
        ((475 / 100 : ℝ) / Real.sqrt N) / (2 * Real.pi * ((j : ℝ) + a_pos)) ^ 2 +
        (C3 / Real.sqrt N) / (2 * Real.pi * ((j : ℝ) + a_pos)) ^ 3 := fun j => by
    let D : ℝ := 2 * Real.pi * ((j : ℝ) + a_pos)
    have hD : 0 < D := by positivity
    have hφ : ∀ x ∈ Set.Icc (N : ℝ) (M : ℝ),
        D ≤ 2 * Real.pi * (((N + 3 + j : ℕ) : ℤ) : ℝ) - t / x := fun x hx => by
      have hcast : (((N + 3 + j : ℕ) : ℤ) : ℝ) = (N : ℝ) + 3 + (j : ℝ) := by push_cast; ring
      rw [hcast]; dsimp [D]; linarith [htx_pos x hx]
    have hibp := norm_oscMode_le_ibp2 ht0 hN1 hNM (k := ((N + 3 + j : ℕ) : ℤ)) hD (Or.inl hφ)
    exact hibp.trans (add_le_add (div_le_div_of_nonneg_right hc2 (by positivity))
      (div_le_div_of_nonneg_right hc3' (by positivity)))
  obtain ⟨hs_neg, hsum_neg⟩ := ibp2_series_le (a := 1) (by norm_num) (by positivity) (by positivity)
    tsum_inv_sq_le.1 tsum_inv_sq_le.2 tsum_inv_cube_le.1 tsum_inv_cube_le.2 hneg_pt
  obtain ⟨hs_pos, hsum_pos⟩ := ibp2_series_le (a := a_pos) ha_pos (by positivity) (by positivity)
    hs2_pos hsum2_pos hs3_pos hsum3_pos hpos_pt
  refine ⟨hs_neg, hs_pos, ?_⟩
  have hpi_lo : (3.1415 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d4]
  have h2pi2 : (2 * (3.1415 : ℝ)) ^ 2 ≤ (2 * Real.pi) ^ 2 := by nlinarith
  have h2pi3 : (2 * (3.1415 : ℝ)) ^ 3 ≤ (2 * Real.pi) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hcomb :
      ((475 / 100 : ℝ) / Real.sqrt N) * (7 / 4) / (2 * Real.pi) ^ 2 +
        (C3 / Real.sqrt N) * (5 / 4) / (2 * Real.pi) ^ 3 +
      (((475 / 100 : ℝ) / Real.sqrt N) * S2_pos / (2 * Real.pi) ^ 2 +
        (C3 / Real.sqrt N) * S3_pos / (2 * Real.pi) ^ 3) ≤
      B_tot / Real.sqrt N := by
    have hrew :
        ((475 / 100 : ℝ) / Real.sqrt N) * (7 / 4) / (2 * Real.pi) ^ 2 +
          (C3 / Real.sqrt N) * (5 / 4) / (2 * Real.pi) ^ 3 +
        (((475 / 100 : ℝ) / Real.sqrt N) * S2_pos / (2 * Real.pi) ^ 2 +
          (C3 / Real.sqrt N) * S3_pos / (2 * Real.pi) ^ 3) =
        ((475 / 100 : ℝ) * (7 / 4 + S2_pos) / (2 * Real.pi) ^ 2 +
          C3 * (5 / 4 + S3_pos) / (2 * Real.pi) ^ 3) / Real.sqrt N := by ring
    rw [hrew]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have hS2_nn : 0 ≤ 7 / 4 + S2_pos := by
      have : 0 ≤ ∑' j : ℕ, ((j : ℝ) + a_pos) ^ (-(2 : ℝ)) :=
        tsum_nonneg fun _ => Real.rpow_nonneg (by positivity) _
      linarith
    have hS3_nn : 0 ≤ 5 / 4 + S3_pos := by
      have : 0 ≤ ∑' j : ℕ, ((j : ℝ) + a_pos) ^ (-(3 : ℝ)) :=
        tsum_nonneg fun _ => Real.rpow_nonneg (by positivity) _
      linarith
    have h475 : (0 : ℝ) ≤ 475 / 100 := by norm_num
    have hd2 := div_le_div_of_nonneg_left (mul_nonneg h475 hS2_nn) (by positivity) h2pi2
    have hd3 := div_le_div_of_nonneg_left (mul_nonneg hC3_bound hS3_nn) (by positivity) h2pi3
    linarith [hd2, hd3, hnum]
  linarith [hsum_neg, hsum_pos, hcomb]

/-- `2nd`-IBP tail sum (`k ≤ -1` and `k ≥ N + 3`) for Case A (`t ≤ 2π(N + 11/20)^2`). -/
lemma ibp2_tails_caseA_le {t : ℝ} (ht : 114 ≤ t) {N M : ℕ} (hN : 4 ≤ N)
    (hN_hi : (N : ℝ) ^ 2 ≤ t / (2 * Real.pi)) (hM_lo : t ^ 2 ≤ (M : ℝ)) (hNM : N + 2 ≤ M)
    (ht_hi : t ≤ 2 * Real.pi * ((N : ℝ) + 11 / 20) ^ 2) :
    Summable (fun j : ℕ => ‖oscMode t N M (-((j + 1 : ℕ) : ℤ))‖) ∧
      Summable (fun j : ℕ => ‖oscMode t N M ((N + 3 + j : ℕ) : ℤ)‖) ∧
      ∑' j : ℕ, ‖oscMode t N M (-((j + 1 : ℕ) : ℤ))‖ +
          ∑' j : ℕ, ‖oscMode t N M ((N + 3 + j : ℕ) : ℤ)‖ ≤
        (54 / 100 : ℝ) / Real.sqrt (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hpi_hi : Real.pi ≤ 3.1416 := by linarith [Real.pi_lt_d4]
  refine ibp2_tails_bound ht hN hN_hi hM_lo hNM (c_top := 11 / 20) (a_pos := 9 / 5) (C3 := 32.6)
    (S2_pos := 4 / 5) (S3_pos := 33 / 100) (B_tot := 54 / 100) (by norm_num) (by norm_num)
    (by norm_num) ht_hi (by nlinarith) (fun x hx => ?_)
    tsum_shift_four_fifths_sq_le.1 tsum_shift_four_fifths_sq_le.2
    tsum_shift_four_fifths_cube_le.1 tsum_shift_four_fifths_cube_le.2 (by norm_num)
  have htx : t / x ≤ 2 * Real.pi * ((N : ℝ) + 6 / 5) := by
    rw [div_le_iff₀ (lt_of_lt_of_le hN_pos hx.1)]
    have hsq : ((N : ℝ) + 11 / 20) ^ 2 ≤ ((N : ℝ) + 6 / 5) * x := by nlinarith [hx.1]
    nlinarith [Real.pi_pos]
  linarith

/-- `2nd`-IBP tail sum (`k ≤ -1` and `k ≥ N + 3`) for Case B (`t ≤ 2π(N + 1)^2`). -/
lemma ibp2_tails_caseB_le {t : ℝ} (ht : 114 ≤ t) {N M : ℕ} (hN : 4 ≤ N)
    (hN_hi : (N : ℝ) ^ 2 ≤ t / (2 * Real.pi)) (hM_lo : t ^ 2 ≤ (M : ℝ)) (hNM : N + 2 ≤ M)
    (ht_hi : t ≤ 2 * Real.pi * ((N : ℝ) + 1) ^ 2) :
    Summable (fun j : ℕ => ‖oscMode t N M (-((j + 1 : ℕ) : ℤ))‖) ∧
      Summable (fun j : ℕ => ‖oscMode t N M ((N + 3 + j : ℕ) : ℤ)‖) ∧
      ∑' j : ℕ, ‖oscMode t N M (-((j + 1 : ℕ) : ℤ))‖ +
          ∑' j : ℕ, ‖oscMode t N M ((N + 3 + j : ℕ) : ℤ)‖ ≤
        (118 / 100 : ℝ) / Real.sqrt (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hpi_hi : Real.pi ≤ 3.1416 := by linarith [Real.pi_lt_d4]
  refine ibp2_tails_bound ht hN hN_hi hM_lo hNM (c_top := 1) (a_pos := 3 / 4) (C3 := 39.4)
    (S2_pos := 268 / 100) (S3_pos := 273 / 100) (B_tot := 118 / 100) (by norm_num) (by norm_num)
    (by norm_num) ht_hi (by nlinarith) (fun x hx => ?_)
    tsum_shift_three_quarters_sq_le.1 tsum_shift_three_quarters_sq_le.2
    tsum_shift_three_quarters_cube_le.1 tsum_shift_three_quarters_cube_le.2 (by norm_num)
  have htx : t / x ≤ 2 * Real.pi * ((N : ℝ) + 9 / 4) := by
    rw [div_le_iff₀ (lt_of_lt_of_le hN_pos hx.1)]
    have hsq : ((N : ℝ) + 1) ^ 2 ≤ ((N : ℝ) + 9 / 4) * x := by nlinarith [hx.1]
    nlinarith [Real.pi_pos]
  linarith

end Hiary
