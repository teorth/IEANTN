/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenzhuo Zhao
-/
import Hiary.SmoothCutoff
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Elementary oscillatory IBP bounds for the Approximate Functional Equation

Proves the four core oscillatory integral bounds over `cutoffWindow N M`:
1. `mode_zero_em_cancel`: exact cancellation of `M^(1-s)/(s-1)` with `oscMode t N M 0`.
2. `norm_left_tail_le`: 1st-IBP monotone bound on `[ε, c]`, `c ≤ N + 1`, `2πkc < t`.
3. `norm_right_tail_le` & `norm_oscMode_right_part_le`: 1st-IBP monotone bounds for `t < 2πkc`.
4. `norm_oscMode_le_ibp2`: unified 2nd-IBP bound on `[N, M]` for `k ≤ -1` and `k ≥ N + 3`.
-/

open Complex Real MeasureTheory intervalIntegral

namespace Hiary

/-! ### Shared calculus, power-integral, and cutoff-weight helpers -/

private noncomputable def oscExp (t : ℝ) (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * x - t * Real.log x))

private lemma norm_oscExp (t : ℝ) (k : ℤ) (x : ℝ) : ‖oscExp t k x‖ = 1 := by
  dsimp [oscExp]
  rw [Complex.norm_exp]
  simp [Complex.mul_re, Real.exp_zero]

private lemma hasDerivAt_oscExp {t : ℝ} (k : ℤ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (oscExp t k)
      (Complex.I * ((2 * Real.pi * (k : ℝ) - t / x : ℝ) : ℂ) * oscExp t k x) x := by
  have h1 : HasDerivAt (fun y : ℝ => 2 * Real.pi * (k : ℝ) * y - t * Real.log y)
      (2 * Real.pi * (k : ℝ) - t / x) x := by
    have ha : HasDerivAt (fun y : ℝ => 2 * Real.pi * (k : ℝ) * y) (2 * Real.pi * (k : ℝ)) x := by
      simpa using (hasDerivAt_id' x).const_mul (2 * Real.pi * (k : ℝ))
    have hb : HasDerivAt (fun y : ℝ => t * Real.log y) (t / x) x := by
      simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hx.ne').const_mul t
    exact ha.sub hb
  have h2 := (h1.ofReal_comp.const_mul Complex.I).cexp
  refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · dsimp [oscExp]; push_cast; rfl
  · dsimp only [oscExp]; push_cast; ring

private lemma continuousOn_oscExp {t : ℝ} (k : ℤ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (oscExp t k) (Set.Icc a b) := fun _x hx =>
  (hasDerivAt_oscExp k (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt

private lemma oscIntegrand_eq_of_pos {t : ℝ} (k : ℤ) {x : ℝ} (hx : 0 < x) :
    ((x : ℂ) ^ (-(1 / 2 : ℂ))) * oscExp t k x =
      (((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) * oscExp t k x := by
  have hpow : (x : ℂ) ^ (-(1 / 2 : ℂ)) = ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num, Complex.ofReal_cpow hx.le]
  rw [hpow]

private lemma sqrt_div_self_eq_rpow {x : ℝ} (hx : 0 < x) :
    Real.sqrt x / x = x ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow]
  calc x ^ (1 / 2 : ℝ) / x
      = x ^ (1 / 2 : ℝ) / x ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = x ^ ((1 / 2 : ℝ) - 1) := (Real.rpow_sub hx _ _).symm
    _ = x ^ (-(1 / 2 : ℝ)) := by norm_num

private lemma integral_rpow_le_of_lt {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : 1 < p) :
    ∫ x in a..b, x ^ (-p) ≤ a ^ (1 - p) / (p - 1) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    rintro ⟨h1, _⟩
    linarith
  have hne : -p ≠ -1 := by linarith
  rw [integral_rpow (Or.inr ⟨hne, h0⟩)]
  have hpos : 0 < p - 1 := by linarith
  have hbn : 0 ≤ b ^ (-(p - 1)) := Real.rpow_nonneg (by linarith) _
  have h1 : (b ^ (-p + 1) - a ^ (-p + 1)) / (-p + 1) =
      (a ^ (-(p - 1)) - b ^ (-(p - 1))) / (p - 1) := by
    rw [show -p + 1 = -(p - 1) by ring, div_neg]
    ring
  rw [h1, show 1 - p = -(p - 1) by ring]
  exact div_le_div_of_nonneg_right (by linarith) hpos.le

private lemma integral_ramp_abs_mul_rpow_le {N M : ℕ} (hN : 1 ≤ N) (hNM : N + 2 ≤ M)
    {f : ℝ → ℝ} (hf : Continuous f)
    (hmid : ∀ x, (N : ℝ) + 1 ≤ x → x ≤ (M : ℝ) - 1 → f x = 0)
    {C : ℝ} (hL : ∫ x in (N : ℝ)..((N : ℝ) + 1), |f x| = C)
    (hR : ∫ x in ((M : ℝ) - 1)..(M : ℝ), |f x| = C) {q : ℝ} (hq : 0 ≤ q) :
    ∫ x in (N : ℝ)..(M : ℝ), |f x| * x ^ (-q) ≤
      C * ((N : ℝ) ^ (-q) + ((M : ℝ) - 1) ^ (-q)) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (N : ℝ) ≤ (N : ℝ) + 1 := by linarith
  have hNM1 : (N : ℝ) + 1 ≤ (M : ℝ) - 1 := by
    have : (N : ℝ) + 2 ≤ M := by exact_mod_cast hNM
    linarith
  have hM1 : (M : ℝ) - 1 ≤ M := by linarith
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by linarith
  have hcont : ContinuousOn (fun x : ℝ => |f x| * x ^ (-q)) (Set.Icc (N : ℝ) (M : ℝ)) :=
    hf.abs.continuousOn.mul fun x hx =>
      (Real.continuousAt_rpow_const x (-q)
        (Or.inl (lt_of_lt_of_le hN_pos hx.1).ne')).continuousWithinAt
  have hi : IntervalIntegrable (fun x : ℝ => |f x| * x ^ (-q)) volume N M :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).2 hcont.integrableOn_Icc
  have hi12 : IntervalIntegrable (fun x : ℝ => |f x| * x ^ (-q)) volume N ((M : ℝ) - 1) :=
    hi.mono_set (Set.uIcc_subset_uIcc_left
      (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hN1.trans hNM1, hM1⟩))
  have hi1 : IntervalIntegrable (fun x : ℝ => |f x| * x ^ (-q)) volume N ((N : ℝ) + 1) :=
    hi12.mono_set (Set.uIcc_subset_uIcc_left
      (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hN1, hNM1⟩))
  have hi2 : IntervalIntegrable (fun x : ℝ => |f x| * x ^ (-q)) volume
      ((N : ℝ) + 1) ((M : ℝ) - 1) :=
    hi12.mono_set (Set.uIcc_subset_uIcc_right
      (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hN1, hNM1⟩))
  have hi3 : IntervalIntegrable (fun x : ℝ => |f x| * x ^ (-q)) volume ((M : ℝ) - 1) M :=
    hi.mono_set (Set.uIcc_subset_uIcc_right
      (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hN1.trans hNM1, hM1⟩))
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals hi12 hi3
  have hmid0 : ∫ x in ((N : ℝ) + 1)..((M : ℝ) - 1), |f x| * x ^ (-q) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun x hx => ?_,
      intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le hNM1] at hx
    simp [hmid x hx.1 hx.2]
  have hleft : ∫ x in (N : ℝ)..((N : ℝ) + 1), |f x| * x ^ (-q) ≤ C * (N : ℝ) ^ (-q) := by
    have hle : ∫ x in (N : ℝ)..((N : ℝ) + 1), |f x| * x ^ (-q) ≤
        ∫ x in (N : ℝ)..((N : ℝ) + 1), |f x| * (N : ℝ) ^ (-q) :=
      intervalIntegral.integral_mono_on hN1 hi1
        ((hf.abs.mul continuous_const).intervalIntegrable _ _)
        fun x hx => mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hN_pos hx.1 (by linarith)) (abs_nonneg _)
    rw [intervalIntegral.integral_mul_const, hL] at hle
    exact hle
  have hright : ∫ x in ((M : ℝ) - 1)..(M : ℝ), |f x| * x ^ (-q) ≤
      C * ((M : ℝ) - 1) ^ (-q) := by
    have hle : ∫ x in ((M : ℝ) - 1)..(M : ℝ), |f x| * x ^ (-q) ≤
        ∫ x in ((M : ℝ) - 1)..(M : ℝ), |f x| * ((M : ℝ) - 1) ^ (-q) :=
      intervalIntegral.integral_mono_on hM1 hi3
        ((hf.abs.mul continuous_const).intervalIntegrable _ _)
        fun x hx => mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hM1_pos hx.1 (by linarith)) (abs_nonneg _)
    rw [intervalIntegral.integral_mul_const, hR] at hle
    exact hle
  linarith [hsp1, hsp2, hmid0]

private lemma integral_cutoffWindow_mul_rpow_le {N M : ℕ} (hN : 1 ≤ N) (hNM : N + 2 ≤ M)
    {q : ℝ} (hq : 1 < q) :
    ∫ x in (N : ℝ)..(M : ℝ), cutoffWindow N M x * x ^ (-q) ≤
      (N : ℝ) ^ (1 - q) / (q - 1) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNM_le : (N : ℝ) ≤ M := by exact_mod_cast (by omega : N ≤ M)
  have hc2 : ContinuousOn (fun x : ℝ => x ^ (-q)) (Set.Icc (N : ℝ) (M : ℝ)) := fun x hx =>
    (Real.continuousAt_rpow_const x (-q)
      (Or.inl (lt_of_lt_of_le hN_pos hx.1).ne')).continuousWithinAt
  have hi1 : IntervalIntegrable (fun x : ℝ => cutoffWindow N M x * x ^ (-q)) volume N M :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hNM_le).2
      (((continuous_cutoffWindow N M).continuousOn.mul hc2).integrableOn_Icc)
  have hi2 : IntervalIntegrable (fun x : ℝ => x ^ (-q)) volume N M :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hNM_le).2 hc2.integrableOn_Icc
  have hle : ∫ x in (N : ℝ)..(M : ℝ), cutoffWindow N M x * x ^ (-q) ≤
      ∫ x in (N : ℝ)..(M : ℝ), x ^ (-q) :=
    intervalIntegral.integral_mono_on hNM_le hi1 hi2 fun x hx =>
      mul_le_of_le_one_left (Real.rpow_nonneg (lt_of_lt_of_le hN_pos hx.1).le _)
        (cutoffWindow_le_one N M x)
  exact hle.trans (integral_rpow_le_of_lt hN_pos hNM_le hq)

/-! ### 1. Exact cancellation of mode `k = 0` with `M^(1 - s)/(s - 1)` -/

/-- Exact cancellation between `M^(-s) * (M / (s - 1))` and `oscMode t N M 0`. -/
theorem mode_zero_em_cancel {t : ℝ} (ht : 0 < t) {N M : ℕ} (hN : 1 ≤ N) (hNM : N + 2 ≤ M) :
    ‖((M : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)) *
        ((M : ℂ) / ((1 / 2 : ℂ) + (t : ℂ) * Complex.I - 1)) + oscMode t N M 0‖ ≤
      Real.sqrt ((N : ℝ) + 1) / t + 1 / (2 * Real.sqrt ((M : ℝ) - 1)) := by
  let s : ℂ := 1 / 2 + (t : ℂ) * Complex.I
  have hs1 : s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [s] at this; norm_num at this
  have h1ms : 1 - s ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [s] at this; norm_num at this
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (N : ℝ) ≤ (N : ℝ) + 1 := by linarith
  have hNM1 : (N : ℝ) + 1 ≤ (M : ℝ) - 1 := by
    have : (N : ℝ) + 2 ≤ M := by exact_mod_cast hNM
    linarith
  have hM1 : (M : ℝ) - 1 ≤ M := by linarith
  have hNM_le : (N : ℝ) ≤ M := by linarith
  have hM_pos : (0 : ℝ) < M := by linarith
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by linarith
  have hM0 : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
  have hosc0 : oscMode t N M 0 =
      ∫ x in (N : ℝ)..(M : ℝ), ((cutoffWindow N M x : ℝ) : ℂ) * ((x : ℂ) ^ (-s)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hNM_le] at hx
    have hx0 : 0 < x := lt_of_lt_of_le hN_pos hx.1
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    have hpow : (x : ℂ) ^ (-(1 / 2 : ℂ)) *
        Complex.exp (Complex.I * (2 * Real.pi * ((0 : ℤ) : ℝ) * x - t * Real.log x)) =
        (x : ℂ) ^ (-s) := by
      have hexp :
          Complex.exp (Complex.I * (2 * Real.pi * ((0 : ℤ) : ℝ) * x - t * Real.log x)) =
          (x : ℂ) ^ (-(t : ℂ) * Complex.I) := by
        rw [Complex.cpow_def_of_ne_zero hxc, ← Complex.ofReal_log hx0.le]
        congr 1; push_cast; ring
      rw [hexp, ← Complex.cpow_add _ _ hxc]
      congr 1; simp [s]; ring
    rw [mul_assoc, hpow]
  have hibp : oscMode t N M 0 =
      (s - 1)⁻¹ * ∫ x in (N : ℝ)..(M : ℝ),
        ((cutoffWindow' N M x : ℝ) : ℂ) * ((x : ℂ) ^ (1 - s)) := by
    rw [hosc0]
    have hu : ∀ x ∈ Set.Ioo (N : ℝ) (M : ℝ),
        HasDerivAt (fun y : ℝ => ((cutoffWindow N M y : ℝ) : ℂ))
          ((cutoffWindow' N M x : ℝ) : ℂ) x := fun x _ =>
      (hasDerivAt_cutoffWindow N M x).ofReal_comp
    have hv : ∀ x ∈ Set.Ioo (N : ℝ) (M : ℝ),
        HasDerivAt (fun y : ℝ => (y : ℂ) ^ (1 - s) / (1 - s)) ((x : ℂ) ^ (-s)) x := fun x hx => by
      have hx0 : 0 < x := lt_of_lt_of_le hN_pos hx.1.le
      refine ((hasDerivAt_ofReal_cpow_const hx0.ne' h1ms).div_const (1 - s)).congr_deriv ?_
      rw [show (1 - s - 1 : ℂ) = -s by ring, mul_div_cancel_left₀ _ h1ms]
    have hcw_cont : ContinuousOn (fun y : ℝ => ((cutoffWindow N M y : ℝ) : ℂ))
        (Set.Icc (N : ℝ) (M : ℝ)) :=
      (Complex.continuous_ofReal.comp (continuous_cutoffWindow N M)).continuousOn
    have hcu : ContinuousOn (fun y : ℝ => ((cutoffWindow' N M y : ℝ) : ℂ))
        (Set.Icc (N : ℝ) (M : ℝ)) :=
      (Complex.continuous_ofReal.comp (continuous_cutoffWindow' N M)).continuousOn
    have hcv : ContinuousOn (fun y : ℝ => (y : ℂ) ^ (1 - s) / (1 - s))
        (Set.Icc (N : ℝ) (M : ℝ)) := fun x hx =>
      ((hasDerivAt_ofReal_cpow_const (lt_of_lt_of_le hN_pos hx.1).ne' h1ms).div_const
        (1 - s)).continuousAt.continuousWithinAt
    have hcv' : ContinuousOn (fun y : ℝ => (y : ℂ) ^ (-s)) (Set.Icc (N : ℝ) (M : ℝ)) :=
      fun x hx => by
        have hs0 : -s ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this
        exact (hasDerivAt_ofReal_cpow_const
          (lt_of_lt_of_le hN_pos hx.1).ne' hs0).continuousAt.continuousWithinAt
    have heq := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (by rwa [Set.uIcc_of_le hNM_le]) (by rwa [Set.uIcc_of_le hNM_le])
      (fun x hx => hu x (by simpa [hNM_le] using hx))
      (fun x hx => hv x (by simpa [hNM_le] using hx))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hNM_le).2 hcu.integrableOn_Icc)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hNM_le).2 hcv'.integrableOn_Icc)
    rw [cutoffWindow_eq_zero_of_le le_rfl, cutoffWindow_eq_zero_of_ge le_rfl] at heq
    simp only [Complex.ofReal_zero, zero_mul, sub_self, zero_sub] at heq
    rw [heq, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hneg : -(1 - s)⁻¹ = (s - 1)⁻¹ := by
      rw [← inv_neg, show -(1 - s) = s - 1 by ring]
    rw [← hneg, div_eq_mul_inv]
    ring
  have hcw1_int : IntervalIntegrable
      (fun x : ℝ => ((cutoffWindow' N M x : ℝ) : ℂ) * ((x : ℂ) ^ (1 - s))) volume N M := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hNM_le).2 ?_
    refine ContinuousOn.integrableOn_Icc ?_
    refine (Complex.continuous_ofReal.comp (continuous_cutoffWindow' N M)).continuousOn.mul ?_
    intro x hx
    exact (hasDerivAt_ofReal_cpow_const
      (lt_of_lt_of_le hN_pos hx.1).ne' h1ms).continuousAt.continuousWithinAt
  have hsp12 := hcw1_int.mono_set (Set.uIcc_subset_uIcc_left
    (by rw [Set.uIcc_of_le hNM_le]; exact ⟨hN1.trans hNM1, hM1⟩))
  have hsp1 := hsp12.mono_set (Set.uIcc_subset_uIcc_left
    (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hN1, hNM1⟩))
  have hsp2 := hsp12.mono_set (Set.uIcc_subset_uIcc_right
    (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hN1, hNM1⟩))
  have hsp3 := hcw1_int.mono_set (Set.uIcc_subset_uIcc_right
    (by rw [Set.uIcc_of_le hNM_le]; exact ⟨hN1.trans hNM1, hM1⟩))
  have hmid0 : ∫ x in ((N : ℝ) + 1)..((M : ℝ) - 1),
      ((cutoffWindow' N M x : ℝ) : ℂ) * ((x : ℂ) ^ (1 - s)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun x hx => ?_,
      intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le hNM1] at hx
    simp [cutoffWindow'_eq_zero_mid hNM hx.1 hx.2]
  have hsplit_osc : ∫ x in (N : ℝ)..(M : ℝ),
      ((cutoffWindow' N M x : ℝ) : ℂ) * ((x : ℂ) ^ (1 - s)) =
      (∫ x in (N : ℝ)..((N : ℝ) + 1),
        ((cutoffWindow' N M x : ℝ) : ℂ) * ((x : ℂ) ^ (1 - s))) +
      (∫ x in ((M : ℝ) - 1)..(M : ℝ),
        ((cutoffWindow' N M x : ℝ) : ℂ) * ((x : ℂ) ^ (1 - s))) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hsp12 hsp3,
      ← intervalIntegral.integral_add_adjacent_intervals hsp1 hsp2, hmid0, add_zero]
  have hw'_right_int : ∫ x in ((M : ℝ) - 1)..(M : ℝ), ((cutoffWindow' N M x : ℝ) : ℂ) = -1 := by
    have hcongr : ∫ x in ((M : ℝ) - 1)..(M : ℝ), cutoffWindow' N M x =
        ∫ x in ((M : ℝ) - 1)..(M : ℝ), -smoothStep' (M - x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hM1] at hx
      exact cutoffWindow'_eq_right hNM hx.1
    rw [intervalIntegral.integral_ofReal, hcongr, intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_sub_left (fun u => smoothStep' u) (M : ℝ)]
    have : (M : ℝ) - ((M : ℝ) - 1) = 1 := by ring
    rw [this, sub_self, integral_smoothStep']
    norm_num
  have hM_term : ((M : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)) * ((M : ℂ) / (s - 1)) =
      (s - 1)⁻¹ * ∫ x in ((M : ℝ) - 1)..(M : ℝ),
        ((cutoffWindow' N M x : ℝ) : ℂ) * (-((M : ℂ) ^ (1 - s))) := by
    have hcp : (M : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (M : ℂ) = (M : ℂ) ^ (1 - s) := by
      rw [show 1 - s = (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) + 1 by simp [s]; ring,
        Complex.cpow_add _ _ hM0, Complex.cpow_one]
    rw [mul_div_assoc', hcp, intervalIntegral.integral_mul_const, hw'_right_int]
    ring
  have hcomb : ((M : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)) * ((M : ℂ) / (s - 1)) +
      oscMode t N M 0 =
      (s - 1)⁻¹ * (∫ x in (N : ℝ)..((N : ℝ) + 1),
        ((cutoffWindow' N M x : ℝ) : ℂ) * ((x : ℂ) ^ (1 - s))) +
      ∫ x in ((M : ℝ) - 1)..(M : ℝ),
        ((cutoffWindow' N M x : ℝ) : ℂ) * (∫ u in x..(M : ℝ), (u : ℂ) ^ (-s)) := by
    have hr1 : IntervalIntegrable
        (fun x : ℝ => ((cutoffWindow' N M x : ℝ) : ℂ) * (-((M : ℂ) ^ (1 - s))))
        volume ((M : ℝ) - 1) M :=
      ((Complex.continuous_ofReal.comp (continuous_cutoffWindow' N M)).mul
        continuous_const).intervalIntegrable _ _
    have hdiff : (∫ x in ((M : ℝ) - 1)..(M : ℝ),
          ((cutoffWindow' N M x : ℝ) : ℂ) * (-((M : ℂ) ^ (1 - s)))) +
        (∫ x in ((M : ℝ) - 1)..(M : ℝ),
          ((cutoffWindow' N M x : ℝ) : ℂ) * ((x : ℂ) ^ (1 - s))) =
        ∫ x in ((M : ℝ) - 1)..(M : ℝ),
          ((cutoffWindow' N M x : ℝ) : ℂ) * ((x : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) := by
      rw [← intervalIntegral.integral_add hr1 hsp3]
      refine intervalIntegral.integral_congr fun x _ => by ring
    have hftc : ∀ x ∈ Set.Icc ((M : ℝ) - 1) (M : ℝ),
        (s - 1)⁻¹ * ((x : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) =
          ∫ u in x..(M : ℝ), (u : ℂ) ^ (-s) := fun x hx => by
      have hd : ∀ u ∈ Set.uIcc x (M : ℝ),
          HasDerivAt (fun y : ℝ => (y : ℂ) ^ (1 - s)) ((1 - s) * (u : ℂ) ^ (-s)) u := fun u hu => by
        rw [Set.uIcc_of_le hx.2] at hu
        have hu0 : 0 < u := lt_of_lt_of_le hM1_pos (hx.1.trans hu.1)
        refine (hasDerivAt_ofReal_cpow_const hu0.ne' h1ms).congr_deriv ?_
        rw [show (1 - s - 1 : ℂ) = -s by ring]
      have hint_u : IntervalIntegrable (fun u : ℝ => (1 - s) * (u : ℂ) ^ (-s)) volume x M := by
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le hx.2).2 ?_
        refine ContinuousOn.integrableOn_Icc fun u hu => ?_
        have hu0 : 0 < u := lt_of_lt_of_le hM1_pos (hx.1.trans hu.1)
        have hs0 : -s ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this
        exact (continuousAt_const.mul
          (hasDerivAt_ofReal_cpow_const hu0.ne' hs0).continuousAt).continuousWithinAt
      have hev := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_u
      rw [intervalIntegral.integral_const_mul] at hev
      simp only [Complex.ofReal_natCast] at hev
      have hsub : (x : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s) =
          (s - 1) * ∫ u in x..(M : ℝ), (u : ℂ) ^ (-s) := by
        linear_combination hev
      rw [hsub, ← mul_assoc, inv_mul_cancel₀ hs1, one_mul]
    rw [hM_term, hibp, hsplit_osc]
    calc ((s - 1)⁻¹ * ∫ x in ((M : ℝ) - 1)..(M : ℝ),
            ((cutoffWindow' N M x : ℝ) : ℂ) * (-((M : ℂ) ^ (1 - s)))) +
          (s - 1)⁻¹ * ((∫ x in (N : ℝ)..((N : ℝ) + 1),
              ((cutoffWindow' N M x : ℝ) : ℂ) * ((x : ℂ) ^ (1 - s))) +
            (∫ x in ((M : ℝ) - 1)..(M : ℝ),
              ((cutoffWindow' N M x : ℝ) : ℂ) * ((x : ℂ) ^ (1 - s))))
        = (s - 1)⁻¹ * (∫ x in (N : ℝ)..((N : ℝ) + 1),
            ((cutoffWindow' N M x : ℝ) : ℂ) * ((x : ℂ) ^ (1 - s))) +
          (s - 1)⁻¹ * ((∫ x in ((M : ℝ) - 1)..(M : ℝ),
              ((cutoffWindow' N M x : ℝ) : ℂ) * (-((M : ℂ) ^ (1 - s)))) +
            (∫ x in ((M : ℝ) - 1)..(M : ℝ),
              ((cutoffWindow' N M x : ℝ) : ℂ) * ((x : ℂ) ^ (1 - s)))) := by ring
      _ = (s - 1)⁻¹ * (∫ x in (N : ℝ)..((N : ℝ) + 1),
            ((cutoffWindow' N M x : ℝ) : ℂ) * ((x : ℂ) ^ (1 - s))) +
          ∫ x in ((M : ℝ) - 1)..(M : ℝ),
            ((cutoffWindow' N M x : ℝ) : ℂ) *
              ((s - 1)⁻¹ * ((x : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s))) := by
          congr 1
          rw [hdiff, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun x _ => by ring
      _ = _ := by
          congr 1
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [Set.uIcc_of_le hM1] at hx
          rw [hftc x hx]
  have hleft_norm : ‖(s - 1)⁻¹ * ∫ x in (N : ℝ)..((N : ℝ) + 1),
      ((cutoffWindow' N M x : ℝ) : ℂ) * ((x : ℂ) ^ (1 - s))‖ ≤
      Real.sqrt ((N : ℝ) + 1) / t := by
    rw [norm_mul, norm_inv]
    have hs1_ge : t ≤ ‖s - 1‖ := by
      have him : (s - 1).im = t := by simp [s]
      calc t ≤ |t| := le_abs_self t
        _ = |(s - 1).im| := by rw [him]
        _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm (s - 1)
    have hinv_le : ‖s - 1‖⁻¹ ≤ t⁻¹ := inv_anti₀ ht hs1_ge
    have hint_le : ‖∫ x in (N : ℝ)..((N : ℝ) + 1),
        ((cutoffWindow' N M x : ℝ) : ℂ) * ((x : ℂ) ^ (1 - s))‖ ≤
        Real.sqrt ((N : ℝ) + 1) := by
      have hi_norm := intervalIntegral.norm_integral_le_integral_norm
        (μ := MeasureTheory.volume)
        (f := fun x : ℝ => ((cutoffWindow' N M x : ℝ) : ℂ) * ((x : ℂ) ^ (1 - s))) hN1
      have hmono : ∫ x in (N : ℝ)..((N : ℝ) + 1),
            ‖((cutoffWindow' N M x : ℝ) : ℂ) * ((x : ℂ) ^ (1 - s))‖ ≤
          ∫ x in (N : ℝ)..((N : ℝ) + 1), cutoffWindow' N M x * Real.sqrt ((N : ℝ) + 1) := by
        refine intervalIntegral.integral_mono_on hN1 hsp1.norm
          ((continuous_cutoffWindow' N M).mul continuous_const |>.intervalIntegrable _ _)
          fun x hx => ?_
        have hx0 : 0 < x := lt_of_lt_of_le hN_pos hx.1
        have hw'_eq : cutoffWindow' N M x = smoothStep' (x - N) := cutoffWindow'_eq_left hNM hx.2
        have hw'_nn : 0 ≤ cutoffWindow' N M x := by rw [hw'_eq]; exact smoothStep'_nonneg _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw'_nn,
          Complex.norm_cpow_eq_rpow_re_of_pos hx0,
          show (1 - s).re = 1 / 2 by simp [s]; norm_num, ← Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx.2) hw'_nn
      have hval : ∫ x in (N : ℝ)..((N : ℝ) + 1), cutoffWindow' N M x * Real.sqrt ((N : ℝ) + 1) =
          Real.sqrt ((N : ℝ) + 1) := by
        have hcongr : ∫ x in (N : ℝ)..((N : ℝ) + 1), cutoffWindow' N M x =
            ∫ x in (N : ℝ)..((N : ℝ) + 1), smoothStep' (x - N) := by
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [Set.uIcc_of_le hN1] at hx
          exact cutoffWindow'_eq_left hNM hx.2
        rw [intervalIntegral.integral_mul_const, hcongr,
          intervalIntegral.integral_comp_sub_right (fun u => smoothStep' u) (N : ℝ)]
        simp [integral_smoothStep']
      exact hi_norm.trans (hmono.trans_eq hval)
    calc ‖s - 1‖⁻¹ * ‖∫ x in (N : ℝ)..((N : ℝ) + 1),
          ((cutoffWindow' N M x : ℝ) : ℂ) * ((x : ℂ) ^ (1 - s))‖
        ≤ t⁻¹ * Real.sqrt ((N : ℝ) + 1) :=
          mul_le_mul hinv_le hint_le (norm_nonneg _) (inv_nonneg.mpr ht.le)
      _ = Real.sqrt ((N : ℝ) + 1) / t := by ring
  have hright_norm : ‖∫ x in ((M : ℝ) - 1)..(M : ℝ),
      ((cutoffWindow' N M x : ℝ) : ℂ) * (∫ u in x..(M : ℝ), (u : ℂ) ^ (-s))‖ ≤
      1 / (2 * Real.sqrt ((M : ℝ) - 1)) := by
    let G : ℝ → ℂ := fun x =>
      ((cutoffWindow' N M x : ℝ) : ℂ) * (∫ u in x..(M : ℝ), (u : ℂ) ^ (-s))
    have hcont_pow : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (-s))
        (Set.Icc ((M : ℝ) - 1) (M : ℝ)) := fun u hu => by
      have hu0 : 0 < u := lt_of_lt_of_le hM1_pos hu.1
      have hs0 : -s ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this
      exact (hasDerivAt_ofReal_cpow_const hu0.ne' hs0).continuousAt.continuousWithinAt
    have hprim : ContinuousOn (fun x : ℝ => ∫ u in x..(M : ℝ), (u : ℂ) ^ (-s))
        (Set.Icc ((M : ℝ) - 1) (M : ℝ)) := by
      have hiM : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s)) volume ((M : ℝ) - 1) M :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hM1).2 hcont_pow.integrableOn_Icc
      have heq_sub : ∀ x ∈ Set.Icc ((M : ℝ) - 1) (M : ℝ),
          (∫ u in x..(M : ℝ), (u : ℂ) ^ (-s)) =
            (∫ u in ((M : ℝ) - 1)..(M : ℝ), (u : ℂ) ^ (-s)) -
              (∫ u in ((M : ℝ) - 1)..x, (u : ℂ) ^ (-s)) := fun x hx => by
        have h1 : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s)) volume ((M : ℝ) - 1) x :=
          hiM.mono_set (Set.uIcc_subset_uIcc_left
            (by rw [Set.uIcc_of_le hM1]; exact ⟨hx.1, hx.2⟩))
        have h2 : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s)) volume x (M : ℝ) :=
          hiM.mono_set (Set.uIcc_subset_uIcc_right
            (by rw [Set.uIcc_of_le hM1]; exact ⟨hx.1, hx.2⟩))
        exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h1 h2)
      have hcont_int : ContinuousOn (fun x : ℝ => ∫ u in ((M : ℝ) - 1)..x, (u : ℂ) ^ (-s))
          (Set.Icc ((M : ℝ) - 1) (M : ℝ)) := by
        have hC := intervalIntegral.continuousOn_primitive_interval' hiM Set.left_mem_uIcc
        simpa [Set.uIcc_of_le hM1] using hC
      exact (continuousOn_const.sub hcont_int).congr fun x hx => heq_sub x hx
    have hiG : IntervalIntegrable G volume ((M : ℝ) - 1) M :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hM1).2
        (((Complex.continuous_ofReal.comp (continuous_cutoffWindow' N M)).continuousOn.mul
          hprim).integrableOn_Icc)
    have hint_norm := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume)
      (f := G) hM1
    have hmono : ∫ x in ((M : ℝ) - 1)..(M : ℝ), ‖G x‖ ≤
        ∫ x in ((M : ℝ) - 1)..(M : ℝ),
          smoothStep' (M - x) * (M - x) / Real.sqrt ((M : ℝ) - 1) := by
      have hiR : IntervalIntegrable
          (fun x : ℝ => smoothStep' (M - x) * (M - x) / Real.sqrt ((M : ℝ) - 1))
          volume ((M : ℝ) - 1) M :=
        (((continuous_smoothStep'.comp (continuous_const.sub continuous_id)).mul
          (continuous_const.sub continuous_id)).div_const _).intervalIntegrable _ _
      refine intervalIntegral.integral_mono_on hM1 hiG.norm hiR fun x hx => ?_
      dsimp [G]
      rw [norm_mul, Complex.norm_real, cutoffWindow'_eq_right hNM hx.1, norm_neg,
        Real.norm_of_nonneg (smoothStep'_nonneg _)]
      have hinner : ‖∫ u in x..(M : ℝ), (u : ℂ) ^ (-s)‖ ≤
          (M - x) / Real.sqrt ((M : ℝ) - 1) := by
        have hiu : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s)) volume x M :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hx.2).2
            (hcont_pow.mono (Set.Icc_subset_Icc_left hx.1)).integrableOn_Icc
        have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume)
          (f := fun u : ℝ => (u : ℂ) ^ (-s)) hx.2
        have h2 : ∫ u in x..(M : ℝ), ‖(u : ℂ) ^ (-s)‖ ≤
            ∫ _ in x..(M : ℝ), ((M : ℝ) - 1) ^ (-(1 / 2 : ℝ)) := by
          refine intervalIntegral.integral_mono_on hx.2 hiu.norm
            (continuous_const.intervalIntegrable _ _) fun u hu => ?_
          have hu0 : 0 < u := lt_of_lt_of_le hM1_pos (hx.1.trans hu.1)
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0, show (-s).re = -(1 / 2 : ℝ) by simp [s]]
          exact Real.rpow_le_rpow_of_nonpos hM1_pos (hx.1.trans hu.1) (by norm_num)
        rw [intervalIntegral.integral_const, smul_eq_mul,
          Real.rpow_neg hM1_pos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv] at h2
        exact h1.trans h2
      calc smoothStep' (M - x) * ‖∫ u in x..(M : ℝ), (u : ℂ) ^ (-s)‖
          ≤ smoothStep' (M - x) * ((M - x) / Real.sqrt ((M : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hinner (smoothStep'_nonneg _)
        _ = smoothStep' (M - x) * (M - x) / Real.sqrt ((M : ℝ) - 1) := by ring
    have hval : ∫ x in ((M : ℝ) - 1)..(M : ℝ),
          smoothStep' (M - x) * (M - x) / Real.sqrt ((M : ℝ) - 1) =
        1 / (2 * Real.sqrt ((M : ℝ) - 1)) := by
      rw [intervalIntegral.integral_div,
        intervalIntegral.integral_comp_sub_left (fun u => smoothStep' u * u) (M : ℝ),
        show (M : ℝ) - ((M : ℝ) - 1) = 1 by ring, sub_self, integral_smoothStep'_mul_self]
      ring
    exact hint_norm.trans (hmono.trans_eq hval)
  rw [hcomb]
  exact (norm_add_le _ _).trans (add_le_add hleft_norm hright_norm)

/-! ### 2. Shared 1st-IBP identity and tail bounds (`norm_left_tail_le`, `norm_right_tail_le`) -/

private lemma ibp1_norm_le {t : ℝ} {k : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    (hden : ∀ x ∈ Set.Icc a b, 0 < sgn * (t - 2 * Real.pi * k * x))
    {g g' : ℝ → ℝ} (hg : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x)
    (hg' : ContinuousOn g' (Set.Icc a b)) :
    let h : ℝ → ℝ := fun x => Real.sqrt x / (sgn * (t - 2 * Real.pi * k * x))
    let h' : ℝ → ℝ := fun x =>
      sgn * (t + 2 * Real.pi * k * x) /
        (2 * Real.sqrt x * (sgn * (t - 2 * Real.pi * k * x)) ^ 2)
    ‖∫ x in a..b, ((g x : ℝ) : ℂ) * ((x : ℂ) ^ (-(1 / 2 : ℂ))) * oscExp t (k : ℤ) x‖ ≤
      |g b * h b| + |g a * h a| + ∫ x in a..b, |g' x * h x + g x * h' x| := by
  intro h h'
  let u : ℝ → ℝ := fun x => g x * h x
  let u' : ℝ → ℝ := fun x => g' x * h x + g x * h' x
  have hsq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hh' : ∀ x ∈ Set.Icc a b, HasDerivAt h (h' x) x := fun x hx => by
    have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
    have hd1 := Real.hasDerivAt_sqrt hx0.ne'
    have hd2 : HasDerivAt (fun y : ℝ => sgn * (t - 2 * Real.pi * k * y))
        (-(sgn * (2 * Real.pi * k))) x := by
      have d0 := ((hasDerivAt_id' x).const_mul (2 * Real.pi * (k : ℝ))).const_sub t
      exact (d0.const_mul sgn).congr_deriv (by ring)
    have hne := (hden x hx).ne'
    refine (hd1.div hd2 hne).congr_deriv ?_
    dsimp [h']
    field_simp [hne, (Real.sqrt_pos.mpr hx0).ne']
    rw [Real.sq_sqrt hx0.le]
    ring
  have hu : ∀ x ∈ Set.Icc a b, HasDerivAt u (u' x) x := fun x hx =>
    (hg x hx).mul (hh' x hx)
  have hu'_cont : ContinuousOn u' (Set.Icc a b) := by
    have hg_cont : ContinuousOn g (Set.Icc a b) := fun x hx =>
      (hg x hx).continuousAt.continuousWithinAt
    have hh_cont : ContinuousOn h (Set.Icc a b) := fun x hx =>
      (hh' x hx).continuousAt.continuousWithinAt
    have hh'_cont : ContinuousOn h' (Set.Icc a b) := fun x hx => by
      have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
      have hne : 2 * Real.sqrt x * (sgn * (t - 2 * Real.pi * k * x)) ^ 2 ≠ 0 := by
        have := (hden x hx).ne'
        have := (Real.sqrt_pos.mpr hx0).ne'
        positivity
      exact ((continuousAt_const.mul (continuousAt_const.add
        (continuousAt_const.mul continuousAt_id))).div
        ((continuousAt_const.mul Real.continuous_sqrt.continuousAt).mul
          ((continuousAt_const.mul (continuousAt_const.sub
            (continuousAt_const.mul continuousAt_id))).pow 2)) hne).continuousWithinAt
    exact (hg'.mul hh_cont).add (hg_cont.mul hh'_cont)
  let F : ℝ → ℂ := fun x => (sgn : ℂ) * Complex.I * ((u x : ℝ) : ℂ) * oscExp t (k : ℤ) x
  let G : ℝ → ℂ := fun x =>
    ((g x : ℝ) : ℂ) * ((x : ℂ) ^ (-(1 / 2 : ℂ))) * oscExp t (k : ℤ) x
  have hF : ∀ x ∈ Set.Icc a b, HasDerivAt F
      ((sgn : ℂ) * Complex.I * ((u' x : ℝ) : ℂ) * oscExp t (k : ℤ) x + G x) x := fun x hx => by
    have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
    have hd1 : HasDerivAt (fun y : ℝ => (sgn : ℂ) * Complex.I * ((u y : ℝ) : ℂ))
        ((sgn : ℂ) * Complex.I * ((u' x : ℝ) : ℂ)) x :=
      ((hu x hx).ofReal_comp).const_mul ((sgn : ℂ) * Complex.I)
    refine (hd1.mul (hasDerivAt_oscExp (t := t) (k : ℤ) hx0)).congr_deriv ?_
    have hphi : (sgn : ℂ) * Complex.I * ((u x : ℝ) : ℂ) *
        (Complex.I * ((2 * Real.pi * ((k : ℤ) : ℝ) - t / x : ℝ) : ℂ) * oscExp t (k : ℤ) x) =
        G x := by
      have hne := (hden x hx).ne'
      have hreal : -sgn * u x * (2 * Real.pi * (k : ℝ) - t / x) = g x * x ^ (-(1 / 2 : ℝ)) := by
        dsimp [u, h]
        rw [← sqrt_div_self_eq_rpow hx0]
        have h1 : 2 * Real.pi * (k : ℝ) - t / x =
            -(t - 2 * Real.pi * (k : ℝ) * x) / x := by
          field_simp [hx0.ne']; ring
        rw [h1]
        calc -sgn * (g x * (Real.sqrt x / (sgn * (t - 2 * Real.pi * (k : ℝ) * x)))) *
              (-(t - 2 * Real.pi * (k : ℝ) * x) / x)
            = g x * (Real.sqrt x / x) *
                ((sgn * (t - 2 * Real.pi * (k : ℝ) * x)) /
                  (sgn * (t - 2 * Real.pi * (k : ℝ) * x))) := by ring
          _ = g x * (Real.sqrt x / x) := by rw [div_self hne, mul_one]
      have hphi_re : (sgn : ℂ) * Complex.I * ((u x : ℝ) : ℂ) *
          (Complex.I * ((2 * Real.pi * ((k : ℤ) : ℝ) - t / x : ℝ) : ℂ)) =
          (((-sgn * u x * (2 * Real.pi * (k : ℝ) - t / x) : ℝ) : ℂ)) := by
        push_cast
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (sgn : ℂ) * (u x : ℂ) *
          ((2 * Real.pi * (k : ℂ) - (t : ℂ) / (x : ℂ)) * hI2)
      dsimp [G]
      rw [mul_assoc ((g x : ℝ) : ℂ), oscIntegrand_eq_of_pos (k : ℤ) hx0,
        ← mul_assoc, hphi_re, hreal, Complex.ofReal_mul]
      ring
    rw [hphi]
  have hG_cont : ContinuousOn G (Set.Icc a b) := fun x hx => by
    have hs : -(1 / 2 : ℂ) ≠ 0 := by norm_num
    have h1 : ContinuousWithinAt (fun y : ℝ => ((g y : ℝ) : ℂ)) (Set.Icc a b) x :=
      (Complex.continuous_ofReal.continuousAt.comp (hg x hx).continuousAt).continuousWithinAt
    have h2 : ContinuousWithinAt (fun y : ℝ => (y : ℂ) ^ (-(1 / 2 : ℂ))) (Set.Icc a b) x :=
      (hasDerivAt_ofReal_cpow_const
        (lt_of_lt_of_le ha hx.1).ne' hs).continuousAt.continuousWithinAt
    exact (h1.mul h2).mul (continuousOn_oscExp (k : ℤ) ha x hx)
  have hIu'_cont : ContinuousOn
      (fun x : ℝ => (sgn : ℂ) * Complex.I * ((u' x : ℝ) : ℂ) * oscExp t (k : ℤ) x)
      (Set.Icc a b) := fun x hx =>
    ((continuousWithinAt_const.mul
      (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
        (hu'_cont x hx))).mul (continuousOn_oscExp (k : ℤ) ha x hx))
  have hi_tot : IntervalIntegrable
      (fun x : ℝ => (sgn : ℂ) * Complex.I * ((u' x : ℝ) : ℂ) * oscExp t (k : ℤ) x + G x)
      volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 ((hIu'_cont.add hG_cont).integrableOn_Icc)
  have hi_Iu' : IntervalIntegrable
      (fun x : ℝ => (sgn : ℂ) * Complex.I * ((u' x : ℝ) : ℂ) * oscExp t (k : ℤ) x)
      volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hIu'_cont.integrableOn_Icc
  have hi_G : IntervalIntegrable G volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hG_cont.integrableOn_Icc
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hF x (by rwa [Set.uIcc_of_le hab] at hx)) hi_tot
  rw [intervalIntegral.integral_add hi_Iu' hi_G] at hftc
  have hG_eq : ∫ x in a..b, G x = F b - F a -
      ∫ x in a..b, (sgn : ℂ) * Complex.I * ((u' x : ℝ) : ℂ) * oscExp t (k : ℤ) x :=
    eq_sub_of_add_eq' hftc
  rw [show (∫ x in a..b, ((g x : ℝ) : ℂ) * ((x : ℂ) ^ (-(1 / 2 : ℂ))) * oscExp t (k : ℤ) x) =
      ∫ x in a..b, G x from rfl, hG_eq]
  have hsgn_norm : ‖(sgn : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    rcases hsgn with rfl | rfl <;> norm_num
  have h1 : ‖F b - F a -
        ∫ x in a..b, (sgn : ℂ) * Complex.I * ((u' x : ℝ) : ℂ) * oscExp t (k : ℤ) x‖ ≤
      ‖F b‖ + ‖F a‖ +
        ‖∫ x in a..b, (sgn : ℂ) * Complex.I * ((u' x : ℝ) : ℂ) * oscExp t (k : ℤ) x‖ := by
    calc ‖F b - F a - _‖ ≤ ‖F b - F a‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ (‖F b‖ + ‖F a‖) + ‖_‖ := add_le_add (norm_sub_le _ _) le_rfl
  have hFb : ‖F b‖ = |u b| := by
    dsimp [F]
    rw [norm_mul, norm_mul, norm_mul, hsgn_norm, Complex.norm_I, one_mul, one_mul,
      Complex.norm_real, Real.norm_eq_abs, norm_oscExp, mul_one]
  have hFa : ‖F a‖ = |u a| := by
    dsimp [F]
    rw [norm_mul, norm_mul, norm_mul, hsgn_norm, Complex.norm_I, one_mul, one_mul,
      Complex.norm_real, Real.norm_eq_abs, norm_oscExp, mul_one]
  have hint : ‖∫ x in a..b, (sgn : ℂ) * Complex.I * ((u' x : ℝ) : ℂ) * oscExp t (k : ℤ) x‖ ≤
      ∫ x in a..b, |u' x| := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans_eq
      (intervalIntegral.integral_congr fun x _ => ?_)
    rw [norm_mul, norm_mul, norm_mul, hsgn_norm, Complex.norm_I, one_mul, one_mul,
      Complex.norm_real, Real.norm_eq_abs, norm_oscExp, mul_one]
  linarith [h1, hFb, hFa, hint]

/-- First-IBP bound on `[ε, c]` (`c ≤ N + 1`, `2πkc < t`) for `(1 - w(x)) x^(-1/2) e^{iφ_k}`. -/
theorem norm_left_tail_le {t : ℝ} (ht : 0 < t) {N M : ℕ} (_hN : 1 ≤ N) (hNM : N + 2 ≤ M)
    {k : ℕ} {ε c : ℝ} (hε0 : 0 < ε) (hεN : ε ≤ N) (hεc : ε ≤ c) (hc : c ≤ (N : ℝ) + 1)
    (hφ : 2 * Real.pi * k * c < t) :
    ‖∫ x in ε..c, ((1 - cutoffWindow N M x : ℝ) : ℂ) * ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
        Complex.exp (Complex.I * (2 * Real.pi * k * x - t * Real.log x))‖ ≤
      2 * Real.sqrt c / (t - 2 * Real.pi * k * c) := by
  let g : ℝ → ℝ := fun x => 1 - cutoffWindow N M x
  let g' : ℝ → ℝ := fun x => -cutoffWindow' N M x
  have hden : ∀ x ∈ Set.Icc ε c, 0 < (1 : ℝ) * (t - 2 * Real.pi * k * x) := fun x hx => by
    have hk_nn : 0 ≤ 2 * Real.pi * (k : ℝ) := by positivity
    rw [one_mul]; nlinarith [hx.2, hφ]
  have hg : ∀ x ∈ Set.Icc ε c, HasDerivAt g (g' x) x := fun x _ => by
    simpa [g, g'] using (hasDerivAt_cutoffWindow N M x).const_sub 1
  have hg' : ContinuousOn g' (Set.Icc ε c) :=
    (continuous_cutoffWindow' N M).neg.continuousOn
  have hibp := ibp1_norm_le (t := t) (k := k) hε0 hεc 1 (Or.inl rfl) hden hg hg'
  simp only [one_mul] at hibp
  let h : ℝ → ℝ := fun x => Real.sqrt x / (t - 2 * Real.pi * k * x)
  let h' : ℝ → ℝ := fun x =>
    (t + 2 * Real.pi * k * x) / (2 * Real.sqrt x * (t - 2 * Real.pi * k * x) ^ 2)
  let u : ℝ → ℝ := fun x => g x * h x
  let u' : ℝ → ℝ := fun x => g' x * h x + g x * h' x
  have hden' : ∀ x ∈ Set.Icc ε c, 0 < t - 2 * Real.pi * k * x := fun x hx => by
    simpa using hden x hx
  have h_nn : ∀ x ∈ Set.Icc ε c, 0 ≤ h x := fun x hx =>
    div_nonneg (Real.sqrt_nonneg x) (hden' x hx).le
  have hh' : ∀ x ∈ Set.Icc ε c, HasDerivAt h (h' x) x := fun x hx => by
    have hx0 : 0 < x := lt_of_lt_of_le hε0 hx.1
    have hd1 := Real.hasDerivAt_sqrt hx0.ne'
    have hd2 : HasDerivAt (fun y : ℝ => t - 2 * Real.pi * k * y) (-(2 * Real.pi * k)) x := by
      simpa using ((hasDerivAt_id' x).const_mul (2 * Real.pi * (k : ℝ))).const_sub t
    have hne := (hden' x hx).ne'
    refine (hd1.div hd2 hne).congr_deriv ?_
    dsimp [h']
    field_simp [hne, (Real.sqrt_pos.mpr hx0).ne']
    rw [Real.sq_sqrt hx0.le]
    ring
  have hh'_cont : ContinuousOn h' (Set.Icc ε c) := fun x hx => by
    have hx0 : 0 < x := lt_of_lt_of_le hε0 hx.1
    have hne : 2 * Real.sqrt x * (t - 2 * Real.pi * k * x) ^ 2 ≠ 0 := by
      have := (hden' x hx).ne'; have := (Real.sqrt_pos.mpr hx0).ne'; positivity
    exact ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div
      ((continuousAt_const.mul Real.continuous_sqrt.continuousAt).mul
        ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).pow 2))
      hne).continuousWithinAt
  have hg_cont : ContinuousOn g (Set.Icc ε c) := fun x hx =>
    (hg x hx).continuousAt.continuousWithinAt
  have hh_cont : ContinuousOn h (Set.Icc ε c) := fun x hx =>
    (hh' x hx).continuousAt.continuousWithinAt
  have hu'_cont : ContinuousOn u' (Set.Icc ε c) :=
    (hg'.mul hh_cont).add (hg_cont.mul hh'_cont)
  have huc_abs : |u c| = u c :=
    abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (cutoffWindow_le_one N M c)) (h_nn c ⟨hεc, le_rfl⟩))
  have huε_abs : |u ε| = u ε :=
    abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (cutoffWindow_le_one N M ε)) (h_nn ε ⟨le_rfl, hεc⟩))
  have huε_eq : u ε = h ε := by
    dsimp [u, g]; rw [cutoffWindow_eq_zero_of_le hεN, sub_zero, one_mul]
  have hint_u' : ∫ x in ε..c, |u' x| ≤ -(u c - u ε) + 2 * (h c - h ε) := by
    have hi_u' : IntervalIntegrable u' volume ε c :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hεc).2 hu'_cont.integrableOn_Icc
    have hi_h' : IntervalIntegrable h' volume ε c :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hεc).2 hh'_cont.integrableOn_Icc
    have hmono : ∫ x in ε..c, |u' x| ≤ ∫ x in ε..c, (-u' x + 2 * h' x) := by
      refine intervalIntegral.integral_mono_on hεc hi_u'.abs (hi_u'.neg.add (hi_h'.const_mul 2))
        fun x hx => ?_
      have h1w : 0 ≤ g x := sub_nonneg.mpr (cutoffWindow_le_one N M x)
      have hw' : 0 ≤ -g' x := by
        dsimp [g']; rw [neg_neg, cutoffWindow'_eq_left hNM (hx.2.trans hc)]
        exact smoothStep'_nonneg _
      have hh'p : 0 ≤ h' x := by
        have hx0 : 0 < x := lt_of_lt_of_le hε0 hx.1
        dsimp [h']; positivity
      have ha : 0 ≤ g x * h' x := mul_nonneg h1w hh'p
      have hb : 0 ≤ (-g' x) * h x := mul_nonneg hw' (h_nn x hx)
      have h2a : g x * h' x ≤ h' x :=
        mul_le_of_le_one_left hh'p (by linarith [cutoffWindow_nonneg N M x])
      dsimp [u']; rw [abs_le]; constructor <;> linarith
    have hftc_u := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => (hg x (by rwa [Set.uIcc_of_le hεc] at hx)).mul
        (hh' x (by rwa [Set.uIcc_of_le hεc] at hx))) hi_u'
    have hftc_h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hh' x (by rwa [Set.uIcc_of_le hεc] at hx)) hi_h'
    have hadd := intervalIntegral.integral_add hi_u'.neg (hi_h'.const_mul 2)
    simp only [Pi.neg_apply] at hadd
    rw [hadd, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      hftc_u, hftc_h] at hmono
    exact hmono
  have hGe : (∫ x in ε..c, ((g x : ℝ) : ℂ) * ((x : ℂ) ^ (-(1 / 2 : ℂ))) * oscExp t (k : ℤ) x) =
      ∫ x in ε..c, ((1 - cutoffWindow N M x : ℝ) : ℂ) * ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
        Complex.exp (Complex.I * (2 * Real.pi * k * x - t * Real.log x)) := by
    refine intervalIntegral.integral_congr fun x _ => ?_; dsimp [g, oscExp]; simp
  rw [← hGe, mul_div_assoc]
  dsimp only [u, u', h, h'] at hibp huc_abs huε_abs huε_eq hint_u'
  exact hibp.trans (by linarith [huc_abs, huε_abs, huε_eq, hint_u'])

/-! ### 3. Right tail and right part 1st-IBP bounds (`t < 2πkc`) -/

/-- First-IBP bound on `[M - 1, L]` (`M ≤ L`, `t < 2πk(M - 1)`) for `(1 - w) x^(-1/2) e^{iφ_k}`. -/
theorem norm_right_tail_le {t : ℝ} (ht : 0 < t) {N M : ℕ} (hN : 1 ≤ N) (hNM : N + 2 ≤ M)
    {k : ℕ} (hφ : t < 2 * Real.pi * k * ((M : ℝ) - 1)) {L : ℝ} (hML : (M : ℝ) ≤ L) :
    ‖∫ x in ((M : ℝ) - 1)..L, ((1 - cutoffWindow N M x : ℝ) : ℂ) * ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
        Complex.exp (Complex.I * (2 * Real.pi * k * x - t * Real.log x))‖ ≤
      2 * Real.sqrt ((M : ℝ) - 1) / (2 * Real.pi * k * ((M : ℝ) - 1) - t) := by
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h2 : (N : ℝ) + 2 ≤ M := by exact_mod_cast hNM
    linarith
  have hM1L : (M : ℝ) - 1 ≤ L := by linarith
  let g : ℝ → ℝ := fun x => 1 - cutoffWindow N M x
  let g' : ℝ → ℝ := fun x => -cutoffWindow' N M x
  have hden : ∀ x ∈ Set.Icc ((M : ℝ) - 1) L, 0 < (-1 : ℝ) * (t - 2 * Real.pi * k * x) :=
    fun x hx => by
      have hk_nn : 0 ≤ 2 * Real.pi * (k : ℝ) := by positivity
      nlinarith [hx.1, hφ]
  have hg : ∀ x ∈ Set.Icc ((M : ℝ) - 1) L, HasDerivAt g (g' x) x := fun x _ => by
    simpa [g, g'] using (hasDerivAt_cutoffWindow N M x).const_sub 1
  have hg' : ContinuousOn g' (Set.Icc ((M : ℝ) - 1) L) :=
    (continuous_cutoffWindow' N M).neg.continuousOn
  have hibp := ibp1_norm_le (t := t) (k := k) hM1_pos hM1L (-1) (Or.inr rfl) hden hg hg'
  let h : ℝ → ℝ := fun x => Real.sqrt x / (2 * Real.pi * k * x - t)
  let h' : ℝ → ℝ := fun x =>
    -(2 * Real.pi * k * x + t) / (2 * Real.sqrt x * (2 * Real.pi * k * x - t) ^ 2)
  let u : ℝ → ℝ := fun x => g x * h x
  let u' : ℝ → ℝ := fun x => g' x * h x + g x * h' x
  have hh_eq : ∀ x, Real.sqrt x / ((-1 : ℝ) * (t - 2 * Real.pi * k * x)) = h x := fun x => by
    dsimp [h]; ring_nf
  have hh'_eq : ∀ x, (-1 : ℝ) * (t + 2 * Real.pi * k * x) /
      (2 * Real.sqrt x * ((-1 : ℝ) * (t - 2 * Real.pi * k * x)) ^ 2) = h' x := fun x => by
    dsimp [h']; ring_nf
  simp_rw [hh_eq, hh'_eq] at hibp
  have hden' : ∀ x ∈ Set.Icc ((M : ℝ) - 1) L, 0 < 2 * Real.pi * k * x - t := fun x hx => by
    linarith [hden x hx]
  have h_nn : ∀ x ∈ Set.Icc ((M : ℝ) - 1) L, 0 ≤ h x := fun x hx =>
    div_nonneg (Real.sqrt_nonneg x) (hden' x hx).le
  have hh' : ∀ x ∈ Set.Icc ((M : ℝ) - 1) L, HasDerivAt h (h' x) x := fun x hx => by
    have hx0 : 0 < x := lt_of_lt_of_le hM1_pos hx.1
    have hd1 := Real.hasDerivAt_sqrt hx0.ne'
    have hd2 : HasDerivAt (fun y : ℝ => 2 * Real.pi * k * y - t) (2 * Real.pi * k) x := by
      simpa using ((hasDerivAt_id' x).const_mul (2 * Real.pi * (k : ℝ))).sub_const t
    have hne := (hden' x hx).ne'
    refine (hd1.div hd2 hne).congr_deriv ?_
    dsimp [h']; field_simp [hne, (Real.sqrt_pos.mpr hx0).ne']
    rw [Real.sq_sqrt hx0.le]; ring
  have hh'_cont : ContinuousOn h' (Set.Icc ((M : ℝ) - 1) L) := fun x hx => by
    have hx0 : 0 < x := lt_of_lt_of_le hM1_pos hx.1
    have hne : 2 * Real.sqrt x * (2 * Real.pi * k * x - t) ^ 2 ≠ 0 := by
      have := (hden' x hx).ne'; have := (Real.sqrt_pos.mpr hx0).ne'; positivity
    exact ((((continuousAt_const.mul continuousAt_id).add continuousAt_const).neg).div
      ((continuousAt_const.mul Real.continuous_sqrt.continuousAt).mul
        (((continuousAt_const.mul continuousAt_id).sub continuousAt_const).pow 2))
      hne).continuousWithinAt
  have hg_cont : ContinuousOn g (Set.Icc ((M : ℝ) - 1) L) := fun x hx =>
    (hg x hx).continuousAt.continuousWithinAt
  have hh_cont : ContinuousOn h (Set.Icc ((M : ℝ) - 1) L) := fun x hx =>
    (hh' x hx).continuousAt.continuousWithinAt
  have hu'_cont : ContinuousOn u' (Set.Icc ((M : ℝ) - 1) L) :=
    (hg'.mul hh_cont).add (hg_cont.mul hh'_cont)
  have huL_eq : u L = h L := by
    dsimp [u, g]; rw [cutoffWindow_eq_zero_of_ge hML, sub_zero, one_mul]
  have huM1_eq : u ((M : ℝ) - 1) = 0 := by
    dsimp [u, g]
    have hN1 : (N : ℝ) + 1 ≤ (M : ℝ) - 1 := by
      have : (N : ℝ) + 2 ≤ M := by exact_mod_cast hNM
      linarith
    rw [cutoffWindow_eq_one hNM hN1 le_rfl, sub_self, zero_mul]
  have huL_abs : |u L| = h L := by rw [huL_eq]; exact abs_of_nonneg (h_nn L ⟨hM1L, le_rfl⟩)
  have huM1_abs : |u ((M : ℝ) - 1)| = 0 := by rw [huM1_eq, abs_zero]
  have hint_u' : ∫ x in ((M : ℝ) - 1)..L, |u' x| ≤
      (u L - u ((M : ℝ) - 1)) - 2 * (h L - h ((M : ℝ) - 1)) := by
    have hi_u' : IntervalIntegrable u' volume ((M : ℝ) - 1) L :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hM1L).2 hu'_cont.integrableOn_Icc
    have hi_h' : IntervalIntegrable h' volume ((M : ℝ) - 1) L :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hM1L).2 hh'_cont.integrableOn_Icc
    have hmono : ∫ x in ((M : ℝ) - 1)..L, |u' x| ≤
        ∫ x in ((M : ℝ) - 1)..L, (u' x - 2 * h' x) := by
      refine intervalIntegral.integral_mono_on hM1L hi_u'.abs (hi_u'.sub (hi_h'.const_mul 2))
        fun x hx => ?_
      have h1w : 0 ≤ g x := sub_nonneg.mpr (cutoffWindow_le_one N M x)
      have hw'_nn : 0 ≤ g' x := by
        dsimp [g']; rw [cutoffWindow'_eq_right hNM hx.1, neg_neg]; exact smoothStep'_nonneg _
      have hh'n : h' x ≤ 0 := by
        have hx0 : 0 < x := lt_of_lt_of_le hM1_pos hx.1
        dsimp [h']
        have hp1 : 0 ≤ 2 * Real.pi * (k : ℝ) * x + t := by positivity
        have hp2 : 0 ≤ 2 * Real.sqrt x * (2 * Real.pi * (k : ℝ) * x - t) ^ 2 := by positivity
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp1) hp2
      have ha : 0 ≤ g x * (-h' x) := mul_nonneg h1w (neg_nonneg.mpr hh'n)
      have hb : 0 ≤ g' x * h x := mul_nonneg hw'_nn (h_nn x hx)
      have h2a : g x * (-h' x) ≤ -h' x :=
        mul_le_of_le_one_left (neg_nonneg.mpr hh'n) (by linarith [cutoffWindow_nonneg N M x])
      dsimp [u']; rw [abs_le]; constructor <;> linarith
    have hftc_u := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => (hg x (by rwa [Set.uIcc_of_le hM1L] at hx)).mul
        (hh' x (by rwa [Set.uIcc_of_le hM1L] at hx))) hi_u'
    have hftc_h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hh' x (by rwa [Set.uIcc_of_le hM1L] at hx)) hi_h'
    rw [intervalIntegral.integral_sub hi_u' (hi_h'.const_mul 2),
      intervalIntegral.integral_const_mul, hftc_u, hftc_h] at hmono
    exact hmono
  have hGe : (∫ x in ((M : ℝ) - 1)..L,
        ((g x : ℝ) : ℂ) * ((x : ℂ) ^ (-(1 / 2 : ℂ))) * oscExp t (k : ℤ) x) =
      ∫ x in ((M : ℝ) - 1)..L, ((1 - cutoffWindow N M x : ℝ) : ℂ) * ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
        Complex.exp (Complex.I * (2 * Real.pi * k * x - t * Real.log x)) := by
    refine intervalIntegral.integral_congr fun x _ => ?_; dsimp [g, oscExp]; simp
  rw [← hGe, mul_div_assoc]
  dsimp only [u, u', h] at hibp huL_abs huM1_abs huL_eq huM1_eq hint_u'
  exact hibp.trans (by linarith [huL_abs, huM1_abs, huL_eq, huM1_eq, hint_u'])

/-- First-IBP bound on `[c, M]` (`N ≤ c ≤ M - 1`, `t < 2πkc`) for `w(x) x^(-1/2) e^{iφ_k}`. -/
theorem norm_oscMode_right_part_le {t : ℝ} (ht : 0 < t) {N M : ℕ} (hN : 1 ≤ N) (hNM : N + 2 ≤ M)
    {k : ℕ} {c : ℝ} (hNc : (N : ℝ) ≤ c) (hcM : c ≤ (M : ℝ) - 1)
    (hφ : t < 2 * Real.pi * k * c) :
    ‖∫ x in c..(M : ℝ), ((cutoffWindow N M x : ℝ) : ℂ) * ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
        Complex.exp (Complex.I * (2 * Real.pi * k * x - t * Real.log x))‖ ≤
      2 * Real.sqrt c / (2 * Real.pi * k * c - t) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hc_pos : 0 < c := lt_of_lt_of_le hN_pos hNc
  have hM1 : (M : ℝ) - 1 ≤ M := by linarith
  have hcM0 : c ≤ M := hcM.trans hM1
  let g : ℝ → ℝ := cutoffWindow N M
  let g' : ℝ → ℝ := cutoffWindow' N M
  have hden : ∀ x ∈ Set.Icc c (M : ℝ), 0 < (-1 : ℝ) * (t - 2 * Real.pi * k * x) :=
    fun x hx => by
      have hk_nn : 0 ≤ 2 * Real.pi * (k : ℝ) := by positivity
      nlinarith [hx.1, hφ]
  have hg : ∀ x ∈ Set.Icc c (M : ℝ), HasDerivAt g (g' x) x := fun x _ =>
    hasDerivAt_cutoffWindow N M x
  have hg' : ContinuousOn g' (Set.Icc c (M : ℝ)) := (continuous_cutoffWindow' N M).continuousOn
  have hibp := ibp1_norm_le (t := t) (k := k) hc_pos hcM0 (-1) (Or.inr rfl) hden hg hg'
  let h : ℝ → ℝ := fun x => Real.sqrt x / (2 * Real.pi * k * x - t)
  let h' : ℝ → ℝ := fun x =>
    -(2 * Real.pi * k * x + t) / (2 * Real.sqrt x * (2 * Real.pi * k * x - t) ^ 2)
  let u : ℝ → ℝ := fun x => g x * h x
  let u' : ℝ → ℝ := fun x => g' x * h x + g x * h' x
  have hh_eq : ∀ x, Real.sqrt x / ((-1 : ℝ) * (t - 2 * Real.pi * k * x)) = h x := fun x => by
    dsimp [h]; ring_nf
  have hh'_eq : ∀ x, (-1 : ℝ) * (t + 2 * Real.pi * k * x) /
      (2 * Real.sqrt x * ((-1 : ℝ) * (t - 2 * Real.pi * k * x)) ^ 2) = h' x := fun x => by
    dsimp [h']; ring_nf
  simp_rw [hh_eq, hh'_eq] at hibp
  have hden' : ∀ x ∈ Set.Icc c (M : ℝ), 0 < 2 * Real.pi * k * x - t := fun x hx => by
    linarith [hden x hx]
  have h_nn : ∀ x ∈ Set.Icc c (M : ℝ), 0 ≤ h x := fun x hx =>
    div_nonneg (Real.sqrt_nonneg x) (hden' x hx).le
  have hh' : ∀ x ∈ Set.Icc c (M : ℝ), HasDerivAt h (h' x) x := fun x hx => by
    have hx0 : 0 < x := lt_of_lt_of_le hc_pos hx.1
    have hd1 := Real.hasDerivAt_sqrt hx0.ne'
    have hd2 : HasDerivAt (fun y : ℝ => 2 * Real.pi * k * y - t) (2 * Real.pi * k) x := by
      simpa using ((hasDerivAt_id' x).const_mul (2 * Real.pi * (k : ℝ))).sub_const t
    have hne := (hden' x hx).ne'
    refine (hd1.div hd2 hne).congr_deriv ?_
    dsimp [h']; field_simp [hne, (Real.sqrt_pos.mpr hx0).ne']
    rw [Real.sq_sqrt hx0.le]; ring
  have hh'_cont : ContinuousOn h' (Set.Icc c (M : ℝ)) := fun x hx => by
    have hx0 : 0 < x := lt_of_lt_of_le hc_pos hx.1
    have hne : 2 * Real.sqrt x * (2 * Real.pi * k * x - t) ^ 2 ≠ 0 := by
      have := (hden' x hx).ne'; have := (Real.sqrt_pos.mpr hx0).ne'; positivity
    exact ((((continuousAt_const.mul continuousAt_id).add continuousAt_const).neg).div
      ((continuousAt_const.mul Real.continuous_sqrt.continuousAt).mul
        (((continuousAt_const.mul continuousAt_id).sub continuousAt_const).pow 2))
      hne).continuousWithinAt
  have hg_cont : ContinuousOn g (Set.Icc c (M : ℝ)) := fun x hx =>
    (hg x hx).continuousAt.continuousWithinAt
  have hh_cont : ContinuousOn h (Set.Icc c (M : ℝ)) := fun x hx =>
    (hh' x hx).continuousAt.continuousWithinAt
  have hu'_cont : ContinuousOn u' (Set.Icc c (M : ℝ)) :=
    (hg'.mul hh_cont).add (hg_cont.mul hh'_cont)
  have huM_eq : u M = 0 := by dsimp [u, g]; rw [cutoffWindow_eq_zero_of_ge le_rfl, zero_mul]
  have huM_abs : |u M| = 0 := by rw [huM_eq, abs_zero]
  have huc_abs : |u c| = u c :=
    abs_of_nonneg (mul_nonneg (cutoffWindow_nonneg N M c) (h_nn c ⟨le_rfl, hcM0⟩))
  have huM1_eq : u ((M : ℝ) - 1) = h ((M : ℝ) - 1) := by
    dsimp [u, g]
    have hN1 : (N : ℝ) + 1 ≤ (M : ℝ) - 1 := by
      have : (N : ℝ) + 2 ≤ M := by exact_mod_cast hNM
      linarith
    rw [cutoffWindow_eq_one hNM hN1 le_rfl, one_mul]
  have hi_u' : IntervalIntegrable u' volume c M :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hcM0).2 hu'_cont.integrableOn_Icc
  have hi_u'1 : IntervalIntegrable u' volume c ((M : ℝ) - 1) :=
    hi_u'.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hcM0]; exact ⟨hcM, hM1⟩))
  have hi_u'2 : IntervalIntegrable u' volume ((M : ℝ) - 1) M :=
    hi_u'.mono_set (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le hcM0]; exact ⟨hcM, hM1⟩))
  have hsplit_u' : ∫ x in c..(M : ℝ), |u' x| =
      (∫ x in c..((M : ℝ) - 1), |u' x|) + ∫ x in ((M : ℝ) - 1)..(M : ℝ), |u' x| :=
    (intervalIntegral.integral_add_adjacent_intervals hi_u'1.abs hi_u'2.abs).symm
  have hh'n : ∀ x ∈ Set.Icc c (M : ℝ), h' x ≤ 0 := fun x hx => by
    have hx0 : 0 < x := lt_of_lt_of_le hc_pos hx.1
    dsimp [h']
    have hp1 : 0 ≤ 2 * Real.pi * (k : ℝ) * x + t := by positivity
    have hp2 : 0 ≤ 2 * Real.sqrt x * (2 * Real.pi * (k : ℝ) * x - t) ^ 2 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp1) hp2
  have hint_left : ∫ x in c..((M : ℝ) - 1), |u' x| ≤
      (u ((M : ℝ) - 1) - u c) - 2 * (h ((M : ℝ) - 1) - h c) := by
    have hi_h'1 : IntervalIntegrable h' volume c ((M : ℝ) - 1) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hcM).2
        (hh'_cont.mono (Set.Icc_subset_Icc_right hM1)).integrableOn_Icc
    have hmono : ∫ x in c..((M : ℝ) - 1), |u' x| ≤
        ∫ x in c..((M : ℝ) - 1), (u' x - 2 * h' x) := by
      refine intervalIntegral.integral_mono_on hcM hi_u'1.abs (hi_u'1.sub (hi_h'1.const_mul 2))
        fun x hx => ?_
      have hx_in : x ∈ Set.Icc c (M : ℝ) := ⟨hx.1, hx.2.trans hM1⟩
      have hw'_nn : 0 ≤ g' x := by
        dsimp [g']
        rcases le_or_gt x ((N : ℝ) + 1) with hxl | hxr
        · rw [cutoffWindow'_eq_left hNM hxl]; exact smoothStep'_nonneg _
        · rw [cutoffWindow'_eq_zero_mid hNM hxr.le hx.2]
      have ha : 0 ≤ g' x * h x := mul_nonneg hw'_nn (h_nn x hx_in)
      have hb : 0 ≤ g x * (-h' x) :=
        mul_nonneg (cutoffWindow_nonneg N M x) (neg_nonneg.mpr (hh'n x hx_in))
      have h2b : g x * (-h' x) ≤ -h' x :=
        mul_le_of_le_one_left (neg_nonneg.mpr (hh'n x hx_in)) (cutoffWindow_le_one N M x)
      dsimp [u']; rw [abs_le]; constructor <;> linarith
    have hftc_u := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => (hg x (by rw [Set.uIcc_of_le hcM] at hx; exact ⟨hx.1, hx.2.trans hM1⟩)).mul
        (hh' x (by rw [Set.uIcc_of_le hcM] at hx; exact ⟨hx.1, hx.2.trans hM1⟩))) hi_u'1
    have hftc_h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hh' x (by rw [Set.uIcc_of_le hcM] at hx; exact ⟨hx.1, hx.2.trans hM1⟩)) hi_h'1
    rw [intervalIntegral.integral_sub hi_u'1 (hi_h'1.const_mul 2),
      intervalIntegral.integral_const_mul, hftc_u, hftc_h] at hmono
    exact hmono
  have hint_right : ∫ x in ((M : ℝ) - 1)..(M : ℝ), |u' x| = u ((M : ℝ) - 1) := by
    have hcongr : ∫ x in ((M : ℝ) - 1)..(M : ℝ), |u' x| =
        ∫ x in ((M : ℝ) - 1)..(M : ℝ), -u' x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hM1] at hx
      have hx_in : x ∈ Set.Icc c (M : ℝ) := ⟨hcM.trans hx.1, hx.2⟩
      have hw'_np : g' x ≤ 0 := by
        dsimp [g']; rw [cutoffWindow'_eq_right hNM hx.1]
        exact neg_nonpos.mpr (smoothStep'_nonneg _)
      exact abs_of_nonpos (add_nonpos
        (mul_nonpos_of_nonpos_of_nonneg hw'_np (h_nn x hx_in))
        (mul_nonpos_of_nonneg_of_nonpos (cutoffWindow_nonneg N M x) (hh'n x hx_in)))
    have hftc_u := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => (hg x (by rw [Set.uIcc_of_le hM1] at hx; exact ⟨hcM.trans hx.1, hx.2⟩)).mul
        (hh' x (by rw [Set.uIcc_of_le hM1] at hx; exact ⟨hcM.trans hx.1, hx.2⟩))) hi_u'2
    dsimp only [u] at huM_eq
    simp only [Pi.mul_apply] at hftc_u
    rw [hcongr, intervalIntegral.integral_neg, hftc_u, huM_eq]
    dsimp only [u]; ring
  have hGe : (∫ x in c..(M : ℝ),
        ((g x : ℝ) : ℂ) * ((x : ℂ) ^ (-(1 / 2 : ℂ))) * oscExp t (k : ℤ) x) =
      ∫ x in c..(M : ℝ), ((cutoffWindow N M x : ℝ) : ℂ) * ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
        Complex.exp (Complex.I * (2 * Real.pi * k * x - t * Real.log x)) := by
    refine intervalIntegral.integral_congr fun x _ => ?_; dsimp [g, oscExp]; simp
  rw [← hGe, mul_div_assoc]
  dsimp only [u, u', h] at hibp hsplit_u' huM_abs huc_abs huM1_eq hint_left hint_right
  exact hibp.trans (by linarith [hsplit_u', hint_left, hint_right, huM_abs, huc_abs, huM1_eq])

/-! ### 4. Unified 2nd-IBP bound (`k ≤ -1` and `k ≥ N + 3`) -/

private lemma integral_phi''_div_abs_phi'_pow_le {t : ℝ} {N M : ℕ}
    (hN_pos : (0 : ℝ) < N) (hNM_le : (N : ℝ) ≤ M) {k : ℤ} {D : ℝ} (hD : 0 < D)
    (hφ : (∀ x ∈ Set.Icc (N : ℝ) (M : ℝ), D ≤ 2 * Real.pi * (k : ℝ) - t / x) ∨
          (∀ x ∈ Set.Icc (N : ℝ) (M : ℝ), D ≤ -(2 * Real.pi * (k : ℝ) - t / x)))
    (p : ℕ) (hp : 2 ≤ p) :
    ∫ x in (N : ℝ)..(M : ℝ), (t / x ^ 2) / |2 * Real.pi * (k : ℝ) - t / x| ^ p ≤
      1 / (((p : ℝ) - 1) * D ^ (p - 1)) := by
  let m : ℕ := p - 1
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm_eq : (m : ℝ) = (p : ℝ) - 1 := by
    dsimp [m]
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  let φ' : ℝ → ℝ := fun x => 2 * Real.pi * (k : ℝ) - t / x
  let φ'' : ℝ → ℝ := fun x => t / x ^ 2
  have hφ'_deriv : ∀ x ∈ Set.Icc (N : ℝ) (M : ℝ), HasDerivAt φ' (φ'' x) x := fun x hx => by
    have hx0 : 0 < x := lt_of_lt_of_le hN_pos hx.1
    have hd := (hasDerivAt_inv hx0.ne').const_mul t
    refine ((hasDerivAt_const x (2 * Real.pi * (k : ℝ))).sub hd).congr_deriv ?_
    dsimp [φ'']
    ring
  have hφ''_cont : ContinuousOn φ'' (Set.Icc (N : ℝ) (M : ℝ)) := fun x hx =>
    (continuousAt_const.div (continuousAt_id.pow 2)
      (pow_ne_zero 2 (lt_of_lt_of_le hN_pos hx.1).ne')).continuousWithinAt
  have haux : ∀ (s : ℝ), (s = 1 ∨ s = -1) →
      (∀ x ∈ Set.Icc (N : ℝ) (M : ℝ), D ≤ s * φ' x) →
      ∫ x in (N : ℝ)..(M : ℝ), φ'' x / |φ' x| ^ p ≤ 1 / ((m : ℝ) * D ^ m) := by
    intro s hs hψ
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    let ψ : ℝ → ℝ := fun x => s * φ' x
    have hψ_nn : ∀ x ∈ Set.Icc (N : ℝ) (M : ℝ), 0 ≤ ψ x := fun x hx =>
      (lt_of_lt_of_le hD (hψ x hx)).le
    have hψ_ne : ∀ x ∈ Set.Icc (N : ℝ) (M : ℝ), ψ x ≠ 0 := fun x hx =>
      (lt_of_lt_of_le hD (hψ x hx)).ne'
    have habs_eq : ∀ x ∈ Set.Icc (N : ℝ) (M : ℝ), |φ' x| = ψ x := fun x hx => by
      have hφ_eq : φ' x = s * ψ x := by
        dsimp [ψ]
        calc φ' x = 1 * φ' x := (one_mul _).symm
          _ = s ^ 2 * φ' x := by rw [hs2]
          _ = s * (s * φ' x) := by ring
      rw [hφ_eq, abs_mul, show |s| = 1 by rcases hs with rfl | rfl <;> norm_num,
        one_mul, abs_of_nonneg (hψ_nn x hx)]
    let G : ℝ → ℝ := fun x => -(s * (ψ x ^ m)⁻¹ / m)
    have hG : ∀ x ∈ Set.Icc (N : ℝ) (M : ℝ), HasDerivAt G (φ'' x / |φ' x| ^ p) x :=
      fun x hx => by
        have h1 : HasDerivAt ψ (s * φ'' x) x := (hφ'_deriv x hx).const_mul s
        have hne := hψ_ne x hx
        have h4 := ((((h1.pow m).inv (pow_ne_zero m hne)).const_mul s).div_const (m : ℝ)).neg
        refine h4.congr_deriv ?_
        simp only [Pi.pow_apply]
        rw [habs_eq x hx, show p = m + 1 by dsimp [m]; omega, pow_succ]
        have hm1 : 1 ≤ m := by dsimp [m]; omega
        have hm_succ : ψ x ^ m = ψ x ^ (m - 1) * ψ x := by
          conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ]
        rw [hm_succ]
        field_simp [hne, hm_pos.ne']
        ring_nf
        rw [hs2, hm_succ]
        ring
    have hψ_cont : ContinuousOn ψ (Set.Icc (N : ℝ) (M : ℝ)) := fun x hx =>
      ((hφ'_deriv x hx).const_mul s).continuousAt.continuousWithinAt
    have hint : IntervalIntegrable (fun x => φ'' x / |φ' x| ^ p) volume N M := by
      have hcongr : Set.EqOn (fun x => φ'' x / |φ' x| ^ p)
          (fun x => φ'' x / ψ x ^ p) (Set.Icc (N : ℝ) (M : ℝ)) := fun x hx => by
        dsimp only; rw [habs_eq x hx]
      have hc := (hφ''_cont.div (hψ_cont.pow p)
        fun x hx => pow_ne_zero p (hψ_ne x hx)).congr hcongr
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hNM_le).2 hc.integrableOn_Icc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hG x (by rwa [Set.uIcc_of_le hNM_le] at hx)) hint
    rw [hftc]
    have hN_mem : (N : ℝ) ∈ Set.Icc (N : ℝ) (M : ℝ) := ⟨le_rfl, hNM_le⟩
    have hM_mem : (M : ℝ) ∈ Set.Icc (N : ℝ) (M : ℝ) := ⟨hNM_le, le_rfl⟩
    have hinv_le : ∀ x ∈ Set.Icc (N : ℝ) (M : ℝ), (ψ x ^ m)⁻¹ / m ≤ 1 / ((m : ℝ) * D ^ m) := by
      intro x hx
      have hpow : D ^ m ≤ ψ x ^ m := pow_le_pow_left₀ hD.le (hψ x hx) m
      have hinv : (ψ x ^ m)⁻¹ ≤ (D ^ m)⁻¹ := inv_anti₀ (pow_pos hD m) hpow
      calc (ψ x ^ m)⁻¹ / m ≤ (D ^ m)⁻¹ / m := div_le_div_of_nonneg_right hinv hm_pos.le
        _ = 1 / ((m : ℝ) * D ^ m) := by ring
    rcases hs with rfl | rfl
    · have hM_nn : 0 ≤ (ψ M ^ m)⁻¹ / m :=
        div_nonneg (inv_nonneg.mpr (pow_nonneg (hψ_nn M hM_mem) m)) hm_pos.le
      have hGM : G M - G N = (ψ N ^ m)⁻¹ / m - (ψ M ^ m)⁻¹ / m := by dsimp [G]; ring
      linarith [hinv_le N hN_mem]
    · have hN_nn : 0 ≤ (ψ N ^ m)⁻¹ / m :=
        div_nonneg (inv_nonneg.mpr (pow_nonneg (hψ_nn N hN_mem) m)) hm_pos.le
      have hGM : G M - G N = (ψ M ^ m)⁻¹ / m - (ψ N ^ m)⁻¹ / m := by dsimp [G]; ring
      linarith [hinv_le M hM_mem]
  rw [← hm_eq]
  rcases hφ with hpos | hneg
  · exact haux 1 (Or.inl rfl) (fun x hx => by dsimp [φ']; linarith [hpos x hx])
  · exact haux (-1) (Or.inr rfl) (fun x hx => by dsimp [φ']; linarith [hneg x hx])

/-- Unified 2nd-IBP bound on `oscMode t N M k` whenever `2π k - t / x` has constant sign and
magnitude at least `D` on `[N, M]`. -/
theorem norm_oscMode_le_ibp2 {t : ℝ} (ht : 0 < t) {N M : ℕ} (hN : 1 ≤ N) (hNM : N + 2 ≤ M)
    {k : ℤ} {D : ℝ} (hD : 0 < D)
    (hφ : (∀ x ∈ Set.Icc (N : ℝ) (M : ℝ), D ≤ 2 * Real.pi * (k : ℝ) - t / x) ∨
          (∀ x ∈ Set.Icc (N : ℝ) (M : ℝ), D ≤ -(2 * Real.pi * (k : ℝ) - t / x))) :
    ‖oscMode t N M k‖ ≤
      ((15 / 4 : ℝ) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) + ((M : ℝ) - 1) ^ (-(1 / 2 : ℝ)))
        + (13 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 2 : ℝ)) + ((M : ℝ) - 1) ^ (-(3 / 2 : ℝ))) / D ^ 2
      + t * (4 * (N : ℝ) ^ (-(5 / 2 : ℝ)) + 3 * ((M : ℝ) - 1) ^ (-(5 / 2 : ℝ))) / D ^ 3 := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNM_le : (N : ℝ) ≤ M := by exact_mod_cast (by omega : N ≤ M)
  let a : ℝ → ℝ := fun x => cutoffWindow N M x * x ^ (-(1 / 2 : ℝ))
  let a₁ : ℝ → ℝ := fun x =>
    cutoffWindow' N M x * x ^ (-(1 / 2 : ℝ)) -
      (1 / 2 : ℝ) * cutoffWindow N M x * x ^ (-(3 / 2 : ℝ))
  let a₂ : ℝ → ℝ := fun x =>
    cutoffWindow'' N M x * x ^ (-(1 / 2 : ℝ)) -
      cutoffWindow' N M x * x ^ (-(3 / 2 : ℝ)) +
      (3 / 4 : ℝ) * cutoffWindow N M x * x ^ (-(5 / 2 : ℝ))
  let φ' : ℝ → ℝ := fun x => 2 * Real.pi * (k : ℝ) - t / x
  let φ'' : ℝ → ℝ := fun x => t / x ^ 2
  let φ''' : ℝ → ℝ := fun x => -(2 * t / x ^ 3)
  let b₁ : ℝ → ℝ := fun x => a x / φ' x
  let b₂ : ℝ → ℝ := fun x => a₁ x / φ' x ^ 2 - a x * φ'' x / φ' x ^ 3
  let b₃ : ℝ → ℝ := fun x =>
    a₂ x / φ' x ^ 2 - 3 * a₁ x * φ'' x / φ' x ^ 3 +
      a x * (3 * φ'' x ^ 2 / φ' x ^ 4 - φ''' x / φ' x ^ 3)
  have hφ_abs : ∀ x ∈ Set.Icc (N : ℝ) (M : ℝ), D ≤ |φ' x| := fun x hx => by
    rcases hφ with hpos | hneg
    · exact (hpos x hx).trans (le_abs_self _)
    · exact (hneg x hx).trans (neg_le_abs _)
  have hφ_ne : ∀ x ∈ Set.Icc (N : ℝ) (M : ℝ), φ' x ≠ 0 := fun x hx =>
    abs_pos.mp (lt_of_lt_of_le hD (hφ_abs x hx))
  have ha : ∀ x ∈ Set.Icc (N : ℝ) (M : ℝ), HasDerivAt a (a₁ x) x := fun x hx => by
    have hx0 : 0 < x := lt_of_lt_of_le hN_pos hx.1
    have hp := Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hx0.ne')
    refine ((hasDerivAt_cutoffWindow N M x).mul hp).congr_deriv ?_
    dsimp [a₁]
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]
    ring
  have ha₁ : ∀ x ∈ Set.Icc (N : ℝ) (M : ℝ), HasDerivAt a₁ (a₂ x) x := fun x hx => by
    have hx0 : 0 < x := lt_of_lt_of_le hN_pos hx.1
    have hp1 := Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hx0.ne')
    have hp3 := Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hx0.ne')
    have hd1 := (hasDerivAt_cutoffWindow' N M x).mul hp1
    have hd2 := ((hasDerivAt_cutoffWindow N M x).const_mul (1 / 2 : ℝ)).mul hp3
    refine (hd1.sub hd2).congr_deriv ?_
    dsimp [a₂]
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num,
      show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]
    ring
  have hφ' : ∀ x ∈ Set.Icc (N : ℝ) (M : ℝ), HasDerivAt φ' (φ'' x) x := fun x hx => by
    have hx0 : 0 < x := lt_of_lt_of_le hN_pos hx.1
    have hd := (hasDerivAt_inv hx0.ne').const_mul t
    refine ((hasDerivAt_const x (2 * Real.pi * (k : ℝ))).sub hd).congr_deriv ?_
    dsimp [φ'']
    ring
  have hφ'' : ∀ x ∈ Set.Icc (N : ℝ) (M : ℝ), HasDerivAt φ'' (φ''' x) x := fun x hx => by
    have hx0 : 0 < x := lt_of_lt_of_le hN_pos hx.1
    have hd := ((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx0.ne')).const_mul t
    refine hd.congr_deriv ?_
    dsimp [φ''']
    field_simp [hx0.ne']
  have hb₁ : ∀ x ∈ Set.Icc (N : ℝ) (M : ℝ), HasDerivAt b₁ (b₂ x * φ' x) x := fun x hx => by
    have hne := hφ_ne x hx
    refine ((ha x hx).div (hφ' x hx) hne).congr_deriv ?_
    dsimp [b₂]
    field_simp [hne]
  have hb₂ : ∀ x ∈ Set.Icc (N : ℝ) (M : ℝ), HasDerivAt b₂ (b₃ x) x := fun x hx => by
    have hne := hφ_ne x hx
    have hp2 : HasDerivAt (fun y : ℝ => φ' y ^ 2) (2 * φ' x * φ'' x) x := by
      simpa [Pi.pow_def] using ((hφ' x hx).pow 2).congr_deriv (by norm_num)
    have hp3 : HasDerivAt (fun y : ℝ => φ' y ^ 3) (3 * φ' x ^ 2 * φ'' x) x := by
      simpa [Pi.pow_def] using ((hφ' x hx).pow 3).congr_deriv (by norm_num)
    have hdiv1 := (ha₁ x hx).div hp2 (pow_ne_zero 2 hne)
    have hdiv2 := ((ha x hx).mul (hφ'' x hx)).div hp3 (pow_ne_zero 3 hne)
    refine (hdiv1.sub hdiv2).congr_deriv ?_
    dsimp [b₃]
    field_simp [hne]
    ring
  have hb₃_cont : ContinuousOn b₃ (Set.Icc (N : ℝ) (M : ℝ)) := fun x hx => by
    have hx0 : 0 < x := lt_of_lt_of_le hN_pos hx.1
    have hne := hφ_ne x hx
    have hc_p1 := Real.continuousAt_rpow_const x (-(1 / 2 : ℝ)) (Or.inl hx0.ne')
    have hc_p3 := Real.continuousAt_rpow_const x (-(3 / 2 : ℝ)) (Or.inl hx0.ne')
    have hc_p5 := Real.continuousAt_rpow_const x (-(5 / 2 : ℝ)) (Or.inl hx0.ne')
    have hc_φ' : ContinuousAt φ' x := (hφ' x hx).continuousAt
    have hc_φ'' : ContinuousAt φ'' x := (hφ'' x hx).continuousAt
    have hc_φ''' : ContinuousAt φ''' x :=
      ((continuousAt_const.div (continuousAt_id.pow 3) (pow_ne_zero 3 hx0.ne'))).neg
    have hc_a₂ : ContinuousAt a₂ x :=
      (((continuous_cutoffWindow'' N M).continuousAt.mul hc_p1).sub
        ((continuous_cutoffWindow' N M).continuousAt.mul hc_p3)).add
        ((continuousAt_const.mul (continuous_cutoffWindow N M).continuousAt).mul hc_p5)
    exact (((hc_a₂.div (hc_φ'.pow 2) (pow_ne_zero 2 hne)).sub
      (((continuousAt_const.mul (ha₁ x hx).continuousAt).mul hc_φ'').div (hc_φ'.pow 3)
        (pow_ne_zero 3 hne))).add
      ((ha x hx).continuousAt.mul (((continuousAt_const.mul (hc_φ''.pow 2)).div
        (hc_φ'.pow 4) (pow_ne_zero 4 hne)).sub
        (hc_φ'''.div (hc_φ'.pow 3) (pow_ne_zero 3 hne))))).continuousWithinAt
  have hF1_cont : ContinuousOn (fun x : ℝ => Complex.I * ((b₂ x * φ' x : ℝ) : ℂ) * oscExp t k x)
      (Set.Icc (N : ℝ) (M : ℝ)) := fun x hx =>
    ((continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
      (((hb₂ x hx).continuousAt).mul ((hφ' x hx).continuousAt)))).continuousWithinAt).mul
      (continuousOn_oscExp k hN_pos x hx)
  have hF2_cont : ContinuousOn (fun x : ℝ => ((b₃ x : ℝ) : ℂ) * oscExp t k x)
      (Set.Icc (N : ℝ) (M : ℝ)) := fun x hx =>
    (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hb₃_cont x hx)).mul
      (continuousOn_oscExp k hN_pos x hx)
  have hOsc_cont : ContinuousOn
      (fun x : ℝ => ((cutoffWindow N M x : ℝ) : ℂ) * ((x : ℂ) ^ (-(1 / 2 : ℂ))) * oscExp t k x)
      (Set.Icc (N : ℝ) (M : ℝ)) := fun x hx => by
    have hs : -(1 / 2 : ℂ) ≠ 0 := by norm_num
    have h1 : ContinuousWithinAt (fun y : ℝ => ((cutoffWindow N M y : ℝ) : ℂ))
        (Set.Icc (N : ℝ) (M : ℝ)) x :=
      (Complex.continuous_ofReal.comp
        (continuous_cutoffWindow N M)).continuousAt.continuousWithinAt
    have h2 : ContinuousWithinAt (fun y : ℝ => (y : ℂ) ^ (-(1 / 2 : ℂ)))
        (Set.Icc (N : ℝ) (M : ℝ)) x :=
      (hasDerivAt_ofReal_cpow_const
        (lt_of_lt_of_le hN_pos hx.1).ne' hs).continuousAt.continuousWithinAt
    exact (h1.mul h2).mul (continuousOn_oscExp k hN_pos x hx)
  let F₁ : ℝ → ℂ := fun x => -Complex.I * ((b₁ x : ℝ) : ℂ) * oscExp t k x
  let F₂ : ℝ → ℂ := fun x => ((b₂ x : ℝ) : ℂ) * oscExp t k x
  have hF1_deriv : ∀ x ∈ Set.Icc (N : ℝ) (M : ℝ), HasDerivAt F₁
      (-Complex.I * ((b₂ x * φ' x : ℝ) : ℂ) * oscExp t k x +
        ((cutoffWindow N M x : ℝ) : ℂ) * ((x : ℂ) ^ (-(1 / 2 : ℂ))) * oscExp t k x) x :=
    fun x hx => by
      have hx0 : 0 < x := lt_of_lt_of_le hN_pos hx.1
      have hd1 : HasDerivAt (fun y : ℝ => -Complex.I * ((b₁ y : ℝ) : ℂ))
          (-Complex.I * ((b₂ x * φ' x : ℝ) : ℂ)) x :=
        ((hb₁ x hx).ofReal_comp).const_mul (-Complex.I)
      refine (hd1.mul (hasDerivAt_oscExp (t := t) k hx0)).congr_deriv ?_
      have hreal : b₁ x * φ' x = a x := div_mul_cancel₀ (a x) (hφ_ne x hx)
      have hc := congrArg (fun r : ℝ => (r : ℂ) * oscExp t k x) hreal
      rw [show (2 * Real.pi * (k : ℝ) - t / x : ℝ) = φ' x from rfl,
        mul_assoc ((cutoffWindow N M x : ℝ) : ℂ), oscIntegrand_eq_of_pos k hx0]
      dsimp only [a] at hc
      push_cast at hc ⊢
      linear_combination hc - (b₁ x : ℂ) * (φ' x : ℂ) * oscExp t k x * Complex.I_mul_I
  have hF2_deriv : ∀ x ∈ Set.Icc (N : ℝ) (M : ℝ), HasDerivAt F₂
      (((b₃ x : ℝ) : ℂ) * oscExp t k x +
        Complex.I * ((b₂ x * φ' x : ℝ) : ℂ) * oscExp t k x) x := fun x hx => by
    have hx0 : 0 < x := lt_of_lt_of_le hN_pos hx.1
    refine (((hb₂ x hx).ofReal_comp).mul (hasDerivAt_oscExp (t := t) k hx0)).congr_deriv ?_
    dsimp only [φ']; push_cast; ring
  have hibp1 : oscMode t N M k =
      ∫ x in (N : ℝ)..(M : ℝ), Complex.I * ((b₂ x * φ' x : ℝ) : ℂ) * oscExp t k x := by
    have hi_tot : IntervalIntegrable
        (fun x : ℝ => -Complex.I * ((b₂ x * φ' x : ℝ) : ℂ) * oscExp t k x +
          ((cutoffWindow N M x : ℝ) : ℂ) * ((x : ℂ) ^ (-(1 / 2 : ℂ))) * oscExp t k x)
        volume N M :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hNM_le).2
        (((hF1_cont.neg.congr fun x _ => by
          simp only [Pi.neg_apply, neg_mul]).add hOsc_cont).integrableOn_Icc)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hF1_deriv x (by rwa [Set.uIcc_of_le hNM_le] at hx)) hi_tot
    have hFN : F₁ N = 0 := by simp [F₁, b₁, a, cutoffWindow_eq_zero_of_le le_rfl]
    have hFM : F₁ M = 0 := by simp [F₁, b₁, a, cutoffWindow_eq_zero_of_ge le_rfl]
    rw [hFN, hFM, sub_self, intervalIntegral.integral_add
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hNM_le).2
        ((hF1_cont.neg.congr fun x _ => by
          simp only [Pi.neg_apply, neg_mul]).integrableOn_Icc))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hNM_le).2 hOsc_cont.integrableOn_Icc)]
      at hftc
    have hosc_eq : oscMode t N M k =
        ∫ x in (N : ℝ)..(M : ℝ),
          ((cutoffWindow N M x : ℝ) : ℂ) * ((x : ℂ) ^ (-(1 / 2 : ℂ))) * oscExp t k x := rfl
    have hneg_eq : (∫ x in (N : ℝ)..(M : ℝ),
          -Complex.I * ((b₂ x * φ' x : ℝ) : ℂ) * oscExp t k x) =
        -(∫ x in (N : ℝ)..(M : ℝ), Complex.I * ((b₂ x * φ' x : ℝ) : ℂ) * oscExp t k x) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ => by ring
    rw [hosc_eq]; linear_combination hftc - hneg_eq
  have hibp2 : oscMode t N M k =
      -(∫ x in (N : ℝ)..(M : ℝ), ((b₃ x : ℝ) : ℂ) * oscExp t k x) := by
    have hi_tot : IntervalIntegrable
        (fun x : ℝ => ((b₃ x : ℝ) : ℂ) * oscExp t k x +
          Complex.I * ((b₂ x * φ' x : ℝ) : ℂ) * oscExp t k x) volume N M :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hNM_le).2
        ((hF2_cont.add hF1_cont).integrableOn_Icc)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hF2_deriv x (by rwa [Set.uIcc_of_le hNM_le] at hx)) hi_tot
    have hFN : F₂ N = 0 := by
      simp [F₂, b₂, a, a₁, cutoffWindow_eq_zero_of_le le_rfl, cutoffWindow'_eq_zero_of_le le_rfl]
    have hFM : F₂ M = 0 := by
      simp [F₂, b₂, a, a₁, cutoffWindow_eq_zero_of_ge le_rfl, cutoffWindow'_eq_zero_of_ge le_rfl]
    rw [hFN, hFM, sub_self, intervalIntegral.integral_add
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hNM_le).2 hF2_cont.integrableOn_Icc)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hNM_le).2 hF1_cont.integrableOn_Icc)]
      at hftc
    rw [hibp1]; linear_combination hftc
  have hnorm_le : ‖oscMode t N M k‖ ≤ ∫ x in (N : ℝ)..(M : ℝ), |b₃ x| := by
    rw [hibp2, norm_neg]
    refine (intervalIntegral.norm_integral_le_integral_norm hNM_le).trans_eq
      (intervalIntegral.integral_congr fun x _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_oscExp, mul_one]
  let g2 : ℝ → ℝ := fun x =>
    |cutoffWindow'' N M x| * x ^ (-(1 / 2 : ℝ)) +
      |cutoffWindow' N M x| * x ^ (-(3 / 2 : ℝ)) +
      (3 / 4 : ℝ) * cutoffWindow N M x * x ^ (-(5 / 2 : ℝ))
  let g3w : ℝ → ℝ := fun x => 3 * t * |cutoffWindow' N M x| * x ^ (-(5 / 2 : ℝ))
  let f3 : ℝ → ℝ := fun x =>
    (7 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 2 : ℝ)) * (φ'' x / |φ' x| ^ 3)
  let f4 : ℝ → ℝ := fun x =>
    3 * t * (N : ℝ) ^ (-(5 / 2 : ℝ)) * (φ'' x / |φ' x| ^ 4)
  have hpt : ∀ x ∈ Set.Icc (N : ℝ) (M : ℝ),
      |b₃ x| ≤ g2 x / D ^ 2 + g3w x / D ^ 3 + f3 x + f4 x := fun x hx => by
    have hx0 : 0 < x := lt_of_lt_of_le hN_pos hx.1
    have hinv_le : (|φ' x|)⁻¹ ≤ D⁻¹ := inv_anti₀ hD (hφ_abs x hx)
    have hinv2 : (φ' x ^ 2)⁻¹ ≤ D⁻¹ ^ 2 := by
      rw [← sq_abs, ← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) hinv_le 2
    have hinv3 : (|φ' x| ^ 3)⁻¹ ≤ D⁻¹ ^ 3 := by
      rw [← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) hinv_le 3
    have hw_nn : 0 ≤ cutoffWindow N M x := cutoffWindow_nonneg N M x
    have hw_le1 : cutoffWindow N M x ≤ 1 := cutoffWindow_le_one N M x
    have hpow_mul : ∀ p q : ℝ, x ^ p * x ^ q = x ^ (p + q) := fun p q =>
      (Real.rpow_add hx0 p q).symm
    have ha2_le : |a₂ x| ≤ g2 x := by
      dsimp [a₂, g2]
      have h1 := abs_add_le (cutoffWindow'' N M x * x ^ (-(1 / 2 : ℝ)) -
        cutoffWindow' N M x * x ^ (-(3 / 2 : ℝ)))
        ((3 / 4 : ℝ) * cutoffWindow N M x * x ^ (-(5 / 2 : ℝ)))
      have h2 := abs_sub (cutoffWindow'' N M x * x ^ (-(1 / 2 : ℝ)))
        (cutoffWindow' N M x * x ^ (-(3 / 2 : ℝ)))
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4),
        abs_of_nonneg hw_nn, abs_of_nonneg (Real.rpow_nonneg hx0.le _)] at h1
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx0.le _),
        abs_of_nonneg (Real.rpow_nonneg hx0.le _)] at h2
      linarith
    have h3_split : |3 * a₁ x * φ'' x + a x * φ''' x| ≤
        g3w x + (7 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 2 : ℝ)) * φ'' x := by
      have h_id : 3 * a₁ x * φ'' x + a x * φ''' x =
          3 * t * cutoffWindow' N M x * x ^ (-(5 / 2 : ℝ)) -
            (7 / 2 : ℝ) * cutoffWindow N M x * x ^ (-(3 / 2 : ℝ)) * φ'' x := by
        dsimp [a₁, a, φ'', φ''']
        have hx2 : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
          rw [Real.rpow_neg hx0.le, ← Real.rpow_natCast x 2]; norm_num
        have hx3 : x ^ (-3 : ℝ) = (x ^ 3)⁻¹ := by
          rw [Real.rpow_neg hx0.le, ← Real.rpow_natCast x 3]; norm_num
        have hm1 : x ^ (-(1 / 2 : ℝ)) * (x ^ 2)⁻¹ = x ^ (-(5 / 2 : ℝ)) := by
          rw [← hx2, hpow_mul]; norm_num
        have hm2 : x ^ (-(1 / 2 : ℝ)) * (x ^ 3)⁻¹ = x ^ (-(3 / 2 : ℝ)) * (x ^ 2)⁻¹ := by
          rw [← hx3, ← hx2, hpow_mul, hpow_mul]; norm_num
        rw [div_eq_mul_inv t (x ^ 2), div_eq_mul_inv (2 * t) (x ^ 3)]
        calc 3 * (cutoffWindow' N M x * x ^ (-(1 / 2 : ℝ)) -
              (1 / 2 : ℝ) * cutoffWindow N M x * x ^ (-(3 / 2 : ℝ))) * (t * (x ^ 2)⁻¹) +
              cutoffWindow N M x * x ^ (-(1 / 2 : ℝ)) * -(2 * t * (x ^ 3)⁻¹)
            = 3 * t * cutoffWindow' N M x * (x ^ (-(1 / 2 : ℝ)) * (x ^ 2)⁻¹) -
                (3 / 2 : ℝ) * t * cutoffWindow N M x * x ^ (-(3 / 2 : ℝ)) * (x ^ 2)⁻¹ -
                2 * t * cutoffWindow N M x * (x ^ (-(1 / 2 : ℝ)) * (x ^ 3)⁻¹) := by ring
          _ = 3 * t * cutoffWindow' N M x * x ^ (-(5 / 2 : ℝ)) -
                (7 / 2 : ℝ) * cutoffWindow N M x * x ^ (-(3 / 2 : ℝ)) * (t * (x ^ 2)⁻¹) := by
              rw [hm1, hm2]; ring
      rw [h_id]
      have htri := abs_sub (3 * t * cutoffWindow' N M x * x ^ (-(5 / 2 : ℝ)))
        ((7 / 2 : ℝ) * cutoffWindow N M x * x ^ (-(3 / 2 : ℝ)) * φ'' x)
      have hφ''_nn : 0 ≤ φ'' x := by dsimp [φ'']; positivity
      have h_t1 : |3 * t * cutoffWindow' N M x * x ^ (-(5 / 2 : ℝ))| = g3w x := by
        dsimp [g3w]
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
          abs_of_nonneg ht.le, abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
      have h_t2 : |(7 / 2 : ℝ) * cutoffWindow N M x * x ^ (-(3 / 2 : ℝ)) * φ'' x| ≤
          (7 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 2 : ℝ)) * φ'' x := by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hw_nn)
          (Real.rpow_nonneg hx0.le _)) hφ''_nn)]
        have hx32 : x ^ (-(3 / 2 : ℝ)) ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hN_pos hx.1 (by norm_num)
        have hmul : cutoffWindow N M x * x ^ (-(3 / 2 : ℝ)) ≤ 1 * (N : ℝ) ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul hw_le1 hx32 (Real.rpow_nonneg hx0.le _) zero_le_one
        rw [one_mul] at hmul
        calc (7 / 2 : ℝ) * cutoffWindow N M x * x ^ (-(3 / 2 : ℝ)) * φ'' x
            = (7 / 2 : ℝ) * (cutoffWindow N M x * x ^ (-(3 / 2 : ℝ))) * φ'' x := by ring
          _ ≤ (7 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 2 : ℝ)) * φ'' x := by gcongr
      linarith
    have h4_le : |a x * (3 * φ'' x ^ 2)| / φ' x ^ 4 ≤ f4 x := by
      have hφ''_nn : 0 ≤ φ'' x := by dsimp [φ'']; positivity
      have ha_nn : 0 ≤ a x := mul_nonneg hw_nn (Real.rpow_nonneg hx0.le _)
      have hnum_eq : |a x * (3 * φ'' x ^ 2)| =
          3 * cutoffWindow N M x * x ^ (-(1 / 2 : ℝ)) * φ'' x * φ'' x := by
        rw [abs_of_nonneg (mul_nonneg ha_nn (mul_nonneg (by norm_num) (sq_nonneg _)))]
        dsimp [a]; ring
      have hφ4_eq : φ' x ^ 4 = |φ' x| ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      have hx12 : x ^ (-(1 / 2 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hN_pos hx.1 (by norm_num)
      have hφ''_le : φ'' x ≤ t * (N : ℝ) ^ (-2 : ℝ) := by
        dsimp [φ'']
        have hsq : (N : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hN_pos.le hx.1 2
        have hinv : (x ^ 2)⁻¹ ≤ ((N : ℝ) ^ 2)⁻¹ := inv_anti₀ (pow_pos hN_pos 2) hsq
        have hN2 : ((N : ℝ) ^ 2)⁻¹ = (N : ℝ) ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_neg hN_pos.le]; norm_num
        rw [div_eq_mul_inv, ← hN2]
        exact mul_le_mul_of_nonneg_left hinv ht.le
      have hcoeff : 3 * cutoffWindow N M x * x ^ (-(1 / 2 : ℝ)) * φ'' x ≤
          3 * t * (N : ℝ) ^ (-(5 / 2 : ℝ)) := by
        have hNpow : (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-2 : ℝ) =
            (N : ℝ) ^ (-(5 / 2 : ℝ)) := by
          rw [← Real.rpow_add hN_pos]; norm_num
        have hm1 : cutoffWindow N M x * x ^ (-(1 / 2 : ℝ)) ≤ 1 * (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul hw_le1 hx12 (Real.rpow_nonneg hx0.le _) zero_le_one
        rw [one_mul] at hm1
        calc 3 * cutoffWindow N M x * x ^ (-(1 / 2 : ℝ)) * φ'' x
            = 3 * (cutoffWindow N M x * x ^ (-(1 / 2 : ℝ))) * φ'' x := by ring
          _ ≤ 3 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * (t * (N : ℝ) ^ (-2 : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hm1 (by norm_num)) hφ''_le hφ''_nn
                (by positivity)
          _ = 3 * t * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-2 : ℝ)) := by ring
          _ = 3 * t * (N : ℝ) ^ (-(5 / 2 : ℝ)) := by rw [hNpow]
      rw [hnum_eq, hφ4_eq, mul_div_assoc]
      dsimp [f4]
      exact mul_le_mul_of_nonneg_right hcoeff (div_nonneg hφ''_nn (pow_nonneg (abs_nonneg _) 4))
    rw [show b₃ x = a₂ x / φ' x ^ 2 - (3 * a₁ x * φ'' x + a x * φ''' x) / φ' x ^ 3 +
        a x * (3 * φ'' x ^ 2) / φ' x ^ 4 by dsimp [b₃]; ring]
    have htri : |a₂ x / φ' x ^ 2 - (3 * a₁ x * φ'' x + a x * φ''' x) / φ' x ^ 3 +
          a x * (3 * φ'' x ^ 2) / φ' x ^ 4| ≤
        |a₂ x / φ' x ^ 2| + |(3 * a₁ x * φ'' x + a x * φ''' x) / φ' x ^ 3| +
          |a x * (3 * φ'' x ^ 2) / φ' x ^ 4| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    rw [abs_div, abs_div, abs_div, abs_of_nonneg (sq_nonneg (φ' x)), abs_pow,
      abs_of_nonneg (by positivity : 0 ≤ φ' x ^ 4)] at htri
    have ht1 : |a₂ x| / φ' x ^ 2 ≤ g2 x / D ^ 2 := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow D 2]
      exact mul_le_mul ha2_le hinv2 (inv_nonneg.mpr (sq_nonneg _)) ((abs_nonneg _).trans ha2_le)
    have ht2 : |3 * a₁ x * φ'' x + a x * φ''' x| / |φ' x| ^ 3 ≤ g3w x / D ^ 3 + f3 x := by
      have hdiv3 : (g3w x + (7 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 2 : ℝ)) * φ'' x) / |φ' x| ^ 3 =
          g3w x / |φ' x| ^ 3 + f3 x := by
        dsimp [f3]; ring
      have hg3w_div : g3w x / |φ' x| ^ 3 ≤ g3w x / D ^ 3 := by
        rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow D 3]
        exact mul_le_mul_of_nonneg_left hinv3 (by dsimp [g3w]; positivity)
      have hq := div_le_div_of_nonneg_right h3_split (pow_nonneg (abs_nonneg (φ' x)) 3)
      linarith
    linarith
  have hcr : ∀ p : ℝ, ContinuousOn (fun x : ℝ => x ^ p) (Set.Icc (N : ℝ) (M : ℝ)) :=
    fun p x hx => (Real.continuousAt_rpow_const x p
      (Or.inl (lt_of_lt_of_le hN_pos hx.1).ne')).continuousWithinAt
  have hφ'_cont : ContinuousOn φ' (Set.Icc (N : ℝ) (M : ℝ)) := fun x hx =>
    (hφ' x hx).continuousAt.continuousWithinAt
  have hφ''_cont : ContinuousOn φ'' (Set.Icc (N : ℝ) (M : ℝ)) := fun x hx =>
    (hφ'' x hx).continuousAt.continuousWithinAt
  have hpow_int : ∀ p : ℕ,
      IntervalIntegrable (fun x : ℝ => φ'' x / |φ' x| ^ p) volume N M := fun p =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le hNM_le).2
      ((hφ''_cont.div (hφ'_cont.abs.pow p)
        fun x hx => pow_ne_zero p (abs_ne_zero.mpr (hφ_ne x hx))).integrableOn_Icc)
  have hg2_cont : ContinuousOn g2 (Set.Icc (N : ℝ) (M : ℝ)) :=
    (((continuous_cutoffWindow'' N M).abs.continuousOn.mul (hcr _)).add
      ((continuous_cutoffWindow' N M).abs.continuousOn.mul (hcr _))).add
      ((continuousOn_const.mul (continuous_cutoffWindow N M).continuousOn).mul (hcr _))
  have hg3w_cont : ContinuousOn g3w (Set.Icc (N : ℝ) (M : ℝ)) :=
    (continuousOn_const.mul (continuous_cutoffWindow' N M).abs.continuousOn).mul (hcr _)
  have hi_b3 : IntervalIntegrable (fun x : ℝ => |b₃ x|) volume N M :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hNM_le).2 hb₃_cont.abs.integrableOn_Icc
  have hi_g2 : IntervalIntegrable g2 volume N M :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hNM_le).2 hg2_cont.integrableOn_Icc
  have hi_g3w : IntervalIntegrable g3w volume N M :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hNM_le).2 hg3w_cont.integrableOn_Icc
  have hi_f3 : IntervalIntegrable f3 volume N M :=
    (hpow_int 3).const_mul ((7 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 2 : ℝ)))
  have hi_f4 : IntervalIntegrable f4 volume N M :=
    (hpow_int 4).const_mul (3 * t * (N : ℝ) ^ (-(5 / 2 : ℝ)))
  have hmono : ∫ x in (N : ℝ)..(M : ℝ), |b₃ x| ≤
      (∫ x in (N : ℝ)..(M : ℝ), g2 x) / D ^ 2 +
      (∫ x in (N : ℝ)..(M : ℝ), g3w x) / D ^ 3 +
      (∫ x in (N : ℝ)..(M : ℝ), f3 x) +
      (∫ x in (N : ℝ)..(M : ℝ), f4 x) := by
    have hle := intervalIntegral.integral_mono_on hNM_le hi_b3
      ((((hi_g2.div_const (D ^ 2)).add (hi_g3w.div_const (D ^ 3))).add hi_f3).add hi_f4)
      hpt
    rw [intervalIntegral.integral_add
        ((hi_g2.div_const (D ^ 2)).add (hi_g3w.div_const (D ^ 3)) |>.add hi_f3) hi_f4,
      intervalIntegral.integral_add
        ((hi_g2.div_const (D ^ 2)).add (hi_g3w.div_const (D ^ 3))) hi_f3,
      intervalIntegral.integral_add (hi_g2.div_const (D ^ 2)) (hi_g3w.div_const (D ^ 3)),
      intervalIntegral.integral_div, intervalIntegral.integral_div] at hle
    exact hle
  have hg2_bnd : ∫ x in (N : ℝ)..(M : ℝ), g2 x ≤
      (15 / 4 : ℝ) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) + ((M : ℝ) - 1) ^ (-(1 / 2 : ℝ))) +
        (3 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 2 : ℝ)) + ((M : ℝ) - 1) ^ (-(3 / 2 : ℝ)) := by
    have hi_a : IntervalIntegrable (fun x : ℝ => |cutoffWindow'' N M x| * x ^ (-(1 / 2 : ℝ)))
        volume N M :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hNM_le).2
        (((continuous_cutoffWindow'' N M).abs.continuousOn.mul (hcr _)).integrableOn_Icc)
    have hi_b : IntervalIntegrable (fun x : ℝ => |cutoffWindow' N M x| * x ^ (-(3 / 2 : ℝ)))
        volume N M :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hNM_le).2
        (((continuous_cutoffWindow' N M).abs.continuousOn.mul (hcr _)).integrableOn_Icc)
    have hi_c : IntervalIntegrable (fun x : ℝ => cutoffWindow N M x * x ^ (-(5 / 2 : ℝ)))
        volume N M :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hNM_le).2
        (((continuous_cutoffWindow N M).continuousOn.mul (hcr _)).integrableOn_Icc)
    have hsp : ∫ x in (N : ℝ)..(M : ℝ), g2 x =
        (∫ x in (N : ℝ)..(M : ℝ), |cutoffWindow'' N M x| * x ^ (-(1 / 2 : ℝ))) +
        (∫ x in (N : ℝ)..(M : ℝ), |cutoffWindow' N M x| * x ^ (-(3 / 2 : ℝ))) +
        (3 / 4 : ℝ) * ∫ x in (N : ℝ)..(M : ℝ), cutoffWindow N M x * x ^ (-(5 / 2 : ℝ)) := by
      dsimp [g2]
      rw [intervalIntegral.integral_add (hi_a.add hi_b)
          (by simpa [mul_assoc] using hi_c.const_mul (3 / 4 : ℝ)),
        intervalIntegral.integral_add hi_a hi_b,
        show (fun x : ℝ => (3 / 4 : ℝ) * cutoffWindow N M x * x ^ (-(5 / 2 : ℝ))) =
          fun x => (3 / 4 : ℝ) * (cutoffWindow N M x * x ^ (-(5 / 2 : ℝ))) by funext x; ring,
        intervalIntegral.integral_const_mul]
    have b1 := integral_ramp_abs_mul_rpow_le hN hNM (continuous_cutoffWindow'' N M)
      (fun x h1 h2 => cutoffWindow''_eq_zero_mid hNM h1 h2)
      (integral_abs_cutoffWindow''_left hNM) (integral_abs_cutoffWindow''_right hNM)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have b2 := integral_ramp_abs_mul_rpow_le hN hNM (continuous_cutoffWindow' N M)
      (fun x h1 h2 => cutoffWindow'_eq_zero_mid hNM h1 h2)
      (integral_abs_cutoffWindow'_left hNM) (integral_abs_cutoffWindow'_right hNM)
      (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have b3 := integral_cutoffWindow_mul_rpow_le hN hNM (by norm_num : (1 : ℝ) < 5 / 2)
    norm_num at b3
    linarith
  have hg3w_bnd : ∫ x in (N : ℝ)..(M : ℝ), g3w x ≤
      3 * t * ((N : ℝ) ^ (-(5 / 2 : ℝ)) + ((M : ℝ) - 1) ^ (-(5 / 2 : ℝ))) := by
    have hsp : ∫ x in (N : ℝ)..(M : ℝ), g3w x =
        (3 * t) * ∫ x in (N : ℝ)..(M : ℝ), |cutoffWindow' N M x| * x ^ (-(5 / 2 : ℝ)) := by
      dsimp [g3w]
      rw [show (fun x : ℝ => 3 * t * |cutoffWindow' N M x| * x ^ (-(5 / 2 : ℝ))) =
          fun x => (3 * t) * (|cutoffWindow' N M x| * x ^ (-(5 / 2 : ℝ))) by funext x; ring,
        intervalIntegral.integral_const_mul]
    have b1 := integral_ramp_abs_mul_rpow_le hN hNM (continuous_cutoffWindow' N M)
      (fun x h1 h2 => cutoffWindow'_eq_zero_mid hNM h1 h2)
      (integral_abs_cutoffWindow'_left hNM) (integral_abs_cutoffWindow'_right hNM)
      (by norm_num : (0 : ℝ) ≤ 5 / 2)
    have hm1 := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ 3 * t)
    linarith
  have hf3_bnd : ∫ x in (N : ℝ)..(M : ℝ), f3 x ≤
      (7 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 2 : ℝ)) / D ^ 2 := by
    have hftc3 := integral_phi''_div_abs_phi'_pow_le hN_pos hNM_le hD hφ 3 (by decide)
    norm_num at hftc3
    have hsp : ∫ x in (N : ℝ)..(M : ℝ), f3 x =
        ((7 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 2 : ℝ))) *
          ∫ x in (N : ℝ)..(M : ℝ), (t / x ^ 2) / |2 * Real.pi * (k : ℝ) - t / x| ^ 3 := by
      dsimp [f3, φ'', φ']
      exact intervalIntegral.integral_const_mul _ _
    have hm := mul_le_mul_of_nonneg_left hftc3
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 2) (Real.rpow_nonneg hN_pos.le (-(3 / 2 : ℝ))))
    rw [hsp]
    exact hm.trans_eq (by ring)
  have hf4_bnd : ∫ x in (N : ℝ)..(M : ℝ), f4 x ≤
      t * (N : ℝ) ^ (-(5 / 2 : ℝ)) / D ^ 3 := by
    have hftc4 := integral_phi''_div_abs_phi'_pow_le hN_pos hNM_le hD hφ 4 (by decide)
    norm_num at hftc4
    have hsp : ∫ x in (N : ℝ)..(M : ℝ), f4 x =
        (3 * t * (N : ℝ) ^ (-(5 / 2 : ℝ))) *
          ∫ x in (N : ℝ)..(M : ℝ), (t / x ^ 2) / |2 * Real.pi * (k : ℝ) - t / x| ^ 4 := by
      dsimp [f4, φ'', φ']
      exact intervalIntegral.integral_const_mul _ _
    have hm := mul_le_mul_of_nonneg_left hftc4
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) ht.le)
        (Real.rpow_nonneg hN_pos.le (-(5 / 2 : ℝ))))
    rw [hsp]
    exact hm.trans_eq (by ring)
  have hg2_div := div_le_div_of_nonneg_right hg2_bnd (by positivity : 0 ≤ D ^ 2)
  have hg3_div := div_le_div_of_nonneg_right hg3w_bnd (by positivity : 0 ≤ D ^ 3)
  have hsum_eq :
      ((15 / 4 : ℝ) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) + ((M : ℝ) - 1) ^ (-(1 / 2 : ℝ)))
          + (3 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 2 : ℝ)) + ((M : ℝ) - 1) ^ (-(3 / 2 : ℝ))) / D ^ 2 +
        (3 * t * ((N : ℝ) ^ (-(5 / 2 : ℝ)) + ((M : ℝ) - 1) ^ (-(5 / 2 : ℝ)))) / D ^ 3 +
        (7 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 2 : ℝ)) / D ^ 2 +
        t * (N : ℝ) ^ (-(5 / 2 : ℝ)) / D ^ 3 =
      ((15 / 4 : ℝ) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) + ((M : ℝ) - 1) ^ (-(1 / 2 : ℝ)))
        + (13 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 2 : ℝ)) + ((M : ℝ) - 1) ^ (-(3 / 2 : ℝ))) / D ^ 2
      + t * (4 * (N : ℝ) ^ (-(5 / 2 : ℝ)) + 3 * ((M : ℝ) - 1) ^ (-(5 / 2 : ℝ))) / D ^ 3 := by
    ring
  linarith [hnorm_le, hmono, hg2_div, hg3_div, hf3_bnd, hf4_bnd]

end Hiary
