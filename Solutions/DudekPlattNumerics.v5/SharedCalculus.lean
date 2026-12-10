/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rahim Iqbal (AI-assisted)
-/
import IEANTN.Vocabulary.PrimeCounting
import IEANTN.Vocabulary.ErrorTerms
import Mathlib.NumberTheory.Chebyshev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Shared analytic & numerical machinery for Dudek–Platt routes (A, B1, B2)

Parameterized versions of the theta-to-pi partial summation, whole-range split-integral bounds,
logarithmic integral (`Li`) expansion, and monotonic classical-bound helpers.
Zero `sorry`; standard axioms only.
-/

namespace DudekPlattShared

open Real MeasureTheory Set Finset

noncomputable def thetaError (t : ℝ) : ℝ := Chebyshev.theta t - t

noncomputable def logIntegral (k : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ k

noncomputable def errorIntegral (x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..x, thetaError t / (t * Real.log t ^ 2)

noncomputable def S5 (x : ℝ) : ℝ :=
  x * ∑ k ∈ Finset.range 5, (Nat.factorial k : ℝ) / Real.log x ^ (k + 1)

noncomputable def A : ℝ :=
  1 / log 2 ^ 2 + 2 / log 2 ^ 3 + 6 / log 2 ^ 4 +
    24 / log 2 ^ 5 + 120 / log 2 ^ 6

noncomputable def A' : ℝ := 1 / log 2 + A

/-! ## Elementary log/exp helpers -/

theorem hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := by
  have := Real.log_two_gt_d9; linarith

theorem inv_log2_lt : (1 : ℝ) / Real.log 2 < 3 / 2 := by
  have hl0 : (0 : ℝ) < Real.log 2 := by linarith [hlog2_gt]
  rw [div_lt_iff₀ hl0]; linarith [hlog2_gt]

theorem exp_one_pow (n : ℕ) : Real.exp 1 ^ n = Real.exp (n : ℝ) := by
  have h : Real.exp ((n : ℝ) * 1) = Real.exp 1 ^ n := Real.exp_nat_mul 1 n
  simp only [mul_one] at h
  exact h.symm

theorem exp_neg_nat_le (t : ℕ) : Real.exp (-(t : ℝ)) ≤ 1 / 2 ^ t := by
  have h2exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h3exp : (2 : ℝ) ^ t ≤ Real.exp (t : ℝ) := by
    rw [← exp_one_pow t]; exact pow_le_pow_left₀ (by norm_num) h2exp t
  rw [Real.exp_neg, ← one_div]
  gcongr

theorem exp_ge_of_split (n : ℕ) (r en fr : ℝ) (hen0 : 0 ≤ en)
    (hen : en ≤ Real.exp 1) (hfr0 : 0 ≤ fr) (hfr : fr ≤ Real.exp r) :
    en ^ n * fr ≤ Real.exp ((n : ℝ) + r) := by
  rw [Real.exp_add, ← exp_one_pow n]
  exact mul_le_mul (pow_le_pow_left₀ hen0 hen n) hfr hfr0 (by positivity)

theorem exp_one_ge_d8 : (2.71828182 : ℝ) ≤ Real.exp 1 := by
  have he : (2.71828182 : ℝ) ≤ (∑ i ∈ range 12, (1 : ℝ) ^ i / (i.factorial : ℝ)) := by
    norm_num [Finset.sum_range_succ]
  exact le_trans he (Real.sum_le_exp_of_nonneg (by norm_num) 12)

theorem poly_exp_decreasing (n : ℕ) {c L0 L : ℝ} (hL0 : 0 < L0) (hc : (n : ℝ) / L0 ≤ c)
    (hL : L0 ≤ L) : L ^ n * Real.exp (-c * L) ≤ L0 ^ n * Real.exp (-c * L0) := by
  have hLpos : 0 < L := lt_of_lt_of_le hL0 hL
  have hratio_pos : (0 : ℝ) < L / L0 := div_pos hLpos hL0
  have hlog_ratio : Real.log (L / L0) ≤ L / L0 - 1 := Real.log_le_sub_one_of_pos hratio_pos
  have hlog_sub : Real.log L - Real.log L0 ≤ (L - L0) / L0 := by
    have heq : Real.log (L / L0) = Real.log L - Real.log L0 :=
      Real.log_div (ne_of_gt hLpos) (ne_of_gt hL0)
    have heq2 : L / L0 - 1 = (L - L0) / L0 := by field_simp
    linarith [hlog_ratio, heq, heq2]
  have hkey : (n : ℝ) * (Real.log L - Real.log L0) ≤ c * (L - L0) := by
    have hLsub_nonneg : (0 : ℝ) ≤ L - L0 := by linarith
    have hstep1 : (n : ℝ) * (Real.log L - Real.log L0) ≤ (n : ℝ) * ((L - L0) / L0) :=
      mul_le_mul_of_nonneg_left hlog_sub (Nat.cast_nonneg n)
    have hstep2 : (n : ℝ) * ((L - L0) / L0) ≤ c * (L - L0) := by
      have hmm := mul_le_mul_of_nonneg_right hc hLsub_nonneg
      calc (n : ℝ) * ((L - L0) / L0) = ((n : ℝ) / L0) * (L - L0) := by ring
        _ ≤ c * (L - L0) := hmm
    linarith
  have hrw : ∀ v : ℝ, 0 < v →
      Real.exp ((n : ℝ) * Real.log v - c * v) = v ^ n * Real.exp (-c * v) := by
    intro v hvpos
    have hsplit : (n : ℝ) * Real.log v - c * v = ((n : ℝ) * Real.log v) + (-c * v) := by ring
    rw [hsplit, Real.exp_add]
    congr 1
    rw [show (n : ℝ) * Real.log v = Real.log (v ^ n) from (Real.log_pow v n).symm]
    exact Real.exp_log (by positivity)
  have hexp_le : Real.exp ((n : ℝ) * Real.log L - c * L)
      ≤ Real.exp ((n : ℝ) * Real.log L0 - c * L0) := by
    apply Real.exp_le_exp.mpr; linarith [hkey]
  rw [hrw L hLpos, hrw L0 hL0] at hexp_le
  exact hexp_le

theorem A_nonneg : 0 ≤ A := by
  have : 0 < log (2 : ℝ) := log_pos (by norm_num)
  unfold A; positivity

theorem A'_nonneg : 0 ≤ A' := by
  have : 0 < log (2 : ℝ) := log_pos (by norm_num)
  unfold A'; linarith [A_nonneg, div_pos (by norm_num : (0 : ℝ) < 1) this]

theorem A_lt : A < 1600 := by
  have hl0 : (0 : ℝ) < Real.log 2 := by linarith [hlog2_gt]
  have hpos : (0 : ℝ) ≤ 1 / Real.log 2 := by positivity
  have hub := inv_log2_lt
  unfold A
  have h1 : (1 : ℝ) / Real.log 2 ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
    rw [show (1 : ℝ) / Real.log 2 ^ 2 = (1 / Real.log 2) ^ 2 by rw [div_pow]; ring]
    exact pow_le_pow_left₀ hpos hub.le 2
  have h2 : (2 : ℝ) / Real.log 2 ^ 3 ≤ 2 * (3 / 2 : ℝ) ^ 3 := by
    rw [show (2 : ℝ) / Real.log 2 ^ 3 = 2 * (1 / Real.log 2) ^ 3 by rw [div_pow]; ring]; gcongr
  have h3 : (6 : ℝ) / Real.log 2 ^ 4 ≤ 6 * (3 / 2 : ℝ) ^ 4 := by
    rw [show (6 : ℝ) / Real.log 2 ^ 4 = 6 * (1 / Real.log 2) ^ 4 by rw [div_pow]; ring]; gcongr
  have h4 : (24 : ℝ) / Real.log 2 ^ 5 ≤ 24 * (3 / 2 : ℝ) ^ 5 := by
    rw [show (24 : ℝ) / Real.log 2 ^ 5 = 24 * (1 / Real.log 2) ^ 5 by rw [div_pow]; ring]; gcongr
  have h5 : (120 : ℝ) / Real.log 2 ^ 6 ≤ 120 * (3 / 2 : ℝ) ^ 6 := by
    rw [show (120 : ℝ) / Real.log 2 ^ 6 = 120 * (1 / Real.log 2) ^ 6 by rw [div_pow]; ring]; gcongr
  have hfin : ((3 / 2 : ℝ) ^ 2 + 2 * (3 / 2 : ℝ) ^ 3 + 6 * (3 / 2 : ℝ) ^ 4 +
      24 * (3 / 2 : ℝ) ^ 5 + 120 * (3 / 2 : ℝ) ^ 6 : ℝ) < 1600 := by norm_num
  linarith [h1, h2, h3, h4, h5, hfin]

theorem A'_lt : A' < 1602 := by
  unfold A'
  linarith [inv_log2_lt, A_lt]

/-! ## Integration by parts for `logIntegral` and `IEANTN.Li` -/

lemma intervalIntegrable_logKernel (k : ℕ) {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t : ℝ ↦ 1 / log t ^ k) volume a b := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.mem_uIcc] at ht
  have ht1 : 1 < t := by rcases ht with ht | ht <;> linarith [ht.1, ht.2]
  have ht0 : t ≠ 0 := ne_of_gt (by linarith)
  have hl : log t ^ k ≠ 0 := pow_ne_zero _ (ne_of_gt (log_pos ht1))
  fun_prop

lemma intervalIntegrable_thetaKernel {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ Chebyshev.theta t / (t * log t ^ 2)) volume a b := by
  apply intervalIntegrable_iff.mpr
  apply (Chebyshev.integrableOn_theta_div_id_mul_log_sq (max a b)).mono_set
  intro t ht
  exact ⟨le_trans (le_min ha hb) ht.1.le, ht.2⟩

lemma intervalIntegrable_errorKernel {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ thetaError t / (t * log t ^ 2)) volume a b := by
  have hi := (intervalIntegrable_thetaKernel ha hb).sub
    (intervalIntegrable_logKernel 2 (by linarith : 1 < a) (by linarith : 1 < b))
  apply hi.congr
  intro t ht
  have ht0 : t ≠ 0 := by
    have := lt_of_le_of_lt (le_min ha hb) ht.1
    linarith
  dsimp [thetaError]
  field_simp

theorem primeCounting_eq_error {x : ℝ} (hx : 2 ≤ x) :
    IEANTN.primeCounting x = x / log x + logIntegral 2 x +
      thetaError x / log x + errorIntegral x := by
  have hs := Chebyshev.primeCounting_eq_theta_div_log_add_integral hx
  have hi := intervalIntegral.integral_sub
    (intervalIntegrable_thetaKernel (le_refl 2) hx)
    (intervalIntegrable_logKernel 2 (by norm_num : (1 : ℝ) < 2) (by linarith : 1 < x))
  have he : errorIntegral x =
      (∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * log t ^ 2)) - logIntegral 2 x := by
    rw [errorIntegral, logIntegral, ← hi]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht0 : t ≠ 0 := by rw [Set.uIcc_of_le hx] at ht; linarith [ht.1]
    dsimp [thetaError]
    field_simp
  dsimp [IEANTN.primeCounting]
  rw [he, hs]
  dsimp [thetaError]
  ring

lemma hasDerivAt_div_log_pow (k : ℕ) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun t : ℝ ↦ t / log t ^ (k + 1))
      (1 / log t ^ (k + 1) - (k + 1 : ℝ) / log t ^ (k + 2)) t := by
  have ht0 : t ≠ 0 := ne_of_gt (by linarith)
  have hl : log t ≠ 0 := ne_of_gt (log_pos ht)
  convert! (hasDerivAt_id t).div ((hasDerivAt_log ht0).pow (k + 1))
    (pow_ne_zero _ hl) using 1
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
  simp only [Pi.mul_apply, Pi.pow_apply, id_eq, pow_zero, one_mul]
  field_simp

theorem logIntegral_recurrence (k : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    logIntegral (k + 1) x = x / log x ^ (k + 1) - 2 / log 2 ^ (k + 1) +
      (k + 1 : ℝ) * logIntegral (k + 2) x := by
  have h1 : 1 < x := by linarith
  have hi1 := intervalIntegrable_logKernel (k + 1) (by norm_num : (1 : ℝ) < 2) h1
  have hi2 := (intervalIntegrable_logKernel (k + 2)
    (by norm_num : (1 : ℝ) < 2) h1).const_mul (k + 1 : ℝ)
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (2 : ℝ)) (b := x)
    (f := fun t : ℝ ↦ t / log t ^ (k + 1))
    (f' := fun t : ℝ ↦ 1 / log t ^ (k + 1) - (k + 1 : ℝ) / log t ^ (k + 2))
    (fun t ht ↦ hasDerivAt_div_log_pow k (by
      rw [Set.uIcc_of_le hx] at ht; linarith [ht.1]))
    (by simpa only [div_eq_mul_inv, one_mul] using hi1.sub hi2)
  rw [intervalIntegral.integral_sub hi1 (by
    simpa only [div_eq_mul_inv, one_mul] using hi2)] at hf
  simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul] at hf
  dsimp [logIntegral]
  simp only [div_eq_mul_inv, one_mul] at hf ⊢
  linarith

theorem mainTerm_identity {x : ℝ} (hx : 2 ≤ x) :
    x / log x + logIntegral 2 x =
      S5 x + 120 * x / log x ^ 6 + 720 * logIntegral 7 x - 2 * A := by
  have h2 := logIntegral_recurrence 1 hx
  have h3 := logIntegral_recurrence 2 hx
  have h4 := logIntegral_recurrence 3 hx
  have h5 := logIntegral_recurrence 4 hx
  have h6 := logIntegral_recurrence 5 hx
  norm_num at h2 h3 h4 h5 h6
  rw [h2, h3, h4, h5, h6]
  dsimp [S5, A]
  norm_num [Finset.sum_range_succ, Nat.factorial]
  ring

theorem primeCounting_expansion {x : ℝ} (hx : 2 ≤ x) :
    IEANTN.primeCounting x = S5 x + 120 * x / log x ^ 6 +
      720 * logIntegral 7 x - 2 * A + thetaError x / log x + errorIntegral x := by
  rw [primeCounting_eq_error hx, mainTerm_identity hx]

/-- Exact 6-step integration-by-parts expansion of `IEANTN.Li x = ∫₂ˣ dt / log t`. -/
theorem Li_expansion {x : ℝ} (hx : 2 ≤ x) :
    IEANTN.Li x = S5 x + 120 * x / log x ^ 6 + 720 * logIntegral 7 x - 2 * A' := by
  have hLi : IEANTN.Li x = logIntegral 1 x := by
    unfold IEANTN.Li logIntegral
    simp only [pow_one]
  have h1 := logIntegral_recurrence 0 hx
  norm_num at h1
  rw [hLi, h1]
  have hm := mainTerm_identity hx
  unfold A'
  have : x / log x - 2 / log 2 + logIntegral 2 x = (x / log x + logIntegral 2 x) - 2 / log 2 := by ring
  rw [this, hm]
  ring

/-! ## Integral bounds -/

lemma primeCounting_le_self {x : ℝ} (hx : 0 ≤ x) : IEANTN.primeCounting x ≤ x := by
  have hn (n : ℕ) : Nat.primeCounting n ≤ n := by
    rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Ioc_zero]
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  unfold IEANTN.primeCounting
  exact le_trans (by exact_mod_cast hn ⌊x⌋₊) (Nat.floor_le hx)

theorem theta_le_self_mul_log {t : ℝ} (ht : 2 ≤ t) :
    Chebyshev.theta t ≤ t * log t :=
  (Chebyshev.theta_le_pi_mul_log' t).trans
    (mul_le_mul_of_nonneg_right (primeCounting_le_self (by linarith)) (log_nonneg (by linarith)))

theorem abs_errorKernel_le_four {t : ℝ} (ht : 2 ≤ t) :
    |thetaError t / (t * log t ^ 2)| ≤ 4 := by
  have ht0 : 0 < t := by linarith
  have hl : (2 / 3 : ℝ) < log t :=
    lt_of_lt_of_le hlog2_gt (log_le_log (by norm_num) ht)
  have hl0 : 0 < log t := by linarith
  have he : |thetaError t| ≤ t * log t + t := by
    rw [thetaError]
    calc |Chebyshev.theta t - t| ≤ |Chebyshev.theta t| + |t| := abs_sub _ _
      _ ≤ t * log t + t := by
        rw [abs_of_nonneg (Chebyshev.theta_nonneg t), abs_of_pos ht0]
        exact add_le_add (theta_le_self_mul_log ht) le_rfl
  rw [abs_div, abs_of_pos (mul_pos ht0 (pow_pos hl0 2))]
  apply (div_le_iff₀ (mul_pos ht0 (pow_pos hl0 2))).mpr
  have hb : log t + 1 ≤ 4 * log t ^ 2 := by nlinarith [sq_nonneg (log t - 2 / 3)]
  nlinarith [mul_le_mul_of_nonneg_left hb ht0.le]

lemma integral_logKernel_le (k : ℕ) {a b : ℝ} (hab : a ≤ b) (ha : 1 < a) :
    (∫ t in a..b, 1 / log t ^ k) ≤ (b - a) / log a ^ k := by
  calc
    _ ≤ ∫ t in a..b, 1 / log a ^ k := by
      refine intervalIntegral.integral_mono_on hab
        (intervalIntegrable_logKernel k ha (lt_of_lt_of_le ha hab)) (by simp) ?_
      intro t ht
      have hlog : 0 < log a := log_pos ha
      have hlogs : log a ≤ log t := log_le_log (by linarith) ht.1
      gcongr
    _ = _ := by simp [div_eq_mul_inv]

lemma logIntegral_nonneg (k : ℕ) {x : ℝ} (hx : 2 ≤ x) : 0 ≤ logIntegral k x := by
  apply intervalIntegral.integral_nonneg hx
  intro t ht
  have : 0 ≤ log t := log_nonneg (by linarith [ht.1])
  positivity

theorem logIntegral_sqrt_bound (k : ℕ) {x : ℝ} (hx : 4 ≤ x) :
    logIntegral k x ≤ sqrt x / log 2 ^ k + 2 ^ k * x / log x ^ k := by
  have hs : 2 ≤ sqrt x := le_sqrt_of_sq_le (by norm_num; exact hx)
  have hsx : sqrt x ≤ x := (sqrt_le_left (by linarith)).mpr (by nlinarith)
  have hx0 : 0 < x := by linarith
  have hlog : 0 < log x := log_pos (by linarith)
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  unfold logIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := sqrt x)
    (intervalIntegrable_logKernel k (by norm_num) (by linarith))
    (intervalIntegrable_logKernel k (by linarith) (by linarith))]
  calc
    _ ≤ (sqrt x - 2) / log 2 ^ k + (x - sqrt x) / log (sqrt x) ^ k :=
      add_le_add (integral_logKernel_le k hs (by norm_num))
        (integral_logKernel_le k hsx (by linarith))
    _ ≤ sqrt x / log 2 ^ k + x / log (sqrt x) ^ k := by
      apply add_le_add
      · exact div_le_div_of_nonneg_right (by linarith) (pow_nonneg hlog2.le k)
      · exact div_le_div_of_nonneg_right (by linarith [sqrt_nonneg x])
          (pow_nonneg (log_nonneg (by linarith)) k)
    _ = _ := by rw [log_sqrt hx0.le, div_pow, div_div_eq_mul_div]; ring

theorem I7_bound {x : ℝ} (hx : 4 ≤ x) :
    logIntegral 7 x ≤ x / log x ^ 7 +
      7 * (sqrt x / log 2 ^ 8 + 256 * x / log x ^ 8) := by
  have hr := logIntegral_recurrence 6 (by linarith : 2 ≤ x)
  have hi := logIntegral_sqrt_bound 8 hx
  norm_num at hr hi
  have hpos : 0 ≤ 2 / log (2 : ℝ) ^ 7 := by positivity
  linarith

theorem abs_errorKernel_le_tail {s t K : ℝ} (hs : 2 ≤ s) (hst : s ≤ t)
    (hK : 0 ≤ K) (he : |thetaError t| ≤ K * t / log t ^ 5) :
    |thetaError t / (t * log t ^ 2)| ≤ K / log s ^ 7 := by
  have ht0 : 0 < t := by linarith
  have hslog : 0 < log s := log_pos (by linarith)
  have htlog : 0 < log t := log_pos (by linarith)
  have hl : log s ≤ log t := log_le_log (by linarith) hst
  rw [abs_div, abs_of_pos (mul_pos ht0 (pow_pos htlog 2))]
  calc
    _ ≤ (K * t / log t ^ 5) / (t * log t ^ 2) :=
      div_le_div_of_nonneg_right he (by positivity)
    _ = K / log t ^ 7 := by field_simp
    _ ≤ K / log s ^ 7 := by gcongr

theorem errorIntegral_split_bound
    {x s K : ℝ} (hs : 2 ≤ s) (hsx : s ≤ x) (hK : 0 ≤ K)
    (he : ∀ t ∈ Icc s x, |thetaError t| ≤ K * t / log t ^ 5) :
    |errorIntegral x| ≤ 4 * s + K * x / log s ^ 7 := by
  have hx : 2 ≤ x := hs.trans hsx
  have hi1 := intervalIntegrable_errorKernel (le_refl 2) hs
  have hi2 := intervalIntegrable_errorKernel hs hx
  have h1 : |∫ t in (2 : ℝ)..s, thetaError t / (t * log t ^ 2)| ≤ 4 * (s - 2) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (2 : ℝ)) (b := s) (C := (4 : ℝ))
      (f := fun t ↦ thetaError t / (t * log t ^ 2)) (fun t ht ↦ by
        rw [Set.uIoc_of_le hs] at ht
        simpa only [Real.norm_eq_abs] using abs_errorKernel_le_four ht.1.le)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs)] using hb
  have h2 : |∫ t in s..x, thetaError t / (t * log t ^ 2)| ≤
      (K / log s ^ 7) * (x - s) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := s) (b := x) (C := K / log s ^ 7)
      (f := fun t ↦ thetaError t / (t * log t ^ 2)) (fun t ht ↦ by
        rw [Set.uIoc_of_le hsx] at ht
        simpa only [Real.norm_eq_abs] using
          abs_errorKernel_le_tail hs ht.1.le hK (he t ⟨ht.1.le, ht.2⟩))
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hsx)] using hb
  unfold errorIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  calc
    _ ≤ |∫ t in (2 : ℝ)..s, thetaError t / (t * log t ^ 2)| +
        |∫ t in s..x, thetaError t / (t * log t ^ 2)| := abs_add_le _ _
    _ ≤ 4 * (s - 2) + (K / log s ^ 7) * (x - s) := add_le_add h1 h2
    _ ≤ 4 * s + K * x / log s ^ 7 := by
      have hpos : 0 ≤ K / log s ^ 7 := by
        have : 0 < log s := log_pos (by linarith)
        positivity
      calc
        _ ≤ 4 * s + (K / log s ^ 7) * x := by
          nlinarith [mul_nonneg hpos (show 0 ≤ s by linarith)]
        _ = _ := by ring

/-! ## Parameterized assembly theorems (theta route and Li route) -/

lemma normalize_error_majorant {L b K : ℝ} (hL : 0 < L) (hb : 0 < b) :
    L ^ 6 / exp L * (4 * exp (b * L) + K * exp L / log (exp (b * L)) ^ 7) =
      4 * L ^ 6 * exp (-(1 - b) * L) + K / (b ^ 7 * L) := by
  have hL0 := ne_of_gt hL
  have hb0 := ne_of_gt hb
  have he0 := ne_of_gt (exp_pos L)
  have hr : exp (b * L) / exp L = exp (-(1 - b) * L) := by
    rw [← exp_sub]; congr 1; ring
  rw [log_exp]
  calc
    _ = 4 * L ^ 6 * (exp (b * L) / exp L) + K / (b ^ 7 * L) := by field_simp
    _ = _ := by rw [hr]

lemma normalize_I7_majorant {L : ℝ} (hL : 0 < L) :
    L ^ 6 / exp L * (720 * (exp L / log (exp L) ^ 7 +
      7 * (sqrt (exp L) / log 2 ^ 8 + 256 * exp L / log (exp L) ^ 8))) =
      720 * (1 / L + 7 * (L ^ 6 * exp (-L / 2) / log 2 ^ 8 + 256 / L ^ 2)) := by
  have hL0 := ne_of_gt hL
  have he0 := ne_of_gt (exp_pos L)
  have hl0 : log (2 : ℝ) ≠ 0 := ne_of_gt (log_pos (by norm_num))
  have hr : exp (L / 2) / exp L = exp (-L / 2) := by
    rw [← exp_sub]; congr 1; ring
  rw [log_exp, ← exp_half]
  calc
    _ = 720 * (1 / L + 7 * (L ^ 6 * (exp (L / 2) / exp L) /
        log 2 ^ 8 + 256 / L ^ 2)) := by field_simp
    _ = _ := by rw [hr]

/-- General theta-to-pi assembly for any threshold `U`, split `b ∈ (0,1)`, and certified bounds. -/
theorem pi_two_sided_from_theta_certs
    {x U b aBound K D_ub I7_ub A_ub m_val M_val : ℝ}
    (hU : 4 ≤ U) (hb0 : 0 < b) (hb1 : b ≤ 1) (hbU : 2 ≤ b * U)
    (hx : exp U < x) (hK : 0 ≤ K)
    (hpoint : |thetaError x| ≤ aBound * x / log x ^ 5)
    (htail : ∀ t : ℝ, exp (b * log x) ≤ t → |thetaError t| ≤ K * t / log t ^ 5)
    (hD : 4 * log x ^ 6 * exp (-(1 - b) * log x) + K / (b ^ 7 * log x) < D_ub)
    (hI7 : 720 * (1 / log x + 7 * (log x ^ 6 * exp (-log x / 2) / log 2 ^ 8 + 256 / log x ^ 2)) < I7_ub)
    (hA : 2 * A * log x ^ 6 * exp (-log x) < A_ub)
    (hm : m_val ≤ 120 - aBound - D_ub - A_ub)
    (hM : 120 + aBound + D_ub + I7_ub ≤ M_val) :
    S5 x + m_val * (x / log x ^ 6) < IEANTN.primeCounting x ∧
      IEANTN.primeCounting x < S5 x + M_val * (x / log x ^ 6) := by
  have hx0 : 0 < x := lt_trans (exp_pos _) hx
  have hL : U < log x := by
    have := log_lt_log (exp_pos _) hx
    simpa only [log_exp] using this
  have hLpos : 0 < log x := by linarith
  have hL0 := ne_of_gt hLpos
  have hx4 : 4 ≤ x := by linarith [add_one_le_exp U]
  have hx2 : 2 ≤ x := by linarith
  have hq : 0 < log x ^ 6 / x := by positivity
  set L := log x
  have hexpL : exp L = x := exp_log hx0
  have hp : |L ^ 6 / x * (thetaError x / L)| ≤ aBound := by
    rw [abs_mul, abs_of_pos hq, abs_div, abs_of_pos hLpos]
    calc _ ≤ L ^ 6 / x * ((aBound * x / L ^ 5) / L) := by gcongr
      _ = aBound := by field_simp
  have hs2 : 2 ≤ exp (b * L) := by
    have : 2 ≤ b * L := by nlinarith
    linarith [add_one_le_exp (b * L)]
  have hsx : exp (b * L) ≤ x := by
    rw [← hexpL]; apply exp_le_exp.mpr; nlinarith
  have he : |L ^ 6 / x * errorIntegral x| < D_ub := by
    rw [abs_mul, abs_of_pos hq]
    have hb := errorIntegral_split_bound hs2 hsx hK (fun t ht ↦ htail t ht.1)
    calc L ^ 6 / x * |errorIntegral x|
        ≤ L ^ 6 / x * (4 * exp (b * L) + K * x / log (exp (b * L)) ^ 7) :=
          mul_le_mul_of_nonneg_left hb hq.le
      _ = L ^ 6 / exp L * (4 * exp (b * L) + K * exp L / log (exp (b * L)) ^ 7) := by rw [hexpL]
      _ = 4 * L ^ 6 * exp (-(1 - b) * L) + K / (b ^ 7 * L) := normalize_error_majorant hLpos hb0
      _ < D_ub := hD
  have hi : L ^ 6 / x * (720 * logIntegral 7 x) < I7_ub := by
    have hb := I7_bound hx4
    calc L ^ 6 / x * (720 * logIntegral 7 x)
        ≤ L ^ 6 / x * (720 * (x / log x ^ 7 + 7 * (sqrt x / log 2 ^ 8 + 256 * x / log x ^ 8))) := by
          gcongr
      _ = L ^ 6 / exp L * (720 * (exp L / log (exp L) ^ 7 +
          7 * (sqrt (exp L) / log 2 ^ 8 + 256 * exp L / log (exp L) ^ 8))) := by rw [hexpL]
      _ = 720 * (1 / L + 7 * (L ^ 6 * exp (-L / 2) / log 2 ^ 8 + 256 / L ^ 2)) :=
          normalize_I7_majorant hLpos
      _ < I7_ub := hI7
  have hi0 : 0 ≤ L ^ 6 / x * (720 * logIntegral 7 x) :=
    mul_nonneg hq.le (mul_nonneg (by norm_num) (logIntegral_nonneg 7 hx2))
  have ha : L ^ 6 / x * (2 * A) < A_ub := by
    have : L ^ 6 / x * (2 * A) = 2 * A * L ^ 6 * exp (-L) := by
      rw [← hexpL, exp_neg]; ring
    rw [this]; exact hA
  have ha0 : 0 ≤ L ^ 6 / x * (2 * A) := mul_nonneg hq.le (mul_nonneg (by norm_num) A_nonneg)
  have hn : L ^ 6 / x * (IEANTN.primeCounting x - S5 x) =
      120 + L ^ 6 / x * (720 * logIntegral 7 x) -
        L ^ 6 / x * (2 * A) + L ^ 6 / x * (thetaError x / L) +
        L ^ 6 / x * errorIntegral x := by
    rw [primeCounting_expansion hx2]
    change L ^ 6 / x * (S5 x + 120 * x / L ^ 6 + 720 * logIntegral 7 x - 2 * A +
        thetaError x / L + errorIntegral x - S5 x) = _
    field_simp
    ring
  rcases abs_le.mp hp with ⟨hp1, hp2⟩
  rcases abs_lt.mp he with ⟨he1, he2⟩
  have hnorm_lo : m_val < L ^ 6 / x * (IEANTN.primeCounting x - S5 x) := by linarith
  have hnorm_hi : L ^ 6 / x * (IEANTN.primeCounting x - S5 x) < M_val := by linarith
  have hinv : (L ^ 6 / x) * (x / L ^ 6) = 1 := by field_simp
  constructor
  · apply (mul_lt_mul_iff_right₀ hq).mp
    nlinarith [hnorm_lo, hinv]
  · apply (mul_lt_mul_iff_right₀ hq).mp
    nlinarith [hnorm_hi, hinv]

/-- Direct `Li`-to-`π` assembly (no Chebyshev `θ`, no partial summation, no error integral!). -/
theorem pi_two_sided_from_Li_certs
    {x U errBound I7_ub A'_ub m_val M_val : ℝ}
    (hU : 4 ≤ U) (hx : exp U < x)
    (herr : |IEANTN.primeCounting x - IEANTN.Li x| ≤ errBound * x / log x ^ 6)
    (hI7 : 720 * (1 / log x + 7 * (log x ^ 6 * exp (-log x / 2) / log 2 ^ 8 + 256 / log x ^ 2)) < I7_ub)
    (hA' : 2 * A' * log x ^ 6 * exp (-log x) < A'_ub)
    (hm : m_val ≤ 120 - errBound - A'_ub)
    (hM : 120 + errBound + I7_ub ≤ M_val) :
    S5 x + m_val * (x / log x ^ 6) < IEANTN.primeCounting x ∧
      IEANTN.primeCounting x < S5 x + M_val * (x / log x ^ 6) := by
  have hx0 : 0 < x := lt_trans (exp_pos _) hx
  have hL : U < log x := by
    have := log_lt_log (exp_pos _) hx
    simpa only [log_exp] using this
  have hLpos : 0 < log x := by linarith
  have hL0 := ne_of_gt hLpos
  have hx4 : 4 ≤ x := by linarith [add_one_le_exp U]
  have hx2 : 2 ≤ x := by linarith
  have hq : 0 < log x ^ 6 / x := by positivity
  set L := log x
  have hexpL : exp L = x := exp_log hx0
  have he : |L ^ 6 / x * (IEANTN.primeCounting x - IEANTN.Li x)| ≤ errBound := by
    rw [abs_mul, abs_of_pos hq]
    calc _ ≤ L ^ 6 / x * (errBound * x / L ^ 6) := by gcongr
      _ = errBound := by field_simp
  have hi : L ^ 6 / x * (720 * logIntegral 7 x) < I7_ub := by
    have hb := I7_bound hx4
    calc L ^ 6 / x * (720 * logIntegral 7 x)
        ≤ L ^ 6 / x * (720 * (x / log x ^ 7 + 7 * (sqrt x / log 2 ^ 8 + 256 * x / log x ^ 8))) := by
          gcongr
      _ = L ^ 6 / exp L * (720 * (exp L / log (exp L) ^ 7 +
          7 * (sqrt (exp L) / log 2 ^ 8 + 256 * exp L / log (exp L) ^ 8))) := by rw [hexpL]
      _ = 720 * (1 / L + 7 * (L ^ 6 * exp (-L / 2) / log 2 ^ 8 + 256 / L ^ 2)) :=
          normalize_I7_majorant hLpos
      _ < I7_ub := hI7
  have hi0 : 0 ≤ L ^ 6 / x * (720 * logIntegral 7 x) :=
    mul_nonneg hq.le (mul_nonneg (by norm_num) (logIntegral_nonneg 7 hx2))
  have ha : L ^ 6 / x * (2 * A') < A'_ub := by
    have : L ^ 6 / x * (2 * A') = 2 * A' * L ^ 6 * exp (-L) := by
      rw [← hexpL, exp_neg]; ring
    rw [this]; exact hA'
  have ha0 : 0 ≤ L ^ 6 / x * (2 * A') := mul_nonneg hq.le (mul_nonneg (by norm_num) A'_nonneg)
  have hn : L ^ 6 / x * (IEANTN.primeCounting x - S5 x) =
      120 + L ^ 6 / x * (720 * logIntegral 7 x) - L ^ 6 / x * (2 * A') +
        L ^ 6 / x * (IEANTN.primeCounting x - IEANTN.Li x) := by
    have hLi : IEANTN.Li x - S5 x = 120 * x / L ^ 6 + 720 * logIntegral 7 x - 2 * A' := by
      have h0 := Li_expansion hx2
      change IEANTN.Li x = S5 x + 120 * x / L ^ 6 + 720 * logIntegral 7 x - 2 * A' at h0
      linarith
    have hsplit : IEANTN.primeCounting x - S5 x =
        (IEANTN.Li x - S5 x) + (IEANTN.primeCounting x - IEANTN.Li x) := by ring
    rw [hsplit, hLi]
    field_simp
  rcases abs_le.mp he with ⟨he1, he2⟩
  have hnorm_lo : m_val < L ^ 6 / x * (IEANTN.primeCounting x - S5 x) := by linarith
  have hnorm_hi : L ^ 6 / x * (IEANTN.primeCounting x - S5 x) < M_val := by linarith
  have hinv : (L ^ 6 / x) * (x / L ^ 6) = 1 := by field_simp
  constructor
  · apply (mul_lt_mul_iff_right₀ hq).mp
    nlinarith [hnorm_lo, hinv]
  · apply (mul_lt_mul_iff_right₀ hq).mp
    nlinarith [hnorm_hi, hinv]

/-! ## Shared `f_R` monotonicity for Trudgian / MT-shaped `Eθ` bounds -/

noncomputable def C_trudgian : ℝ := Real.sqrt (8 / (17 * Real.pi))

theorem C_trudgian_nonneg : (0 : ℝ) ≤ C_trudgian := by unfold C_trudgian; positivity

theorem C_trudgian_lt : C_trudgian < 387031 / 1000000 := by
  have hpi := Real.pi_gt_d6
  unfold C_trudgian
  rw [show (387031 / 1000000 : ℝ) = Real.sqrt (((387031 : ℝ) / 1000000) ^ 2) from
    (Real.sqrt_sq (by norm_num)).symm]
  apply Real.sqrt_lt_sqrt (by positivity)
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 17 * Real.pi)]
  nlinarith [hpi]

noncomputable def f_R (R u : ℝ) : ℝ :=
  C_trudgian * Real.sqrt (Real.sqrt (u / R)) * Real.exp (-Real.sqrt (u / R)) * u ^ 5

theorem h_antitone {v1 v2 : ℝ} (hv1 : (21 : ℝ) / 2 ≤ v1) (hv2 : v1 ≤ v2) :
    Real.sqrt v2 * v2 ^ 10 * Real.exp (-v2) ≤ Real.sqrt v1 * v1 ^ 10 * Real.exp (-v1) := by
  have hv1pos : (0 : ℝ) < v1 := by linarith
  have hv2pos : (0 : ℝ) < v2 := lt_of_lt_of_le hv1pos hv2
  have hratio_pos : (0 : ℝ) < v2 / v1 := div_pos hv2pos hv1pos
  have hlog_ratio : Real.log (v2 / v1) ≤ v2 / v1 - 1 := Real.log_le_sub_one_of_pos hratio_pos
  have hlog_sub : Real.log v2 - Real.log v1 ≤ (v2 - v1) / v1 := by
    have heq : Real.log (v2 / v1) = Real.log v2 - Real.log v1 :=
      Real.log_div (ne_of_gt hv2pos) (ne_of_gt hv1pos)
    have heq2 : v2 / v1 - 1 = (v2 - v1) / v1 := by field_simp
    linarith [hlog_ratio, heq, heq2]
  have hkey : (21 : ℝ) / 2 * (Real.log v2 - Real.log v1) ≤ v2 - v1 := by
    have hstep1 : (21 : ℝ) / 2 * (Real.log v2 - Real.log v1) ≤ (21 / 2) * ((v2 - v1) / v1) :=
      mul_le_mul_of_nonneg_left hlog_sub (by norm_num)
    have hvsub_nonneg : (0 : ℝ) ≤ v2 - v1 := by linarith
    have hratio_le_one : (21 : ℝ) / 2 / v1 ≤ 1 := by rw [div_le_one hv1pos]; exact hv1
    have hstep2 : (21 : ℝ) / 2 * ((v2 - v1) / v1) ≤ v2 - v1 := by
      have hmm := mul_le_mul_of_nonneg_right hratio_le_one hvsub_nonneg
      calc (21 : ℝ) / 2 * ((v2 - v1) / v1) = (21 / 2 / v1) * (v2 - v1) := by ring
        _ ≤ 1 * (v2 - v1) := hmm
        _ = v2 - v1 := one_mul _
    linarith
  have hrw : ∀ v : ℝ, 0 < v →
      Real.exp ((21 : ℝ) / 2 * Real.log v - v) = Real.sqrt v * v ^ 10 * Real.exp (-v) := by
    intro v hvpos
    have hsplit : (21 : ℝ) / 2 * Real.log v - v
        = (Real.log v / 2 + 10 * Real.log v) + (-v) := by ring
    rw [hsplit, Real.exp_add, Real.exp_add]
    have e1 : Real.exp (Real.log v / 2) = Real.sqrt v := by
      rw [← Real.log_sqrt hvpos.le]
      exact Real.exp_log (Real.sqrt_pos.mpr hvpos)
    have e2 : Real.exp (10 * Real.log v) = v ^ 10 := by
      rw [show (10 : ℝ) * Real.log v = Real.log (v ^ 10) from (Real.log_pow v 10).symm]
      exact Real.exp_log (by positivity)
    rw [e1, e2]
  have hexp_le : Real.exp ((21 : ℝ) / 2 * Real.log v2 - v2)
      ≤ Real.exp ((21 : ℝ) / 2 * Real.log v1 - v1) := by
    apply Real.exp_le_exp.mpr; linarith [hkey]
  rw [hrw v1 hv1pos, hrw v2 hv2pos] at hexp_le
  exact hexp_le

theorem f_R_eq {R u : ℝ} (hR : 0 < R) (hu : 0 < u) :
    f_R R u = C_trudgian * R ^ 5 *
      (Real.sqrt (Real.sqrt (u / R)) * (Real.sqrt (u / R)) ^ 10 * Real.exp (-Real.sqrt (u / R))) := by
  unfold f_R
  set v := Real.sqrt (u / R)
  have hv2 : v ^ 2 = u / R := Real.sq_sqrt (by positivity)
  have hueq : u = R * v ^ 2 := by rw [hv2]; field_simp
  nth_rewrite 1 [hueq]
  ring

theorem f_R_antitone {R u1 u2 : ℝ} (hR : 0 < R) (hu1 : 441 * R / 4 ≤ u1) (hu2 : u1 ≤ u2) :
    f_R R u2 ≤ f_R R u1 := by
  have hu1pos : 0 < u1 := by nlinarith
  have hu2pos : 0 < u2 := lt_of_lt_of_le hu1pos hu2
  rw [f_R_eq hR hu1pos, f_R_eq hR hu2pos]
  have hCR5 : (0 : ℝ) ≤ C_trudgian * R ^ 5 := mul_nonneg C_trudgian_nonneg (pow_nonneg hR.le 5)
  apply mul_le_mul_of_nonneg_left _ hCR5
  have hv1ge : (21 : ℝ) / 2 ≤ Real.sqrt (u1 / R) := by
    rw [Real.le_sqrt' (by norm_num : (0 : ℝ) < 21 / 2)]
    rw [le_div_iff₀ hR]
    nlinarith
  have hv1v2 : Real.sqrt (u1 / R) ≤ Real.sqrt (u2 / R) := by
    apply Real.sqrt_le_sqrt; gcongr
  exact h_antitone hv1ge hv1v2

theorem rpow_quarter_eq_sqrt_sqrt {y : ℝ} (hy : 0 ≤ y) :
    y ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt y) := by
  rw [show (1 / 4 : ℝ) = 1 / 2 * (1 / 2) by norm_num, Real.rpow_mul hy, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow]

theorem theta_bound_of_classical {R : ℝ} (hR : 0 < R)
    (hC : IEANTN.HasClassicalBound IEANTN.Eθ C_trudgian (1 / 4 : ℝ) 1 R 149)
    {x u0 K : ℝ} (hu0 : 441 * R / 4 ≤ u0) (hx149 : 149 ≤ x) (hxu0 : u0 ≤ Real.log x)
    (hK : f_R R u0 ≤ K) :
    |thetaError x| ≤ K * x / Real.log x ^ 5 := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx149
  have hu0pos : 0 < u0 := by nlinarith
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hu0pos hxu0
  have hb : IEANTN.Eθ x ≤ IEANTN.admissibleBound C_trudgian (1 / 4 : ℝ) 1 R x := hC x hx149
  have hy0 : 0 ≤ Real.log x / R := by positivity
  have hrw : IEANTN.admissibleBound C_trudgian (1 / 4 : ℝ) 1 R x =
      C_trudgian * Real.sqrt (Real.sqrt (Real.log x / R)) * Real.exp (-Real.sqrt (Real.log x / R)) := by
    unfold IEANTN.admissibleBound
    rw [rpow_quarter_eq_sqrt_sqrt hy0, ← Real.sqrt_eq_rpow]
    ring_nf
  rw [hrw] at hb
  unfold IEANTN.Eθ at hb
  have htheta : |thetaError x| ≤ x * (C_trudgian * Real.sqrt (Real.sqrt (Real.log x / R)) *
      Real.exp (-Real.sqrt (Real.log x / R))) := by
    unfold thetaError
    rwa [div_le_iff₀ hx0, mul_comm] at hb
  have hfRle : f_R R (Real.log x) ≤ K := le_trans (f_R_antitone hR hu0 hxu0) hK
  have hrew : x * (C_trudgian * Real.sqrt (Real.sqrt (Real.log x / R)) *
      Real.exp (-Real.sqrt (Real.log x / R))) = f_R R (Real.log x) * x / Real.log x ^ 5 := by
    unfold f_R; field_simp
  have hle : f_R R (Real.log x) * x / Real.log x ^ 5 ≤ K * x / Real.log x ^ 5 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hfRle hx0.le) (by positivity)
  linarith [htheta, hrew ▸ hle]

end DudekPlattShared
