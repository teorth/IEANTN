/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rahim Iqbal (AI-assisted)
-/
import IEANTN.Vocabulary.PrimeCounting
import IEANTN.Vocabulary.ErrorTerms
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Logarithmic integral (`Li`) asymptotic expansion and explicit remainder bounds

Elementary six-step integration-by-parts expansion of `IEANTN.Li x = ∫₂ˣ dt / log t`, together
with explicit bounds on the remainder integral `I₇(x) = ∫₂ˣ dt / (log t)⁷` and the boundary
constant `A'`, carrying an explicit `|π(x) − Li(x)|` bound directly into a two-sided `π(x)` bound
around the fifth partial sum `S₅(x)`.
-/

namespace DudekPlattV5Li

open Real MeasureTheory Set Finset

noncomputable def logIntegral (k : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ k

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

/-- Exact six-step integration-by-parts expansion of `IEANTN.Li x = ∫₂ˣ dt / log t`. -/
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
  have : x / log x - 2 / log 2 + logIntegral 2 x =
      (x / log x + logIntegral 2 x) - 2 / log 2 := by ring
  rw [this, hm]
  ring

/-! ## Remainder integral bounds and direct `Li`-to-`π` assembly -/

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

/-- Direct `Li`-to-`π` assembly (no Chebyshev `θ`, no partial summation, no error integral). -/
theorem pi_two_sided_from_Li_certs
    {x U errBound I7_ub A'_ub m_val M_val : ℝ}
    (hU : 4 ≤ U) (hx : exp U < x)
    (herr : |IEANTN.primeCounting x - IEANTN.Li x| ≤ errBound * x / log x ^ 6)
    (hI7 : 720 * (1 / log x + 7 * (log x ^ 6 * exp (-log x / 2) / log 2 ^ 8 + 256 / log x ^ 2)) <
      I7_ub)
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
        ≤ L ^ 6 / x * (720 * (x / log x ^ 7 + 7 * (sqrt x / log 2 ^ 8 + 256 * x / log x ^ 8))) :=
          by gcongr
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

end DudekPlattV5Li
