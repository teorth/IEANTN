/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Interval

/-!
# Büthe (7.1) on the closed interval `[59, 96]`

The unit-cell certificates in `Interval` suffice except on `[66, 67)`. There the
coarse quadrature upper bound for `li 67` is too large even if we subdivide the
cell. Instead we integrate a Taylor majorant for `(exp y - 1) / y` and use a
linear lower bound on `li 67 - li x` inside the cell.

After removing the pole from `1 / log t`, the corresponding correction to the
primitive is `log (log t) - log (t - 1)`. It is continuous even at `1`, where
Lean's convention `log 0 = 0` gives exactly the limiting value.
-/

namespace Buthe2016Repair.v1

open Real IEANTN ButheNumericsRiemannPi.v1.Dev
open MeasureTheory Set Filter Topology

private theorem log_correction_continuous :
    ContinuousAt (fun t : ℝ ↦ log (log t) - log (t - 1)) 1 := by
  rw [continuousAt_iff_punctured_nhds]
  simp only [log_one, sub_self, log_zero]
  have hs : Tendsto (slope log 1) (𝓝[≠] 1) (𝓝 1) := by
    simpa using (Real.hasDerivAt_log one_ne_zero).tendsto_slope
  refine Tendsto.congr' ?_ (show Tendsto (fun t ↦ log (slope log 1 t)) (𝓝[≠] 1) (𝓝 0) by
    simpa using hs.log one_ne_zero)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)]
    with t ht ht0
  have ht1 : t ≠ 1 := ht
  rw [slope_def_field, log_one, sub_zero,
    log_div (log_ne_zero_of_pos_of_ne_one ht0 ht1) (sub_ne_zero.mpr ht1)]

/-- Compare `li 67` with a primitive majorizing the derivative in logarithmic coordinates. -/
private theorem li_compare (P : ℝ → ℝ) (hP : Continuous P)
    (h : ∀ y : ℝ, -7 ≤ y → y ≤ 4.204695 → y ≠ 0 →
      ∃ d : ℝ, HasDerivAt P d y ∧ exp y / y ≤ d + 1 / y)
    (h67 : log 67 ≤ 4.204695) :
    li 67 ≤ P 4.204695 - P (-7) + log (4.204695 / 7) := by
  let A := exp (-7)
  let B := exp 4.204695
  have hA : 0 < A := exp_pos _
  have ha : A < 1 := exp_lt_one_iff.mpr (by norm_num)
  have hb : 67 ≤ B := (log_le_iff_le_exp (by norm_num)).mp h67
  have hB : 1 ≤ B := le_trans (by norm_num) hb
  let F := fun t : ℝ ↦ P (log t) + (log (log t) - log (t - 1))
  let G := fun t : ℝ ↦ ∫ u in Ioc 0 t, g u
  have hd : ∀ t ∈ Icc A B, t ≠ 1 →
      HasDerivAt F (deriv F t) t ∧ g t ≤ deriv F t := by
    intro t ht ht1
    have ht0 := hA.trans_le ht.1
    have hl := log_ne_zero_of_pos_of_ne_one ht0 ht1
    obtain ⟨d, hd, hle⟩ := h (log t)
      (by simpa [A] using log_le_log hA ht.1)
      (by simpa [B] using log_le_log ht0 ht.2) hl
    have htlog := Real.hasDerivAt_log ht0.ne'
    have hF : HasDerivAt F (d * t⁻¹ + (t⁻¹ / log t - 1 / (t - 1))) t :=
      (hd.comp t htlog).add ((htlog.log hl).sub
        (((hasDerivAt_id' t).sub_const 1).log (sub_ne_zero.mpr ht1)))
    rw [hF.deriv]
    refine ⟨hF, ?_⟩
    rw [exp_log ht0] at hle
    calc g t = (t / log t) * t⁻¹ - 1 / (t - 1) := by unfold g; field_simp
      _ ≤ (d + 1 / log t) * t⁻¹ - 1 / (t - 1) := by gcongr
      _ = _ := by ring
  have hc : ContinuousOn F (Icc A B) := by
    intro t ht
    rcases eq_or_ne t 1 with rfl | hne
    · exact ((hP.continuousAt.comp (continuousAt_log one_ne_zero)).add
        log_correction_continuous).continuousWithinAt
    · exact (hd t ht hne).1.continuousAt.continuousWithinAt
  have hcmp (a b : ℝ) (hla : A ≤ a) (hab : a ≤ b) (hub : b ≤ B)
      (hne : ∀ t ∈ Ioo a b, t ≠ 1) : G b - G a ≤ F b - F a := by
    have ha0 := (hA.trans_le hla).le
    have hg := (integrableOn_g b).mono_set (Ioc_subset_Ioc_left ha0)
    have hsub := Icc_subset_Icc hla hub
    have hd' (t : ℝ) (ht : t ∈ Ioo a b) := hd t (hsub (Ioo_subset_Icc_self ht)) (hne t ht)
    have hi := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab (hc.mono hsub)
      (g' := deriv F) (fun t ht ↦ (hd' t ht).1.hasDerivWithinAt)
      ((integrableOn_Icc_iff_integrableOn_Ioc (f := g)).mpr hg) (fun t ht ↦ (hd' t ht).2)
    rw [intervalIntegral.integral_of_le hab] at hi
    unfold G
    rw [← Ioc_union_Ioc_eq_Ioc ha0 hab,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (integrableOn_g a) hg,
      add_sub_cancel_left]
    exact hi
  have htotal : G B - G A ≤ F B - F A := by
    have hl := hcmp A 1 le_rfl ha.le hB (fun _ ht ↦ ht.2.ne)
    have hr := hcmp 1 B ha.le hB le_rfl (fun _ ht ↦ ht.1.ne')
    linarith only [hl, hr]
  -- On the discarded initial interval, `g ≤ 1` and `log (1 - A) ≤ -A`.
  have htail : G A ≤ A := by
    have hi := setIntegral_mono_on (integrableOn_g A)
      (integrableOn_const (C := (1 : ℝ)) (by simp)) measurableSet_Ioc
      (fun _ ht ↦ (g_mem_Icc ht.1).2)
    simpa [G, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hA.le] using hi
  have hlog : log (A - 1) ≤ -A := by
    rw [← neg_sub, log_neg_eq_log]
    linarith only [log_le_sub_one_of_pos (sub_pos.mpr ha)]
  refine (li_mono (by norm_num) hb).trans ?_
  rw [li_eq (le_trans (by norm_num) hb), log_div (by norm_num) (by norm_num)]
  change log (B - 1) + G B ≤ _
  have hla : log A = -7 := log_exp _
  have hlb : log B = 4.204695 := log_exp _
  simp only [F, hla, hlb, log_neg_eq_log] at htotal
  linarith only [htotal, htail, hlog]

private theorem log67 : 4.20469 ≤ log 67 ∧ log 67 ≤ 4.204695 := by
  have h := logRat_spec (a := 67) (b := 1) (by decide) (by decide) (by decide)
  rw [show logRat 67 1 = (4204692614, 4204692624) by decide +kernel] at h
  norm_num [SCALE] at h
  constructor <;> linarith

/-- Integrated Taylor majorant of `(exp y - 1) / y` on `[-7, log 67]`,
with a uniform bound on the remainder after division by `y`. -/
private noncomputable def major (y : ℝ) : ℝ :=
  (∑ k ∈ Finset.range 26, y ^ (k + 1) / ((k + 1 : ℝ) * (k + 1).factorial)) + y * 0.000002

private theorem major_deriv (y : ℝ) (hl : -7 ≤ y) (hu : y ≤ 4.204695) (hy : y ≠ 0) :
    ∃ d : ℝ, HasDerivAt major d y ∧ exp y / y ≤ d + 1 / y := by
  let D := ∑ k ∈ Finset.range 26, y ^ k / (k + 1).factorial
  refine ⟨D + 0.000002, ?_, ?_⟩
  · apply HasDerivAt.add _ (by simpa using (hasDerivAt_id' y).mul_const (0.000002 : ℝ))
    apply HasDerivAt.fun_sum
    intro k _
    convert (hasDerivAt_pow (k + 1) y).div_const ((k + 1 : ℝ) * (k + 1).factorial) using 1
    · rfl
    push_cast
    field_simp
  · have ha : |y| ≤ 7 := abs_le.mpr ⟨hl, by linarith⟩
    have hc : ‖(y : ℂ)‖ / ((27 : ℕ).succ : ℝ) ≤ 1 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      norm_num
      linarith
    have he : |exp y - ∑ k ∈ Finset.range 27, y ^ k / k.factorial| ≤
        |y| ^ 27 / (27 : ℕ).factorial * 2 := by
      convert Complex.exp_bound' hc using 1 <;> norm_cast
    have ht : |y| ^ 27 / (27 : ℕ).factorial * 2 ≤ 0.000002 * |y| := by
      rw [pow_succ, mul_div_right_comm, mul_right_comm]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg y)
      have hpow : |y| ^ 26 ≤ (7 : ℝ) ^ 26 := by gcongr
      norm_num [Nat.factorial] at hpow ⊢
      linarith only [hpow]
    have hh := (abs_div (exp y - ∑ k ∈ Finset.range 27, y ^ k / k.factorial) y).le.trans
      ((div_le_iff₀ (abs_pos.mpr hy)).mpr (he.trans ht))
    have hs : (∑ k ∈ Finset.range 27, y ^ k / k.factorial) = D * y + 1 := by
      rw [Finset.sum_range_succ']
      unfold D
      simp only [Finset.sum_mul, pow_succ, div_mul_eq_mul_div, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one]
    rw [hs, sub_div, add_div, mul_div_cancel_right₀ _ hy] at hh
    linarith only [(abs_le.mp hh).2]

private theorem major_bound : major 4.204695 - major (-7) + log (4.204695 / 7) ≤ 22.6523 := by
  have h := (logRat_spec (a := 7000000) (b := 4204695) (by decide) (by decide) (by decide)).1
  rw [show (logRat 7000000 4204695).1 = 509690329 by decide +kernel] at h
  rw [show (4.204695 : ℝ) / 7 = (7000000 / 4204695 : ℝ)⁻¹ by norm_num, Real.log_inv]
  norm_num [SCALE] at h
  norm_num [major, Finset.sum_range_succ, Nat.factorial]
  linarith

private theorem li67 : li 67 ≤ 22.6523 :=
  (li_compare major (by unfold major; fun_prop) major_deriv log67.2).trans major_bound

private theorem st10_ok : IStateValid 10 st10 := by
  rw [← chk_st10]
  exact initIState10_valid

/-- On the last cell before the jump at 67, bound `li x` backwards from the
right endpoint. Its slope is greater than the slope of the error envelope. -/
private theorem cell66 (hli : li 67 ≤ 22.6523) {x : ℝ} (hx : 66 ≤ x) (hu : x < 67) :
    |riemannPrimeCounting x - li x| ≤ √x * log x / (8 * π) := by
  have hs := runIntLoop_preserves 56 10 st10 le_rfl (by decide) st10_ok
  have hlo := (hs (by decide +kernel)).2.2.1
  rw [show (runIntLoop 10 56 st10).liLo = 22407236491 by decide +kernel] at hlo
  norm_num [SCALE] at hlo
  have hmid := midpoint_le_integral (a := x) (b := 67) (by linarith) hu.le
    ((log_le_log (by linarith) (by linarith : (x + 67) / 2 ≤ 67)).trans log67.2)
  rw [← li_sub_li (by linarith) hu.le] at hmid
  have hlog : 4.20469 - (67 - x) / 66 ≤ log x := by
    have hx0 : 0 < x := by linarith
    have h := log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 67) hx0)
    rw [log_div (by norm_num) hx0.ne', div_sub_one hx0.ne'] at h
    linarith [log67.1, div_le_div_of_nonneg_left (sub_nonneg.mpr hu.le) (by norm_num) hx]
  have hsqrt : 8.185 - (67 - x) ≤ √x := by
    apply (Real.le_sqrt (by linarith) (by linarith)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr hx)]
  rw [riemannPrimeCounting_eq_of_floor (n := 66) (by norm_num; exact hx) (by norm_num; exact hu),
    pistarScaled_spec (by decide), show pistarScaled 66 = 589974 by decide +kernel]
  refine le_trans (b := (8.185 - (67 - x)) * (4.20469 - (67 - x) / 66) / (8 * 3.1416)) ?_ ?_
  · norm_num [LCM11]
    rw [abs_of_nonpos (by linarith [li_mono (by norm_num) hx])]
    norm_num at hmid hli
    linarith only [sq_nonneg (67 - x), hu, hli, hmid]
  · exact div_le_div₀ (by have := log_nonneg (show 1 ≤ x by linarith); positivity)
      (mul_le_mul hsqrt hlog (by linarith) (sqrt_nonneg _)) (by positivity)
      (by linarith [Real.pi_lt_d4])

private theorem endpoint96 :
    |riemannPrimeCounting 96 - li 96| ≤ √96 * log 96 / (8 * π) := by
  obtain ⟨hlog, _, hlo, hhi, _, _, hp, _⟩ := st96_valid rfl
  norm_num [st96, SCALE] at hlog hlo hhi hp
  have hs : (9.79 : ℝ) ≤ √96 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  refine le_trans (b := 9.79 * 4.56 / (8 * 3.1416)) ?_ ?_
  · rw [show (96 : ℝ) = (↑(96 : ℕ) : ℝ) by norm_num, pistarScaled_spec (by decide), ← hp]
    norm_num [LCM11]
    apply abs_sub_le_iff.mpr
    constructor <;> linarith
  · exact div_le_div₀ (by positivity)
      (mul_le_mul hs (by linarith) (by norm_num) (sqrt_nonneg _)) (by positivity)
      (by linarith [Real.pi_lt_d4])

/-- Equation (7.1) holds unconditionally from `59` through `96`. -/
theorem before (x : ℝ) (hx : 59 ≤ x) (hu : x ≤ 96) :
    |riemannPrimeCounting x - li x| ≤ √x * log x / (8 * π) := by
  rcases hu.eq_or_lt with rfl | hu
  · exact endpoint96
  rcases lt_or_ge x 66 with h | h
  · have hs := runIntLoop_preserves 49 10 st10 le_rfl (by decide) st10_ok
    have hc : checkCells 59 7 (runIntLoop 10 49 st10) = true := by decide +kernel
    exact cells 7 (by decide) (by decide) hs hc (by norm_num; exact hx) (by norm_num; exact h)
  rcases lt_or_ge x 67 with h' | h'
  · exact cell66 li67 h h'
  have hs := runIntLoop_preserves 57 10 st10 le_rfl (by decide) st10_ok
  have hc : checkCells 67 29 (runIntLoop 10 57 st10) = true := by decide +kernel
  exact cells 29 (by decide) (by decide) hs hc (by norm_num; exact h') (by norm_num; exact hu)

end Buthe2016Repair.v1
