/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bassem Abi-Farah
-/
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import LeanCert.Tactic.LeanCert
import IEANTN.Nodes.ZetaLogDerivValues.v1.Conclusions
import Partial

/-!
# `ζ'/ζ(2) = -0.5699609931…`

## Route

1. `ζ(2) = π²/6` — Mathlib's `riemannZeta_two`.
2. `ζ'(2) = -S`, `S = ∑ log n / n²` — Mathlib's `LSeries_deriv` for the constant sequence `1`,
   moved to `riemannZeta` on the half-plane `re s > 1` the way Mathlib proves
   `LSeries_vonMangoldt_eq_deriv_riemannZeta_div`.
3. `S = P + T`, `P = ∑_{n ≤ 2000} log n / n²`, `T` the tail.
4. `f x = log x / x²` is antitone on `[3, ∞)`, so Mathlib's integral test gives
   `G(2001) ≤ T ≤ G(2000)` with `G a = ∫_a^∞ f = (log a + 1)/a`.
5. `P` comes from `Partial.partial_bounds`: kernel-checked factorisations plus the 303
   LeanCert brackets of `LogTable`.
6. `π` from `Real.pi_gt_d20` / `Real.pi_lt_d20`, giving
   `ζ'/ζ(2) ∈ [-0.5699615707, -0.5699604159]`, inside `[-0.569962, -0.569960]`.

Every numeral below is reproduced by `scripts/certificate_logDeriv_two.py`.
-/

namespace ZetaLogDerivValues.v1.Two

open Complex LSeries Real MeasureTheory Set Filter Topology

/-- `f x = log x / x²`. -/
noncomputable abbrev f (x : ℝ) : ℝ := Real.log x / x ^ 2

/-- The real Dirichlet series `S = ∑ log n / n²`. -/
noncomputable def S : ℝ := ∑' n : ℕ, Real.log n / (n : ℝ) ^ 2

/-! ### Steps 1–2: the analytic reduction -/

/-- `ζ'(2) = -LSeries (logMul 1) 2`. -/
lemma deriv_riemannZeta_two_eq : deriv riemannZeta 2 = -LSeries (logMul 1) 2 := by
  have h2 : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have hEq : deriv (LSeries 1) 2 = deriv riemannZeta 2 := by
    refine Filter.EventuallyEq.deriv_eq <| Filter.eventuallyEq_iff_exists_mem.mpr ?_
    exact ⟨{z | 1 < z.re}, (isOpen_lt continuous_const continuous_re).mem_nhds h2,
      fun _ hz ↦ LSeries_one_eq_riemannZeta hz⟩
  rw [← hEq, LSeries_deriv]
  rw [LSeries.abscissaOfAbsConv_one]
  exact_mod_cast h2

/-- `LSeries (logMul 1) 2 = S`. -/
lemma LSeries_logMul_one_two : LSeries (logMul 1) 2 = (S : ℂ) := by
  rw [S, Complex.ofReal_tsum]
  unfold LSeries
  congr 1; ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [term_of_ne_zero hn]
    simp only [logMul, Pi.one_apply, mul_one]
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]
    push_cast
    rfl

/-- `ζ'/ζ(2) = -6 S / π²`. -/
lemma logDeriv_two_eq : deriv riemannZeta 2 / riemannZeta 2 = ((-6 * S / π ^ 2 : ℝ) : ℂ) := by
  rw [deriv_riemannZeta_two_eq, LSeries_logMul_one_two, riemannZeta_two]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-! ### Step 4: the tail -/

lemma e_le_three : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le

lemma antitoneOn_f : AntitoneOn f (Ici 3) := by
  intro x hx y hy hxy
  have hx' : Real.exp 1 ≤ x := e_le_three.trans hx
  have hy' : Real.exp 1 ≤ y := e_le_three.trans hy
  have h1 : Real.log y / y ≤ Real.log x / x := log_div_self_antitoneOn hx' hy' hxy
  have hx0 : 0 < x := by linarith [mem_Ici.mp hx]
  have hy0 : 0 < y := by linarith [mem_Ici.mp hy]
  have hlogy : 0 ≤ Real.log y / y :=
    div_nonneg (Real.log_nonneg (by linarith [mem_Ici.mp hy])) hy0.le
  have h2 : 1 / y ≤ 1 / x := one_div_le_one_div_of_le hx0 hxy
  have : Real.log y / y * (1 / y) ≤ Real.log x / x * (1 / x) :=
    mul_le_mul h1 h2 (by positivity) (le_trans hlogy h1)
  have ex : ∀ z : ℝ, f z = Real.log z / z * (1 / z) := fun z ↦ by simp only [f]; ring
  rw [ex, ex]; exact this

/-- Primitive `F x = -(log x + 1)/x` of `f` on `x > 0`. -/
lemma hasDerivAt_F (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t ↦ -(Real.log t + 1) / t) (f x) x := by
  have h1 : HasDerivAt (fun t ↦ -(Real.log t + 1)) (-(x⁻¹)) x :=
    ((Real.hasDerivAt_log hx.ne').add_const 1).neg
  have h : HasDerivAt (fun t ↦ -(Real.log t + 1) / t)
      ((-(x⁻¹) * x - (-(Real.log x + 1)) * 1) / x ^ 2) x :=
    h1.div (hasDerivAt_id' x) hx.ne'
  convert h using 1
  field_simp
  ring

lemma tendsto_F : Tendsto (fun t : ℝ ↦ -(Real.log t + 1) / t) atTop (𝓝 0) := by
  have h1 := tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun t : ℝ ↦ 1 / t) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
  have := (h1.add h2).neg
  simp only [pow_one, one_mul, add_zero, neg_zero] at this
  refine this.congr' (eventually_gt_atTop 0 |>.mono fun t ht ↦ ?_)
  field_simp

lemma integrableOn_f (a : ℝ) (ha : 1 ≤ a) : IntegrableOn f (Ioi a) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun x hx ↦ hasDerivAt_F x (by linarith [mem_Ici.mp hx]))
    (fun x hx ↦ div_nonneg (Real.log_nonneg (by linarith [mem_Ioi.mp hx])) (by positivity))
    tendsto_F

/-- `∫_a^∞ log x / x² = (log a + 1)/a`. -/
lemma integral_f_Ioi (a : ℝ) (ha : 1 ≤ a) : ∫ x in Ioi a, f x = (Real.log a + 1) / a := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x hx ↦ hasDerivAt_F x (by linarith [mem_Ici.mp hx])) (integrableOn_f a ha) tendsto_F]
  ring

lemma nonneg_f (t : ℝ) (ht : 1 ≤ t) : 0 ≤ f t :=
  div_nonneg (Real.log_nonneg ht) (by positivity)

lemma summable_f : Summable (fun n : ℕ ↦ f n) :=
  AntitoneOn.summable_of_integrableOn_Ioi (N := 3) (by exact_mod_cast antitoneOn_f)
    (by exact_mod_cast integrableOn_f 3 (by norm_num))
    (fun t ht ↦ nonneg_f t (by have := mem_Ioi.mp ht; push_cast at this; linarith))

/-- The tail between the two integrals. -/
lemma tail_bounds :
    (Real.log 2001 + 1) / 2001 ≤ ∑' n : ℕ, f ((n + 2001 : ℕ) : ℝ) ∧
    ∑' n : ℕ, f ((n + 2001 : ℕ) : ℝ) ≤ (Real.log 2000 + 1) / 2000 := by
  constructor
  · have h := AntitoneOn.integral_le_tsum_comp_add (f := f) 2001
      (antitoneOn_f.mono (Ici_subset_Ici.mpr (by norm_num))) summable_f
      (fun t ht ↦ nonneg_f t (by have := mem_Ioi.mp ht; push_cast at this; linarith))
    rw [show ((2001 : ℕ) : ℝ) = 2001 by norm_num, integral_f_Ioi 2001 (by norm_num)] at h
    exact h
  · have h := AntitoneOn.tsum_comp_add_le_integral (f := f) 2000
      (antitoneOn_f.mono (Ici_subset_Ici.mpr (by norm_num)))
      (integrableOn_f _ (by norm_num))
      (fun t ht ↦ nonneg_f t (by have := mem_Ioi.mp ht; push_cast at this; linarith))
    rw [show ((2000 : ℕ) : ℝ) = 2000 by norm_num, integral_f_Ioi 2000 (by norm_num)] at h
    simpa only [add_assoc] using h

/-! ### Steps 5–6: assembly -/

lemma log_2001_ge : (7601402334 : ℝ) / 1000000000 ≤ Real.log 2001 := by
  leancert (trust := kernel)

lemma log_2000_le : Real.log 2000 ≤ (7600902460 : ℝ) / 1000000000 := by
  leancert (trust := kernel)

/-- `S ∈ [0.937547304, 0.937549205]`. -/
lemma S_bounds : (937547304 : ℝ) / 10 ^ 9 ≤ S ∧ S ≤ (937549205 : ℝ) / 10 ^ 9 := by
  have hsplit : S = ∑ n ∈ Finset.range 2001, f n + ∑' n : ℕ, f ((n + 2001 : ℕ) : ℝ) :=
    (summable_f.sum_add_tsum_nat_add 2001).symm
  obtain ⟨hP1, hP2⟩ := Partial.partial_bounds
  obtain ⟨hT1, hT2⟩ := tail_bounds
  have h1 := log_2001_ge
  have h2 := log_2000_le
  have hP1' : (933248752905 : ℝ) / 10 ^ 12 ≤ ∑ n ∈ Finset.range 2001, f n := hP1
  have hP2' : ∑ n ∈ Finset.range 2001, f n ≤ (933248753178 : ℝ) / 10 ^ 12 := hP2
  rw [hsplit]
  constructor <;> linarith

/-- `ζ'/ζ(2) = -0.569961 ± 10⁻⁶`. -/
theorem logDeriv_two : ZetaLogDerivValues.v1.logDeriv_two := by
  refine ⟨-6 * S / π ^ 2, ?_, logDeriv_two_eq⟩
  obtain ⟨hS1, hS2⟩ := S_bounds
  have hπ1 := Real.pi_gt_d20
  have hπ2 := Real.pi_lt_d20
  have hπ0 : 0 < π ^ 2 := by positivity
  have hsq1 : (3.14159265358979323846 : ℝ) ^ 2 ≤ π ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hπ1.le 2
  have hsq2 : π ^ 2 ≤ (3.14159265358979323847 : ℝ) ^ 2 :=
    pow_le_pow_left₀ Real.pi_pos.le hπ2.le 2
  have hc : -6 * S / π ^ 2 - (-0.569961) = (0.569961 * π ^ 2 - 6 * S) / π ^ 2 := by
    field_simp
    ring
  rw [IEANTN.margin, pow_zero, one_mul, hc, abs_div, abs_of_pos hπ0, div_le_iff₀ hπ0, abs_le]
  constructor <;> nlinarith

end ZetaLogDerivValues.v1.Two
