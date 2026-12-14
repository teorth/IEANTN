/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.NumberTheory.ZetaValues

/-!
# Digamma value and derivative at `s = 2`

Proves:
- `digamma_two`: `Complex.digamma 2 = ((1 - Real.eulerMascheroniConstant : ℝ) : ℂ)`
- `hasDerivAt_digamma_two`: `HasDerivAt Complex.digamma ((Real.pi ^ 2 / 6 - 1 : ℝ) : ℂ) 2`
-/

namespace ZetaLogDerivNegOneSol

open Complex Filter Topology Set

private theorem ofReal_ne_neg_nat {x : ℝ} (hx : 0 < x) (m : ℕ) : (x : ℂ) ≠ -(m : ℂ) := by
  intro h
  have hx' : x = -(m : ℝ) := by exact_mod_cast h
  have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

private theorem real_ne_neg_nat {x : ℝ} (hx : 0 < x) (m : ℕ) : x ≠ -(m : ℝ) := by
  have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

private theorem differentiableAt_real_Gamma_pos {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ Real.Gamma x :=
  Real.differentiableAt_Gamma (real_ne_neg_nat hx)

private theorem hasDerivAt_complex_of_real {f : ℂ → ℂ} {g : ℝ → ℝ} {g' s : ℝ}
    (hf : DifferentiableAt ℂ f s) (hg : HasDerivAt g g' s) (hfg : ∀ t : ℝ, f ↑t = ↑(g t)) :
    HasDerivAt f ↑g' s := by
  refine HasDerivAt.congr_deriv hf.hasDerivAt ?_
  rw [← (funext hfg ▸ hf.hasDerivAt.comp_ofReal.deriv :)]
  exact hg.ofReal_comp.deriv

/-- Real digamma `ψ_ℝ(x) = (log ∘ Γ)'(x)` on `(0, ∞)`. -/
noncomputable def realDigamma (x : ℝ) : ℝ :=
  deriv (Real.log ∘ Real.Gamma) x

private theorem realDigamma_eq_div {x : ℝ} (hx : 0 < x) :
    realDigamma x = deriv Real.Gamma x / Real.Gamma x := by
  have hpos := Real.Gamma_pos_of_pos hx
  have h := (Real.hasDerivAt_log hpos.ne').comp x (differentiableAt_real_Gamma_pos hx).hasDerivAt
  rw [realDigamma, h.deriv]
  ring

theorem digamma_ofReal {x : ℝ} (hx : 0 < x) :
    Complex.digamma (x : ℂ) = ((realDigamma x : ℝ) : ℂ) := by
  have hG : HasDerivAt Complex.Gamma ((deriv Real.Gamma x : ℝ) : ℂ) (x : ℂ) :=
    hasDerivAt_complex_of_real
      (Complex.differentiableAt_Gamma _ (ofReal_ne_neg_nat hx))
      (differentiableAt_real_Gamma_pos hx).hasDerivAt
      Complex.Gamma_ofReal
  rw [Complex.digamma_def, logDeriv_apply, hG.deriv, Complex.Gamma_ofReal, realDigamma_eq_div hx]
  push_cast
  ring

theorem realDigamma_monotoneOn : MonotoneOn realDigamma (Ioi 0) := by
  refine Real.convexOn_log_Gamma.monotoneOn_deriv fun x hx ↦ ?_
  have hpos := Real.Gamma_pos_of_pos hx
  exact (Real.hasDerivAt_log hpos.ne').comp x (differentiableAt_real_Gamma_pos hx).hasDerivAt
    |>.differentiableAt

theorem realDigamma_add_one {x : ℝ} (hx : 0 < x) :
    realDigamma (x + 1) = realDigamma x + x⁻¹ := by
  have h := Complex.digamma_apply_add_one (x : ℂ) (ofReal_ne_neg_nat hx)
  rw [show (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) by push_cast; ring] at h
  rw [digamma_ofReal (by linarith), digamma_ofReal hx] at h
  exact_mod_cast h

theorem realDigamma_add_nat {x : ℝ} (hx : 0 < x) (n : ℕ) :
    realDigamma (x + n) = realDigamma x + ∑ k ∈ Finset.range n, (x + k)⁻¹ := by
  have h := Complex.digamma_apply_add_nat (ofReal_ne_neg_nat hx) n
  rw [show (x : ℂ) + (n : ℂ) = ((x + n : ℝ) : ℂ) by push_cast; ring] at h
  rw [digamma_ofReal (by positivity), digamma_ofReal hx] at h
  exact_mod_cast h

theorem digamma_two :
    Complex.digamma 2 = ((1 - Real.eulerMascheroniConstant : ℝ) : ℂ) := by
  have h := Complex.digamma_nat_add_one 1
  simp only [Nat.cast_one, harmonic_succ, harmonic_zero, zero_add, inv_one, Rat.cast_one] at h
  have h2 : (1 : ℂ) + 1 = 2 := by norm_num
  rw [h2] at h
  rw [h]
  push_cast
  ring

theorem differentiableAt_digamma_two : DifferentiableAt ℂ Complex.digamma 2 := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {z : ℂ | 0 < z.re} := by simp
  have hG : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := fun z hz ↦
    (Complex.differentiableAt_Gamma z fun m hm ↦ by
      have hz' : 0 < z.re := hz
      have hre : z.re = -(m : ℝ) := by simpa using congr_arg Complex.re hm
      have hnn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith).differentiableWithinAt
  have hG' : DifferentiableAt ℂ (deriv Complex.Gamma) 2 :=
    (hG.deriv hopen).differentiableAt (hopen.mem_nhds h2)
  have hG0 : DifferentiableAt ℂ Complex.Gamma 2 :=
    (hG.differentiableAt (hopen.mem_nhds h2))
  have hne : Complex.Gamma 2 ≠ 0 := Complex.Gamma_ne_zero_of_re_pos h2
  have hfun : Complex.digamma = fun z ↦ deriv Complex.Gamma z / Complex.Gamma z := by
    ext z; simp [Complex.digamma_def, logDeriv_apply]
  rw [hfun]
  exact hG'.div hG0 hne

private theorem hasSum_shifted_zeta_two :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
  have h0 : HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have h1 := (hasSum_nat_add_iff' 2).mpr h0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, one_pow, div_one,
    zero_add] at h1
  exact h1.congr_fun fun k ↦ by push_cast; ring

private theorem summable_shifted_cube :
    Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2) ^ 3) := by
  have h : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 3) := by simp
  exact (summable_nat_add_iff 2).mpr h |>.congr fun k ↦ by push_cast; ring

private theorem realDigamma_diff_quot_eq {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    HasSum (fun k : ℕ ↦ 1 / ((2 + (k : ℝ)) * (2 + (k : ℝ) + h)))
      ((realDigamma (2 + h) - realDigamma 2) / h) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by positivity)]
  have hpart : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, 1 / ((2 + (k : ℝ)) * (2 + (k : ℝ) + h))) =
        (realDigamma (2 + h) - realDigamma 2) / h -
          (realDigamma (2 + n + h) - realDigamma (2 + n)) / h := by
    intro n
    have h1 := realDigamma_add_nat (by positivity : (0 : ℝ) < 2 + h) n
    have h2 := realDigamma_add_nat (by norm_num : (0 : ℝ) < 2) n
    have hsum : (∑ k ∈ Finset.range n, (2 + (k : ℝ))⁻¹) -
        (∑ k ∈ Finset.range n, (2 + h + (k : ℝ))⁻¹) =
        h * ∑ k ∈ Finset.range n, 1 / ((2 + (k : ℝ)) * (2 + (k : ℝ) + h)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have ha : (2 : ℝ) + k ≠ 0 := by positivity
      have hb : (2 : ℝ) + h + k ≠ 0 := by positivity
      have hc : (2 : ℝ) + k + h ≠ 0 := by positivity
      field_simp
      ring
    have hsub : realDigamma (2 + h) - realDigamma 2 =
        (realDigamma (2 + n + h) - realDigamma (2 + n)) +
        h * ∑ k ∈ Finset.range n, 1 / ((2 + (k : ℝ)) * (2 + (k : ℝ) + h)) := by
      have heq : (2 : ℝ) + h + n = 2 + n + h := by ring
      rw [heq] at h1
      linarith
    have hhne : h ≠ 0 := hh0.ne'
    field_simp [hhne] at hsub ⊢
    linarith
  simp_rw [hpart]
  have hrem_zero : Tendsto (fun n : ℕ ↦ (realDigamma (2 + n + h) - realDigamma (2 + n)) / h)
      atTop (nhds 0) := by
    refine squeeze_zero (g := fun n : ℕ ↦ ((2 : ℝ) + (n : ℝ))⁻¹ / h) (fun n ↦ ?_) (fun n ↦ ?_) ?_
    · refine div_nonneg (sub_nonneg.mpr ?_) hh0.le
      exact realDigamma_monotoneOn (show (0 : ℝ) < 2 + n by positivity)
        (show (0 : ℝ) < 2 + n + h by positivity) (by linarith)
    · have hle : realDigamma (2 + n + h) ≤ realDigamma (2 + n + 1) :=
        realDigamma_monotoneOn (show (0 : ℝ) < 2 + n + h by positivity)
          (show (0 : ℝ) < 2 + n + 1 by positivity) (by linarith)
      have hadd := realDigamma_add_one (by positivity : (0 : ℝ) < 2 + n)
      exact div_le_div_of_nonneg_right (by linarith) hh0.le
    · have h1 : Tendsto (fun n : ℕ ↦ ((2 : ℝ) + (n : ℝ))⁻¹ / h) atTop (nhds (0 / h)) := by
        refine Tendsto.div_const ?_ h
        exact tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
      simpa using h1
  simpa using tendsto_const_nhds.sub hrem_zero

theorem hasDerivAt_digamma_two :
    HasDerivAt Complex.digamma ((Real.pi ^ 2 / 6 - 1 : ℝ) : ℂ) 2 := by
  have hdiff := differentiableAt_digamma_two
  set L : ℂ := deriv Complex.digamma 2
  have hL : HasDerivAt Complex.digamma L 2 := hdiff.hasDerivAt
  -- Along the real axis, (digamma (2 + h) - digamma 2) / h → L as h → 0⁺.
  have hreal_slope : Tendsto (fun h : ℝ ↦ (Complex.digamma ((2 + h : ℝ) : ℂ) - Complex.digamma 2) / (h : ℂ))
      (nhdsWithin 0 (Ioi 0)) (nhds L) := by
    have hcomp : HasDerivAt (fun x : ℝ ↦ Complex.digamma (x : ℂ)) L 2 := by
      simpa using hL.comp_ofReal
    have hs := hcomp.tendsto_slope_zero_right
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp [div_eq_inv_mul]
  -- On the other hand, for h ∈ (0, 1), the real difference quotient lies in [S - h C, S].
  set S : ℝ := Real.pi ^ 2 / 6 - 1
  set C : ℝ := ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 2) ^ 3
  have hreal_lim : Tendsto (fun h : ℝ ↦ (realDigamma (2 + h) - realDigamma 2) / h)
      (nhdsWithin 0 (Ioi 0)) (nhds S) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun h : ℝ ↦ S - h * C) (h := fun _ : ℝ ↦ S) ?_ tendsto_const_nhds ?_ ?_
    · have : Tendsto (fun h : ℝ ↦ S - h * C) (nhdsWithin 0 (Ioi 0)) (nhds (S - 0 * C)) :=
        tendsto_const_nhds.sub (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0) |>.mul_const C)
      simpa using this
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with h ⟨hh0, hh1⟩
      have hs1 := realDigamma_diff_quot_eq hh0 hh1
      have hs2 := hasSum_shifted_zeta_two
      have hs3 : HasSum (fun k : ℕ ↦ h * (1 / ((k : ℝ) + 2) ^ 3)) (h * C) :=
        summable_shifted_cube.hasSum.mul_left h
      have hdiff_sum : HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 2) ^ 2 - h * (1 / ((k : ℝ) + 2) ^ 3))
          (S - h * C) := hs2.sub hs3
      refine hasSum_le (fun k ↦ ?_) hdiff_sum hs1
      have ha : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hb : (0 : ℝ) < 2 + (k : ℝ) + h := by positivity
      have hsub : 1 / ((k : ℝ) + 2) ^ 2 - 1 / ((2 + (k : ℝ)) * (2 + (k : ℝ) + h)) =
          h / (((k : ℝ) + 2) ^ 2 * (2 + (k : ℝ) + h)) := by
        field_simp
        ring
      have hle : h / (((k : ℝ) + 2) ^ 2 * (2 + (k : ℝ) + h)) ≤ h * (1 / ((k : ℝ) + 2) ^ 3) := by
        rw [mul_one_div]
        refine div_le_div_of_nonneg_left hh0.le (by positivity) ?_
        have : (k : ℝ) + 2 ≤ 2 + (k : ℝ) + h := by linarith
        nlinarith [sq_nonneg ((k : ℝ) + 2)]
      linarith
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with h ⟨hh0, hh1⟩
      have hs1 := realDigamma_diff_quot_eq hh0 hh1
      have hs2 := hasSum_shifted_zeta_two
      refine hasSum_le (fun k ↦ ?_) hs1 hs2
      have ha : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      have : (k : ℝ) + 2 ≤ 2 + (k : ℝ) + h := by linarith
      nlinarith
  have hcomplex_lim : Tendsto (fun h : ℝ ↦ (Complex.digamma ((2 + h : ℝ) : ℂ) - Complex.digamma 2) / (h : ℂ))
      (nhdsWithin 0 (Ioi 0)) (nhds (S : ℂ)) := by
    have hcast : Tendsto (fun h : ℝ ↦ (((realDigamma (2 + h) - realDigamma 2) / h : ℝ) : ℂ))
        (nhdsWithin 0 (Ioi 0)) (nhds (S : ℂ)) :=
      (Complex.continuous_ofReal.tendsto S).comp hreal_lim
    refine hcast.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : (0 : ℝ) < h := hh
    rw [digamma_ofReal (by linarith : (0 : ℝ) < 2 + h),
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, digamma_ofReal (by norm_num)]
    push_cast
    ring
  have hEq : L = (S : ℂ) := tendsto_nhds_unique hreal_slope hcomplex_lim
  rwa [hEq] at hL

end ZetaLogDerivNegOneSol
