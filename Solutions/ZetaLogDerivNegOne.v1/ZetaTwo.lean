/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import LogBounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Derivatives of `riemannZeta` at `s = 2` and certified rational brackets

Connects `deriv riemannZeta 2` and `deriv (deriv riemannZeta) 2` to the real series
`S1 = ∑' n, log n / n^2` and `S2 = ∑' n, (log n)^2 / n^2`, proves an integral-free convex
trapezoid/midpoint tail theorem by pure antiderivative telescoping, and certifies tight
rational brackets for `S1` and `S2`.
-/

namespace ZetaLogDerivNegOneSol

open Real Complex Filter Topology Set

/-- `S1 = ∑_{n ≥ 1} (log n) / n^2 = -ζ'(2)`. -/
noncomputable def S1 : ℝ := ∑' n : ℕ, Real.log (n : ℝ) / (n : ℝ) ^ 2

/-- `S2 = ∑_{n ≥ 1} (log n)^2 / n^2 = ζ''(2)`. -/
noncomputable def S2 : ℝ := ∑' n : ℕ, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2

/-! ### 1. L-series derivatives of `riemannZeta` at `s = 2` -/

private lemma riemannZeta_eventuallyEq_LSeries :
    riemannZeta =ᶠ[nhds (2 : ℂ)] LSeries 1 := by
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by simp
  filter_upwards [hopen.mem_nhds hmem] with s hs
  exact (LSeries_one_eq_riemannZeta hs).symm

private lemma abscissa_one_lt_two : LSeries.abscissaOfAbsConv 1 < ((2 : ℂ).re : EReal) := by
  rw [LSeries.abscissaOfAbsConv_one]
  exact_mod_cast (by norm_num : (1 : ℝ) < (2 : ℂ).re)

private lemma summable_log_div_sq : Summable (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ 2) := by
  have hc : LSeriesSummable (LSeries.logMul 1) 2 :=
    LSeriesSummable_logMul_of_lt_re abscissa_one_lt_two
  have hnorm : Summable (fun n : ℕ ↦ ‖LSeries.term (LSeries.logMul 1) 2 n‖) := hc.norm
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hnorm
  · cases n with
    | zero => simp
    | succ k => exact div_nonneg (Real.log_nonneg (by norm_cast; omega)) (by positivity)
  · cases n with
    | zero => simp
    | succ k =>
      have hk : k + 1 ≠ 0 := Nat.succ_ne_zero k
      simp only [LSeries.term_of_ne_zero hk, LSeries.logMul, Pi.one_apply, mul_one,
        Complex.cpow_ofNat, norm_div, norm_pow, Complex.norm_natCast]
      have hlog : ‖Complex.log ((k + 1 : ℕ) : ℂ)‖ = Real.log ((k + 1 : ℕ) : ℝ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity), Complex.norm_real,
          Real.norm_of_nonneg (Real.log_nonneg (by norm_cast; omega))]
      rw [hlog]

private lemma summable_log_sq_div_sq :
    Summable (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
  have hc : LSeriesSummable (LSeries.logMul (LSeries.logMul 1)) 2 := by
    refine LSeriesSummable_logMul_of_lt_re ?_
    rw [LSeries.abscissaOfAbsConv_logMul]
    exact abscissa_one_lt_two
  have hnorm : Summable (fun n : ℕ ↦ ‖LSeries.term (LSeries.logMul (LSeries.logMul 1)) 2 n‖) :=
    hc.norm
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hnorm
  · exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  · cases n with
    | zero => simp
    | succ k =>
      have hk : k + 1 ≠ 0 := Nat.succ_ne_zero k
      simp only [LSeries.term_of_ne_zero hk, LSeries.logMul, Pi.one_apply, mul_one,
        Complex.cpow_ofNat, norm_div, norm_mul, norm_pow, Complex.norm_natCast]
      have hlog : ‖Complex.log ((k + 1 : ℕ) : ℂ)‖ = Real.log ((k + 1 : ℕ) : ℝ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity), Complex.norm_real,
          Real.norm_of_nonneg (Real.log_nonneg (by norm_cast; omega))]
      rw [hlog, sq]

private lemma LSeries_logMul_one_two : LSeries (LSeries.logMul 1) 2 = (S1 : ℂ) := by
  unfold LSeries S1
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  cases n with
  | zero => simp
  | succ k =>
    have hk : k + 1 ≠ 0 := Nat.succ_ne_zero k
    simp only [LSeries.term_of_ne_zero hk, LSeries.logMul, Pi.one_apply, mul_one,
      Complex.cpow_ofNat]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
    push_cast
    ring

private lemma LSeries_logMul2_one_two :
    LSeries (LSeries.logMul (LSeries.logMul 1)) 2 = (S2 : ℂ) := by
  unfold LSeries S2
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  cases n with
  | zero => simp
  | succ k =>
    have hk : k + 1 ≠ 0 := Nat.succ_ne_zero k
    simp only [LSeries.term_of_ne_zero hk, LSeries.logMul, Pi.one_apply, mul_one,
      Complex.cpow_ofNat]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
    push_cast
    ring

theorem hasDerivAt_riemannZeta_two : HasDerivAt riemannZeta ((-S1 : ℝ) : ℂ) 2 := by
  have hL := LSeries_hasDerivAt abscissa_one_lt_two
  rw [LSeries_logMul_one_two] at hL
  have h := hL.congr_of_eventuallyEq riemannZeta_eventuallyEq_LSeries
  simpa using h

theorem hasDerivAt_deriv_riemannZeta_two : HasDerivAt (deriv riemannZeta) ((S2 : ℝ) : ℂ) 2 := by
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by simp
  have hderiv_eq : deriv riemannZeta =ᶠ[nhds (2 : ℂ)] fun s ↦ -LSeries (LSeries.logMul 1) s := by
    filter_upwards [hopen.mem_nhds hmem] with s hs
    have hloc : riemannZeta =ᶠ[nhds s] LSeries 1 := by
      filter_upwards [hopen.mem_nhds hs] with z hz
      exact (LSeries_one_eq_riemannZeta hz).symm
    rw [hloc.deriv_eq]
    have habs : LSeries.abscissaOfAbsConv 1 < (s.re : EReal) := by
      rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast hs
    exact LSeries_deriv habs
  have habs2 : LSeries.abscissaOfAbsConv (LSeries.logMul 1) < ((2 : ℂ).re : EReal) := by
    rw [LSeries.abscissaOfAbsConv_logMul]
    exact abscissa_one_lt_two
  have hL2 := (LSeries_hasDerivAt habs2).neg
  rw [neg_neg, LSeries_logMul2_one_two] at hL2
  exact hL2.congr_of_eventuallyEq hderiv_eq

/-! ### 2. Integral-free convex trapezoid / midpoint tail theorem -/

private lemma trapezoid_step {f f' f'' F : ℝ → ℝ} {a : ℝ}
    (hF : ∀ x ∈ Icc a (a + 1), HasDerivAt F (-f x) x)
    (hf : ∀ x ∈ Icc a (a + 1), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a (a + 1), HasDerivAt f' (f'' x) x)
    (hconv : ∀ x ∈ Icc a (a + 1), 0 ≤ f'' x) :
    F a - F (a + 1) ≤ (f a + f (a + 1)) / 2 := by
  let φ : ℝ → ℝ := fun t ↦ (t - a) * (f a + f t) / 2 - (F a - F t)
  let φ' : ℝ → ℝ := fun t ↦ ((t - a) * f' t - (f t - f a)) / 2
  have hφ0 : φ a = 0 := by simp [φ]
  have hφ'0 : φ' a = 0 := by simp [φ']
  have hdφ : ∀ x ∈ Icc a (a + 1), HasDerivAt φ (φ' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun t ↦ t - a) 1 x := (hasDerivAt_id x).sub_const a
    have h2 : HasDerivAt (fun t ↦ f a + f t) (f' x) x := (hf x hx).const_add (f a)
    have h3 : HasDerivAt (fun t ↦ (t - a) * (f a + f t) / 2)
        ((1 * (f a + f x) + (x - a) * f' x) / 2) x := (h1.mul h2).div_const 2
    have h4 : HasDerivAt (fun t ↦ F a - F t) (f x) x := by
      have := (hF x hx).const_sub (F a)
      simpa using this
    exact (h3.sub h4).congr_deriv (by dsimp [φ']; ring)
  have hdφ' : ∀ x ∈ Icc a (a + 1), HasDerivAt φ' ((x - a) * f'' x / 2) x := by
    intro x hx
    have h1 : HasDerivAt (fun t ↦ t - a) 1 x := (hasDerivAt_id x).sub_const a
    have h2 : HasDerivAt (fun t ↦ (t - a) * f' t) (1 * f' x + (x - a) * f'' x) x :=
      h1.mul (hf' x hx)
    have h3 : HasDerivAt (fun t ↦ f t - f a) (f' x) x := (hf x hx).sub_const (f a)
    exact ((h2.sub h3).div_const 2).congr_deriv (by ring)
  have hφ'_mono : MonotoneOn φ' (Icc a (a + 1)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a (a + 1)) ?_ ?_ ?_
    · exact fun x hx ↦ (hdφ' x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hdφ' x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxm := interior_subset hx
      rw [(hdφ' x hxm).deriv]
      have h1 : 0 ≤ x - a := by linarith [hxm.1]
      have h2 : 0 ≤ f'' x := hconv x hxm
      positivity
  have hφ_mono : MonotoneOn φ (Icc a (a + 1)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a (a + 1)) ?_ ?_ ?_
    · exact fun x hx ↦ (hdφ x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hdφ x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxm := interior_subset hx
      rw [(hdφ x hxm).deriv]
      have := hφ'_mono (left_mem_Icc.mpr (by linarith)) hxm hxm.1
      linarith [hφ'0]
  have hge := hφ_mono (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
  simp only [φ] at hge
  linarith [hφ0]

private lemma midpoint_step {f f' f'' F : ℝ → ℝ} {a : ℝ}
    (hF : ∀ x ∈ Icc (a - 1 / 2) (a + 1 / 2), HasDerivAt F (-f x) x)
    (hf : ∀ x ∈ Icc (a - 1 / 2) (a + 1 / 2), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc (a - 1 / 2) (a + 1 / 2), HasDerivAt f' (f'' x) x)
    (hconv : ∀ x ∈ Icc (a - 1 / 2) (a + 1 / 2), 0 ≤ f'' x) :
    f a ≤ F (a - 1 / 2) - F (a + 1 / 2) := by
  let ψ : ℝ → ℝ := fun h ↦ F (a - h) - F (a + h) - 2 * h * f a
  let ψ' : ℝ → ℝ := fun h ↦ f (a - h) + f (a + h) - 2 * f a
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ'0 : ψ' 0 = 0 := by simp [ψ']; ring
  have hf'_mono : MonotoneOn f' (Icc (a - 1 / 2) (a + 1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · exact fun x hx ↦ (hf' x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hf' x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxm := interior_subset hx
      rw [(hf' x hxm).deriv]
      exact hconv x hxm
  have hdψ : ∀ h ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt ψ (ψ' h) h := by
    intro h hh
    have hm : a - h ∈ Icc (a - 1 / 2) (a + 1 / 2) := ⟨by linarith [hh.2], by linarith [hh.1]⟩
    have hp : a + h ∈ Icc (a - 1 / 2) (a + 1 / 2) := ⟨by linarith [hh.1], by linarith [hh.2]⟩
    have h1 : HasDerivAt (fun u ↦ F (a - u)) (f (a - h)) h :=
      ((hF (a - h) hm).comp h ((hasDerivAt_id h).const_sub a)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun u ↦ F (a + u)) (-f (a + h)) h :=
      ((hF (a + h) hp).comp h ((hasDerivAt_id h).const_add a)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun u ↦ 2 * u * f a) (2 * f a) h :=
      (((hasDerivAt_id h).const_mul 2).mul_const (f a)).congr_deriv (by ring)
    exact ((h1.sub h2).sub h3).congr_deriv (by dsimp [ψ']; ring)
  have hdψ' : ∀ h ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt ψ' (f' (a + h) - f' (a - h)) h := by
    intro h hh
    have hm : a - h ∈ Icc (a - 1 / 2) (a + 1 / 2) := ⟨by linarith [hh.2], by linarith [hh.1]⟩
    have hp : a + h ∈ Icc (a - 1 / 2) (a + 1 / 2) := ⟨by linarith [hh.1], by linarith [hh.2]⟩
    have h1 : HasDerivAt (fun u ↦ f (a - u)) (-f' (a - h)) h :=
      ((hf (a - h) hm).comp h ((hasDerivAt_id h).const_sub a)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun u ↦ f (a + u)) (f' (a + h)) h :=
      ((hf (a + h) hp).comp h ((hasDerivAt_id h).const_add a)).congr_deriv (by ring)
    exact ((h1.add h2).sub_const (2 * f a)).congr_deriv (by ring)
  have hψ'_mono : MonotoneOn ψ' (Icc (0 : ℝ) (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · exact fun h hh ↦ (hdψ' h hh).continuousAt.continuousWithinAt
    · exact fun h hh ↦ (hdψ' h (interior_subset hh)).differentiableAt.differentiableWithinAt
    · intro h hh
      have hhm := interior_subset hh
      rw [(hdψ' h hhm).deriv]
      have hm : a - h ∈ Icc (a - 1 / 2) (a + 1 / 2) := ⟨by linarith [hhm.2], by linarith [hhm.1]⟩
      have hp : a + h ∈ Icc (a - 1 / 2) (a + 1 / 2) := ⟨by linarith [hhm.1], by linarith [hhm.2]⟩
      have := hf'_mono hm hp (by linarith [hhm.1])
      linarith
  have hψ_mono : MonotoneOn ψ (Icc (0 : ℝ) (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · exact fun h hh ↦ (hdψ h hh).continuousAt.continuousWithinAt
    · exact fun h hh ↦ (hdψ h (interior_subset hh)).differentiableAt.differentiableWithinAt
    · intro h hh
      have hhm := interior_subset hh
      rw [(hdψ h hhm).deriv]
      have := hψ'_mono (left_mem_Icc.mpr (by norm_num)) hhm hhm.1
      linarith [hψ'0]
  have hge := hψ_mono (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num)) (by norm_num)
  simp only [ψ] at hge
  linarith [hψ0]

private lemma convex_tail_bounds {f f' f'' F : ℝ → ℝ} (N : ℕ)
    (hF : ∀ x ≥ (N : ℝ) - 1, HasDerivAt F (-f x) x)
    (hf : ∀ x ≥ (N : ℝ) - 1, HasDerivAt f (f' x) x)
    (hf' : ∀ x ≥ (N : ℝ) - 1, HasDerivAt f' (f'' x) x)
    (hconv : ∀ x ≥ (N : ℝ) - 1, 0 ≤ f'' x)
    (hFnn : ∀ x ≥ (N : ℝ) - 1, 0 ≤ F x)
    (_hfnn : ∀ k : ℕ, 0 ≤ f ((N + k : ℕ) : ℝ))
    (hF0 : Tendsto (fun m : ℕ ↦ F ((N + m : ℕ) : ℝ)) atTop (nhds 0))
    (hf0 : Tendsto (fun m : ℕ ↦ f ((N + m : ℕ) : ℝ)) atTop (nhds 0))
    (hsum : Summable (fun k : ℕ ↦ f ((N + k : ℕ) : ℝ))) :
    F (N : ℝ) + f (N : ℝ) / 2 ≤ ∑' k : ℕ, f ((N + k : ℕ) : ℝ) ∧
    ∑' k : ℕ, f ((N + k : ℕ) : ℝ) ≤ F ((N : ℝ) - 1 / 2) := by
  have htend : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range m, f ((N + k : ℕ) : ℝ))
      atTop (nhds (∑' k : ℕ, f ((N + k : ℕ) : ℝ))) := hsum.hasSum.tendsto_sum_nat
  constructor
  · have hpart : ∀ m : ℕ, 1 ≤ m →
        F (N : ℝ) - F ((N + m : ℕ) : ℝ) + f (N : ℝ) / 2 - f ((N + m : ℕ) : ℝ) / 2 ≤
          ∑ k ∈ Finset.range m, f ((N + k : ℕ) : ℝ) := by
      intro m _
      have htrap : ∀ k : ℕ,
          F ((N + k : ℕ) : ℝ) - F ((N + (k + 1) : ℕ) : ℝ) ≤
            (f ((N + k : ℕ) : ℝ) + f ((N + (k + 1) : ℕ) : ℝ)) / 2 := by
        intro k
        have hkge : (N : ℝ) - 1 ≤ ((N + k : ℕ) : ℝ) := by push_cast; linarith
        have hcast : ((N + (k + 1) : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        exact trapezoid_step
          (fun x hx ↦ hF x (by linarith [hx.1]))
          (fun x hx ↦ hf x (by linarith [hx.1]))
          (fun x hx ↦ hf' x (by linarith [hx.1]))
          (fun x hx ↦ hconv x (by linarith [hx.1]))
      have hsum_trap := Finset.sum_le_sum fun k (_ : k ∈ Finset.range m) ↦ htrap k
      have htelF : ∑ k ∈ Finset.range m, (F ((N + k : ℕ) : ℝ) - F ((N + (k + 1) : ℕ) : ℝ)) =
          F (N : ℝ) - F ((N + m : ℕ) : ℝ) := by
        have := Finset.sum_range_sub' (fun k ↦ F ((N + k : ℕ) : ℝ)) m
        simpa using this
      have hsum_f : ∑ k ∈ Finset.range m, (f ((N + k : ℕ) : ℝ) + f ((N + (k + 1) : ℕ) : ℝ)) / 2 =
          (∑ k ∈ Finset.range m, f ((N + k : ℕ) : ℝ)) - f (N : ℝ) / 2 + f ((N + m : ℕ) : ℝ) / 2 := by
        have htel : ∑ k ∈ Finset.range m, (f ((N + (k + 1) : ℕ) : ℝ) - f ((N + k : ℕ) : ℝ)) =
            f ((N + m : ℕ) : ℝ) - f (N : ℝ) := by
          have := Finset.sum_range_sub (fun k ↦ f ((N + k : ℕ) : ℝ)) m
          simpa using this
        have hsplit : ∑ k ∈ Finset.range m, (f ((N + k : ℕ) : ℝ) + f ((N + (k + 1) : ℕ) : ℝ)) / 2 =
            (∑ k ∈ Finset.range m, f ((N + k : ℕ) : ℝ)) +
            (∑ k ∈ Finset.range m, (f ((N + (k + 1) : ℕ) : ℝ) - f ((N + k : ℕ) : ℝ))) / 2 := by
          rw [Finset.sum_div, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hsplit, htel]
        ring
      rw [htelF, hsum_f] at hsum_trap
      linarith
    have hlimL : Tendsto (fun m : ℕ ↦ F (N : ℝ) - F ((N + m : ℕ) : ℝ) + f (N : ℝ) / 2 - f ((N + m : ℕ) : ℝ) / 2)
        atTop (nhds (F (N : ℝ) - 0 + f (N : ℝ) / 2 - 0 / 2)) :=
      ((tendsto_const_nhds.sub hF0).add tendsto_const_nhds).sub (hf0.div_const 2)
    simp only [sub_zero, zero_div] at hlimL
    exact le_of_tendsto_of_tendsto' hlimL htend fun m ↦ by
      cases m with
      | zero =>
        simp only [add_zero, Finset.range_zero, Finset.sum_empty]
        linarith
      | succ k => exact hpart (k + 1) (Nat.succ_pos k)
  · have hpart : ∀ m : ℕ,
        ∑ k ∈ Finset.range m, f ((N + k : ℕ) : ℝ) ≤ F ((N : ℝ) - 1 / 2) := by
      intro m
      have hmid : ∀ k : ℕ,
          f ((N + k : ℕ) : ℝ) ≤
            F (((N + k : ℕ) : ℝ) - 1 / 2) - F (((N + (k + 1) : ℕ) : ℝ) - 1 / 2) := by
        intro k
        have hcast : ((N + (k + 1) : ℕ) : ℝ) - 1 / 2 = ((N + k : ℕ) : ℝ) + 1 / 2 := by push_cast; ring
        rw [hcast]
        exact midpoint_step
          (fun x hx ↦ hF x (by push_cast at hx ⊢; linarith [hx.1]))
          (fun x hx ↦ hf x (by push_cast at hx ⊢; linarith [hx.1]))
          (fun x hx ↦ hf' x (by push_cast at hx ⊢; linarith [hx.1]))
          (fun x hx ↦ hconv x (by push_cast at hx ⊢; linarith [hx.1]))
      have hsum_mid := Finset.sum_le_sum fun k (_ : k ∈ Finset.range m) ↦ hmid k
      have htel : ∑ k ∈ Finset.range m,
          (F (((N + k : ℕ) : ℝ) - 1 / 2) - F (((N + (k + 1) : ℕ) : ℝ) - 1 / 2)) =
          F ((N : ℝ) - 1 / 2) - F (((N + m : ℕ) : ℝ) - 1 / 2) := by
        have := Finset.sum_range_sub' (fun k ↦ F (((N + k : ℕ) : ℝ) - 1 / 2)) m
        simpa using this
      rw [htel] at hsum_mid
      have hnn : 0 ≤ F (((N + m : ℕ) : ℝ) - 1 / 2) := hFnn _ (by push_cast; linarith)
      linarith
    exact le_of_tendsto htend (Eventually.of_forall hpart)

/-! ### 3. Apply convex tail bounds to `S1` and `S2` at `N = 300` -/

private lemma tendsto_log_div_id : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simpa using h

private lemma tendsto_log_sq_div_id : Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x) atTop (nhds 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  simpa using h

private lemma tendsto_add_left_nat (N : ℕ) :
    Tendsto (fun m : ℕ ↦ ((N + m : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat N).congr fun m ↦ add_comm m N)

theorem S1_bounds :
    (93754820 : ℝ) / 10 ^ 8 ≤ S1 ∧ S1 ≤ (93754829 : ℝ) / 10 ^ 8 := by
  let f : ℝ → ℝ := fun x ↦ Real.log x / x ^ 2
  let f' : ℝ → ℝ := fun x ↦ (1 - 2 * Real.log x) / x ^ 3
  let f'' : ℝ → ℝ := fun x ↦ (6 * Real.log x - 5) / x ^ 4
  let F : ℝ → ℝ := fun x ↦ (Real.log x + 1) / x
  have htail := convex_tail_bounds (f := f) (f' := f') (f'' := f'') (F := F) 300
    (fun x hx ↦ by
      norm_num at hx
      have hx0 : 0 < x := by linarith
      have hd := ((Real.hasDerivAt_log hx0.ne').add_const 1).div (hasDerivAt_id x) hx0.ne'
      exact hd.congr_deriv (by dsimp [f]; field_simp [hx0.ne']; ring))
    (fun x hx ↦ by
      norm_num at hx
      have hx0 : 0 < x := by linarith
      have hd := (Real.hasDerivAt_log hx0.ne').div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx0.ne')
      exact hd.congr_deriv (by dsimp [f']; field_simp [hx0.ne']))
    (fun x hx ↦ by
      norm_num at hx
      have hx0 : 0 < x := by linarith
      have hnum : HasDerivAt (fun u ↦ 1 - 2 * Real.log u) (-2 / x) x :=
        (((Real.hasDerivAt_log hx0.ne').const_mul 2).const_sub 1).congr_deriv (by ring)
      have hd := hnum.div (hasDerivAt_pow 3 x) (pow_ne_zero 3 hx0.ne')
      exact hd.congr_deriv (by dsimp [f'']; field_simp [hx0.ne']; ring))
    (fun x hx ↦ by
      norm_num at hx
      have hx0 : 0 < x := by linarith
      have hlog : 1 ≤ Real.log x := by
        have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) he
      dsimp [f'']
      exact div_nonneg (by linarith) (by positivity))
    (fun x hx ↦ by
      norm_num at hx
      have hx1 : 1 ≤ x := by linarith
      have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
      dsimp [F]; positivity)
    (fun k ↦ by
      dsimp [f]
      exact div_nonneg (Real.log_nonneg (by norm_cast; omega)) (by positivity))
    (by
      have h1 : Tendsto (fun x : ℝ ↦ (Real.log x + 1) / x) atTop (nhds (0 + 0)) := by
        have heq : (fun x : ℝ ↦ (Real.log x + 1) / x) = fun x ↦ Real.log x / x + x⁻¹ := by
          ext x; rw [add_div, one_div]
        rw [heq]
        exact tendsto_log_div_id.add tendsto_inv_atTop_zero
      rw [add_zero] at h1
      exact h1.comp (tendsto_add_left_nat 300))
    (by
      have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ 2) atTop (nhds (0 * 0)) := by
        have heq : (fun x : ℝ ↦ Real.log x / x ^ 2) = fun x ↦ (Real.log x / x) * x⁻¹ := by
          ext x; field_simp
        rw [heq]
        exact tendsto_log_div_id.mul tendsto_inv_atTop_zero
      rw [mul_zero] at h1
      exact h1.comp (tendsto_add_left_nat 300))
    ((summable_nat_add_iff 300).mpr summable_log_div_sq |>.congr fun k ↦ by simp [f, add_comm])
  have hsplit : S1 = (∑ k ∈ Finset.Icc (1 : ℕ) 299, Real.log (k : ℝ) / (k : ℝ) ^ 2) +
      ∑' k : ℕ, f ((300 + k : ℕ) : ℝ) := by
    unfold S1
    rw [← summable_log_div_sq.sum_add_tsum_nat_add 300]
    have hhead : ∑ k ∈ Finset.range 300, Real.log (k : ℝ) / (k : ℝ) ^ 2 =
        ∑ k ∈ Finset.Icc (1 : ℕ) 299, Real.log (k : ℝ) / (k : ℝ) ^ 2 := by
      have hset : Finset.range 300 = insert 0 (Finset.Icc (1 : ℕ) 299) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert (by simp)]
      simp
    rw [hhead]
    congr 1
    exact tsum_congr fun k ↦ by simp [f, add_comm]
  have hp := partial_sum1_bounds
  have hl300 := log_300_bounds
  have hl2995 := log_299_half_upper
  have hF_lo : ((570378247094 : ℝ) / 10 ^ 11 + 1) / 300 +
      ((570378247094 : ℝ) / 10 ^ 11) / (2 * 300 ^ 2) ≤ F 300 + f 300 / 2 := by
    dsimp [F, f]
    have h1 : ((570378247094 : ℝ) / 10 ^ 11 + 1) / 300 ≤ (Real.log 300 + 1) / 300 :=
      div_le_div_of_nonneg_right (by linarith [hl300.1]) (by norm_num)
    have h2 : ((570378247094 : ℝ) / 10 ^ 11) / (2 * 300 ^ 2) ≤ (Real.log 300 / 300 ^ 2) / 2 := by
      rw [show (Real.log 300 / 300 ^ 2) / 2 = Real.log 300 / (2 * 300 ^ 2) by ring]
      exact div_le_div_of_nonneg_right hl300.1 (by norm_num)
    linarith
  have hF_hi : F ((300 : ℝ) - 1 / 2) ≤ ((570211443500 : ℝ) / 10 ^ 11 + 1) / (599 / 2 : ℝ) := by
    dsimp [F]
    have heq : (300 : ℝ) - 1 / 2 = 599 / 2 := by norm_num
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith [hl2995]) (by norm_num)
  simp only [Nat.cast_ofNat] at htail
  have hlo_num : (93754820 : ℝ) / 10 ^ 8 ≤
      (91517059129 : ℝ) / 10 ^ 11 +
      (((570378247094 : ℝ) / 10 ^ 11 + 1) / 300 +
      ((570378247094 : ℝ) / 10 ^ 11) / (2 * 300 ^ 2)) := by norm_num
  have hhi_num : (91517059454 : ℝ) / 10 ^ 11 +
      ((570211443500 : ℝ) / 10 ^ 11 + 1) / (599 / 2 : ℝ) ≤ (93754829 : ℝ) / 10 ^ 8 := by norm_num
  rw [hsplit]
  exact ⟨by linarith [hp.1, htail.1, hF_lo, hlo_num],
    by linarith [hp.2, htail.2, hF_hi, hhi_num]⟩

theorem S2_bounds :
    (198928000 : ℝ) / 10 ^ 8 ≤ S2 ∧ S2 ≤ (198928035 : ℝ) / 10 ^ 8 := by
  let f : ℝ → ℝ := fun x ↦ (Real.log x) ^ 2 / x ^ 2
  let f' : ℝ → ℝ := fun x ↦ (2 * Real.log x - 2 * (Real.log x) ^ 2) / x ^ 3
  let f'' : ℝ → ℝ := fun x ↦ (6 * (Real.log x) ^ 2 - 10 * Real.log x + 2) / x ^ 4
  let F : ℝ → ℝ := fun x ↦ ((Real.log x) ^ 2 + 2 * Real.log x + 2) / x
  have htail := convex_tail_bounds (f := f) (f' := f') (f'' := f'') (F := F) 300
    (fun x hx ↦ by
      norm_num at hx
      have hx0 : 0 < x := by linarith
      have hl := Real.hasDerivAt_log hx0.ne'
      have hsq : HasDerivAt (fun u ↦ (Real.log u) ^ 2) (2 * Real.log x * x⁻¹) x := by
        have h := (hl.mul hl).congr_deriv (by ring : x⁻¹ * Real.log x + Real.log x * x⁻¹ = 2 * Real.log x * x⁻¹)
        exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by simp [sq])
      have hnum : HasDerivAt (fun u ↦ (Real.log u) ^ 2 + 2 * Real.log u + 2)
          (2 * Real.log x * x⁻¹ + 2 * x⁻¹) x :=
        ((hsq.add (hl.const_mul 2)).add_const 2).congr_deriv (by ring)
      have hd := hnum.div (hasDerivAt_id x) hx0.ne'
      exact hd.congr_deriv (by dsimp [f]; field_simp [hx0.ne']; ring))
    (fun x hx ↦ by
      norm_num at hx
      have hx0 : 0 < x := by linarith
      have hl := Real.hasDerivAt_log hx0.ne'
      have h1 : HasDerivAt (fun u ↦ (Real.log u) ^ 2) (2 * Real.log x * x⁻¹) x := by
        have h := (hl.mul hl).congr_deriv (by ring : x⁻¹ * Real.log x + Real.log x * x⁻¹ = 2 * Real.log x * x⁻¹)
        exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by simp [sq])
      have hd := h1.div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx0.ne')
      exact hd.congr_deriv (by dsimp [f']; field_simp [hx0.ne']))
    (fun x hx ↦ by
      norm_num at hx
      have hx0 : 0 < x := by linarith
      have hl := Real.hasDerivAt_log hx0.ne'
      have hsq : HasDerivAt (fun u ↦ (Real.log u) ^ 2) (2 * Real.log x * x⁻¹) x := by
        have h := (hl.mul hl).congr_deriv (by ring : x⁻¹ * Real.log x + Real.log x * x⁻¹ = 2 * Real.log x * x⁻¹)
        exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by simp [sq])
      have hnum : HasDerivAt (fun u ↦ 2 * Real.log u - 2 * (Real.log u) ^ 2)
          (2 * x⁻¹ - 4 * Real.log x * x⁻¹) x :=
        ((hl.const_mul 2).sub (hsq.const_mul 2)).congr_deriv (by ring)
      have hd := hnum.div (hasDerivAt_pow 3 x) (pow_ne_zero 3 hx0.ne')
      exact hd.congr_deriv (by dsimp [f'']; field_simp [hx0.ne']; ring))
    (fun x hx ↦ by
      norm_num at hx
      have hx0 : 0 < x := by linarith
      have hlog : 2 ≤ Real.log x := by
        have he2 : Real.exp 2 ≤ x := by
          have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
          have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos 1]
        calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
          _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 2) he2
      dsimp [f'']
      have hnum : 0 ≤ 6 * (Real.log x) ^ 2 - 10 * Real.log x + 2 := by nlinarith
      exact div_nonneg hnum (by positivity))
    (fun x hx ↦ by
      norm_num at hx
      have hx1 : 1 ≤ x := by linarith
      have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
      dsimp [F]; positivity)
    (fun k ↦ by dsimp [f]; positivity)
    (by
      have h1 : Tendsto (fun x : ℝ ↦ ((Real.log x) ^ 2 + 2 * Real.log x + 2) / x)
          atTop (nhds (0 + 2 * 0 + 2 * 0)) := by
        have heq : (fun x : ℝ ↦ ((Real.log x) ^ 2 + 2 * Real.log x + 2) / x) =
            fun x ↦ (Real.log x) ^ 2 / x + 2 * (Real.log x / x) + 2 * x⁻¹ := by
          ext x; field_simp
        rw [heq]
        exact (tendsto_log_sq_div_id.add (tendsto_log_div_id.const_mul 2)).add
          (tendsto_inv_atTop_zero.const_mul 2)
      simp only [mul_zero, add_zero] at h1
      exact h1.comp (tendsto_add_left_nat 300))
    (by
      have h1 : Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x ^ 2) atTop (nhds (0 * 0)) := by
        have heq : (fun x : ℝ ↦ (Real.log x) ^ 2 / x ^ 2) = fun x ↦ ((Real.log x) ^ 2 / x) * x⁻¹ := by
          ext x; field_simp
        rw [heq]
        exact tendsto_log_sq_div_id.mul tendsto_inv_atTop_zero
      rw [mul_zero] at h1
      exact h1.comp (tendsto_add_left_nat 300))
    ((summable_nat_add_iff 300).mpr summable_log_sq_div_sq |>.congr fun k ↦ by simp [f, add_comm])
  have hsplit : S2 = (∑ k ∈ Finset.Icc (1 : ℕ) 299, (Real.log (k : ℝ)) ^ 2 / (k : ℝ) ^ 2) +
      ∑' k : ℕ, f ((300 + k : ℕ) : ℝ) := by
    unfold S2
    rw [← summable_log_sq_div_sq.sum_add_tsum_nat_add 300]
    have hhead : ∑ k ∈ Finset.range 300, (Real.log (k : ℝ)) ^ 2 / (k : ℝ) ^ 2 =
        ∑ k ∈ Finset.Icc (1 : ℕ) 299, (Real.log (k : ℝ)) ^ 2 / (k : ℝ) ^ 2 := by
      have hset : Finset.range 300 = insert 0 (Finset.Icc (1 : ℕ) 299) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert (by simp)]
      simp
    rw [hhead]
    congr 1
    exact tsum_congr fun k ↦ by simp [f, add_comm]
  have hp := partial_sum2_bounds
  have hl300 := log_300_bounds
  have hl2995 := log_299_half_upper
  have hl2995_nn : 0 ≤ Real.log (599 / 2 : ℝ) := Real.log_nonneg (by norm_num)
  have hF_lo : (((570378247094 : ℝ) / 10 ^ 11) ^ 2 + 2 * ((570378247094 : ℝ) / 10 ^ 11) + 2) / 300 +
      ((570378247094 : ℝ) / 10 ^ 11) ^ 2 / (2 * 300 ^ 2) ≤ F 300 + f 300 / 2 := by
    dsimp [F, f]
    have hsq : ((570378247094 : ℝ) / 10 ^ 11) ^ 2 ≤ (Real.log 300) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hl300.1 2
    have h1 : (((570378247094 : ℝ) / 10 ^ 11) ^ 2 + 2 * ((570378247094 : ℝ) / 10 ^ 11) + 2) / 300 ≤
        ((Real.log 300) ^ 2 + 2 * Real.log 300 + 2) / 300 :=
      div_le_div_of_nonneg_right (by linarith [hl300.1]) (by norm_num)
    have h2 : ((570378247094 : ℝ) / 10 ^ 11) ^ 2 / (2 * 300 ^ 2) ≤
        ((Real.log 300) ^ 2 / 300 ^ 2) / 2 := by
      rw [show ((Real.log 300) ^ 2 / 300 ^ 2) / 2 = (Real.log 300) ^ 2 / (2 * 300 ^ 2) by ring]
      exact div_le_div_of_nonneg_right hsq (by norm_num)
    linarith
  have hF_hi : F ((300 : ℝ) - 1 / 2) ≤
      (((570211443500 : ℝ) / 10 ^ 11) ^ 2 + 2 * ((570211443500 : ℝ) / 10 ^ 11) + 2) / (599 / 2 : ℝ) := by
    dsimp [F]
    have heq : (300 : ℝ) - 1 / 2 = 599 / 2 := by norm_num
    rw [heq]
    have hsq : (Real.log (599 / 2 : ℝ)) ^ 2 ≤ ((570211443500 : ℝ) / 10 ^ 11) ^ 2 :=
      pow_le_pow_left₀ hl2995_nn hl2995 2
    exact div_le_div_of_nonneg_right (by linarith [hl2995]) (by norm_num)
  simp only [Nat.cast_ofNat] at htail
  have hlo_num : (198928000 : ℝ) / 10 ^ 8 ≤
      (183596366205 : ℝ) / 10 ^ 11 +
      ((((570378247094 : ℝ) / 10 ^ 11) ^ 2 + 2 * ((570378247094 : ℝ) / 10 ^ 11) + 2) / 300 +
      ((570378247094 : ℝ) / 10 ^ 11) ^ 2 / (2 * 300 ^ 2)) := by norm_num
  have hhi_num : (183596366686 : ℝ) / 10 ^ 11 +
      (((570211443500 : ℝ) / 10 ^ 11) ^ 2 + 2 * ((570211443500 : ℝ) / 10 ^ 11) + 2) / (599 / 2 : ℝ) ≤
      (198928035 : ℝ) / 10 ^ 8 := by norm_num
  rw [hsplit]
  exact ⟨by linarith [hp.1, htail.1, hF_lo, hlo_num],
    by linarith [hp.2, htail.2, hF_hi, hhi_num]⟩

end ZetaLogDerivNegOneSol
