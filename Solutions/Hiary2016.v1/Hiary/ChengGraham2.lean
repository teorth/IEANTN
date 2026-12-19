/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenzhuo Zhao
-/
import Hiary.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Corrected Cheng–Graham Lemma 2

Proves the Kusmin–Landau bound `‖∑_{n ∈ (a, b]} exp(2πi f(n))‖ ≤ (2 / π) * U` under
`ContDiffOn ℝ 1 f (Set.Ioc a b)`, monotonic `derivWithin f (Set.Ioc a b)`, and
`U⁻¹ ≤ distToInteger (derivWithin f (Set.Ioc a b) x)` on `(a, b]`.
-/

namespace Hiary

open Complex Real
open scoped BigOperators

/-! ### Elementary trigonometry and quadratic bounds -/

private lemma mul_cos_le_sin {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ π / 2) :
    α * Real.cos α ≤ Real.sin α := by
  let h : ℝ → ℝ := fun x => Real.sin x - x * Real.cos x
  have hmono : MonotoneOn h (Set.Icc 0 (π / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (π / 2))
    · exact (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
    · exact (Real.differentiable_sin.sub
        (differentiable_id.mul Real.differentiable_cos)).differentiableOn
    · intro x hx
      rw [interior_Icc] at hx
      have hd : HasDerivAt h (x * Real.sin x) x := by
        have hs := Real.hasDerivAt_sin x
        have hc := (hasDerivAt_id x).mul (Real.hasDerivAt_cos x)
        have hraw : HasDerivAt (fun y => Real.sin y - y * Real.cos y)
            (Real.cos x - (1 * Real.cos x + x * -Real.sin x)) x := hs.sub hc
        rw [show Real.cos x - (1 * Real.cos x + x * -Real.sin x) = x * Real.sin x by ring] at hraw
        exact hraw
      rw [hd.deriv]
      exact mul_nonneg hx.1.le
        (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2, Real.pi_pos]))
  have h0_eq : h 0 = 0 := by simp [h]
  have hle : h 0 ≤ h α := hmono ⟨le_rfl, by positivity⟩ ⟨h0, h1⟩ h0
  dsimp only [h] at hle
  linarith

private lemma cot_le_inv {α : ℝ} (h0 : 0 < α) (h1 : α ≤ π / 2) :
    Real.cos α / Real.sin α ≤ α⁻¹ := by
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  rw [div_le_iff₀ hsin]
  have hmul := mul_le_mul_of_nonneg_left (mul_cos_le_sin h0.le h1) (inv_nonneg.mpr h0.le)
  rwa [← mul_assoc, inv_mul_cancel₀ h0.ne', one_mul] at hmul

private lemma cot_sub_cot_nonneg {α β : ℝ} (hα0 : 0 < α) (hαβ : α ≤ β) (hβπ : β < π) :
    0 ≤ Real.cos α / Real.sin α - Real.cos β / Real.sin β := by
  have hsinα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (hαβ.trans_lt hβπ)
  have hsinβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi (hα0.trans_le hαβ) hβπ
  have hdiff : Real.cos α / Real.sin α - Real.cos β / Real.sin β =
      Real.sin (β - α) / (Real.sin α * Real.sin β) := by
    rw [Real.sin_sub]
    field_simp
  rw [hdiff]
  refine div_nonneg ?_ (mul_pos hsinα hsinβ).le
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)

private lemma sqrt_one_add_cot_sq_add_cot {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2) :
    Real.sqrt (1 + (Real.cos (π * θ) / Real.sin (π * θ)) ^ 2) +
      Real.cos (π * θ) / Real.sin (π * θ) =
      Real.cos (π * θ / 2) / Real.sin (π * θ / 2) := by
  let α : ℝ := π * θ / 2
  have hα0 : 0 < α := by dsimp [α]; positivity
  have hαπ : α ≤ π / 4 := by dsimp [α]; nlinarith [Real.pi_pos]
  have hsinα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  have hcosα : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h2α : π * θ = 2 * α := by dsimp [α]; ring
  rw [h2α]
  have hsin2 : 0 < Real.sin (2 * α) := by
    rw [Real.sin_two_mul]; positivity
  have hsq : 1 + (Real.cos (2 * α) / Real.sin (2 * α)) ^ 2 = (1 / Real.sin (2 * α)) ^ 2 := by
    have hsincos := Real.sin_sq_add_cos_sq (2 * α)
    field_simp
    linarith
  rw [hsq, Real.sqrt_sq (by positivity)]
  rw [Real.sin_two_mul, Real.cos_two_mul]
  field_simp
  ring

private lemma half_add_eq_cot_mul_sub (z : ℂ) (θ : ℝ) (hsin : Real.sin (π * θ) ≠ 0) :
    (z + z * Complex.exp (2 * π * I * θ)) / 2 =
      -(I / 2) * ((Real.cos (π * θ) / Real.sin (π * θ) : ℝ) : ℂ) *
        (z * Complex.exp (2 * π * I * θ) - z) := by
  let w : ℂ := Complex.exp (π * θ * I)
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
  have hw_sq : Complex.exp (2 * π * I * θ) = w ^ 2 := by
    rw [show (2 : ℂ) * π * I * (θ : ℂ) = (π * θ * I) + (π * θ * I) by ring, Complex.exp_add, sq]
  have hw_neg : Complex.exp (-(π * θ * I)) = w⁻¹ := Complex.exp_neg _
  have hw_val : w = (Real.cos (π * θ) : ℂ) + (Real.sin (π * θ) : ℂ) * I := by
    dsimp [w]
    rw [show (π : ℂ) * (θ : ℂ) * I = ((π * θ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    push_cast; rfl
  have hw_neg_val : w⁻¹ = (Real.cos (π * θ) : ℂ) - (Real.sin (π * θ) : ℂ) * I := by
    rw [← hw_neg, show -(↑π * ↑θ * I) = ((-(π * θ) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  have hw_plus : w + w⁻¹ = 2 * (Real.cos (π * θ) : ℂ) := by rw [hw_neg_val, hw_val]; ring
  have hw_minus : w - w⁻¹ = 2 * I * (Real.sin (π * θ) : ℂ) := by rw [hw_neg_val, hw_val]; ring
  have hsinC : (Real.sin (π * θ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  calc (z + z * Complex.exp (2 * π * I * θ)) / 2
      = z * w * ((w + w⁻¹) / 2) := by rw [hw_sq]; field_simp [hw_ne]; ring
    _ = z * w * (Real.cos (π * θ) : ℂ) := by rw [hw_plus]; ring
    _ = -(I / 2) * ((Real.cos (π * θ) / Real.sin (π * θ) : ℝ) : ℂ) *
          (z * w * (w - w⁻¹)) := by
        rw [hw_minus, Complex.ofReal_div]
        field_simp [hsinC]
        rw [Complex.I_sq]
        ring
    _ = -(I / 2) * ((Real.cos (π * θ) / Real.sin (π * θ) : ℝ) : ℂ) *
          (z * Complex.exp (2 * π * I * θ) - z) := by
        rw [hw_sq]; field_simp [hw_ne]

private lemma norm_half_add_I_mul (c : ℝ) :
    ‖(1 / 2 : ℂ) + (I / 2) * (c : ℂ)‖ = Real.sqrt (1 + c ^ 2) / 2 := by
  rw [show (1 / 2 : ℂ) + (I / 2) * (c : ℂ) = ((1 / 2 : ℝ) : ℂ) + ((c / 2 : ℝ) : ℂ) * I by
    push_cast; ring, Complex.norm_add_mul_I]
  rw [show (1 / 2 : ℝ) ^ 2 + (c / 2) ^ 2 = (1 + c ^ 2) / 4 by ring,
    Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma norm_half_sub_I_mul (c : ℝ) :
    ‖(1 / 2 : ℂ) - (I / 2) * (c : ℂ)‖ = Real.sqrt (1 + c ^ 2) / 2 := by
  have h := norm_half_add_I_mul (-c)
  rw [Complex.ofReal_neg, mul_neg, ← sub_eq_add_neg, neg_sq] at h
  exact h

private lemma quad_bound_G {x y K : ℝ} (hK : 0 ≤ K) (hx : |x| ≤ K) (hy : |y| ≤ K) :
    Real.sqrt (1 + x ^ 2) / 2 + Real.sqrt (1 + y ^ 2) / 2 + (x - y) / 2 ≤
      Real.sqrt (1 + K ^ 2) + K := by
  have hx2 : x ^ 2 ≤ K ^ 2 := sq_le_sq.2 (by rwa [abs_of_nonneg hK])
  have hy2 : y ^ 2 ≤ K ^ 2 := sq_le_sq.2 (by rwa [abs_of_nonneg hK])
  have hsx : Real.sqrt (1 + x ^ 2) ≤ Real.sqrt (1 + K ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hsy : Real.sqrt (1 + y ^ 2) ≤ Real.sqrt (1 + K ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hxK : x ≤ K := (le_abs_self x).trans hx
  have hyK : -y ≤ K := (neg_le_abs y).trans hy
  linarith

/-! ### Summation by parts for monotone `f'` in `[U⁻¹, 1 - U⁻¹]` -/

private lemma sum_Icc_by_parts {M N : ℤ} (hMN : M < N) (z : ℤ → ℂ) (c : ℤ → ℝ)
    (hstep : ∀ n ∈ Finset.Icc M (N - 1),
      (z n + z (n + 1)) / 2 = -(I / 2) * (c n : ℂ) * (z (n + 1) - z n)) :
    ∑ n ∈ Finset.Icc M N, z n =
      ((1 / 2 : ℂ) + (I / 2) * (c M : ℂ)) * z M +
      ((1 / 2 : ℂ) - (I / 2) * (c (N - 1) : ℂ)) * z N -
      (I / 2) * ∑ n ∈ Finset.Icc M (N - 2), ((c n - c (n + 1) : ℝ) : ℂ) * z (n + 1) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, N = M + 1 + (d : ℤ) := ⟨(N - (M + 1)).toNat, by omega⟩
  rw [hd] at hstep ⊢
  clear hMN hd N
  induction d with
  | zero =>
    have hIcc1 : Finset.Icc M (M + 1 + (0 : ℕ) - 2) = ∅ := by
      ext n; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    have hIcc2 : Finset.Icc M (M + 1 + (0 : ℕ)) = insert (M + 1) {M} := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    have hnot : M + 1 ∉ ({M} : Finset ℤ) := by
      simp only [Finset.mem_singleton]; omega
    rw [hIcc1, Finset.sum_empty, hIcc2, Finset.sum_insert hnot, Finset.sum_singleton]
    have hs := hstep M (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
    simp only [Nat.cast_zero, add_zero, add_sub_cancel_right]
    linear_combination hs
  | succ d ih =>
    have hstep' : ∀ n ∈ Finset.Icc M (M + 1 + (d : ℤ) - 1),
        (z n + z (n + 1)) / 2 = -(I / 2) * (c n : ℂ) * (z (n + 1) - z n) := by
      intro n hn
      apply hstep
      rw [Finset.mem_Icc] at hn ⊢
      omega
    have ih' := ih hstep'
    have hIcc_lhs : Finset.Icc M (M + 1 + ((d + 1 : ℕ) : ℤ)) =
        insert (M + 1 + ((d + 1 : ℕ) : ℤ)) (Finset.Icc M (M + 1 + (d : ℤ))) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot_lhs : M + 1 + ((d + 1 : ℕ) : ℤ) ∉ Finset.Icc M (M + 1 + (d : ℤ)) := by
      simp only [Finset.mem_Icc]; omega
    have hIcc_rhs : Finset.Icc M (M + 1 + ((d + 1 : ℕ) : ℤ) - 2) =
        insert (M + (d : ℤ)) (Finset.Icc M (M + 1 + (d : ℤ) - 2)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot_rhs : M + (d : ℤ) ∉ Finset.Icc M (M + 1 + (d : ℤ) - 2) := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc_lhs, Finset.sum_insert hnot_lhs, ih', hIcc_rhs, Finset.sum_insert hnot_rhs]
    have hcur := hstep (M + 1 + (d : ℤ)) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have h2 : M + 1 + ((d + 1 : ℕ) : ℤ) - 1 = M + 1 + (d : ℤ) := by push_cast; ring
    have h1 : M + 1 + ((d + 1 : ℕ) : ℤ) = M + 1 + (d : ℤ) + 1 := by push_cast; ring
    have h3 : M + 1 + (d : ℤ) - 1 = M + (d : ℤ) := by ring
    have h4 : M + (d : ℤ) + 1 = M + 1 + (d : ℤ) := by ring
    rw [h2, h1, h3, h4]
    push_cast
    linear_combination hcur

private lemma cheng_graham_lemma_2_monotone (f : ℝ → ℝ) (a b U : ℝ)
    (hU : 0 < U) (hab_int : ⌊a⌋ + 1 < ⌊b⌋)
    (hf : ContDiffOn ℝ 1 f (Set.Ioc a b))
    (hmono : MonotoneOn (derivWithin f (Set.Ioc a b)) (Set.Ioc a b))
    (hbd : ∀ x ∈ Set.Ioc a b,
      U⁻¹ ≤ derivWithin f (Set.Ioc a b) x ∧ derivWithin f (Set.Ioc a b) x ≤ 1 - U⁻¹) :
    ‖∑ n ∈ Finset.Icc (⌊a⌋ + 1) ⌊b⌋, Complex.exp (2 * π * I * f n)‖ ≤ (2 / π) * U := by
  let M : ℤ := ⌊a⌋ + 1
  let N : ℤ := ⌊b⌋
  let f' : ℝ → ℝ := derivWithin f (Set.Ioc a b)
  have hf_diff : DifferentiableOn ℝ f (Set.Ioc a b) := hf.differentiableOn_one
  have hf'_cont : ContinuousOn f' (Set.Ioc a b) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Ioc a b) le_rfl
  have hM_mem : (M : ℝ) ∈ Set.Ioc a b := by
    refine ⟨?_, ?_⟩
    · dsimp [M]; push_cast; exact Int.lt_floor_add_one a
    · have hMN : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hab_int.le
      exact hMN.trans (Int.floor_le b)
  have hU_inv_pos : 0 < U⁻¹ := inv_pos.mpr hU
  have hU_inv_half : U⁻¹ ≤ 1 / 2 := by
    have h1 := (hbd (M : ℝ) hM_mem).1
    have h2 := (hbd (M : ℝ) hM_mem).2
    linarith
  have h_Icc_sub : ∀ n ∈ Finset.Icc M (N - 1),
      Set.Icc (n : ℝ) ((n + 1 : ℤ) : ℝ) ⊆ Set.Ioc a b := by
    intro n hn x hx
    rw [Finset.mem_Icc] at hn
    have ha_lt_M : a < (M : ℝ) := hM_mem.1
    have hM_le_n : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have hn1_le_N : ((n + 1 : ℤ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ N)
    have hN_le_b : (N : ℝ) ≤ b := Int.floor_le b
    exact ⟨lt_of_lt_of_le (ha_lt_M.trans_le hM_le_n) hx.1, hx.2.trans (hn1_le_N.trans hN_le_b)⟩
  let θ : ℤ → ℝ := fun n => f ((n + 1 : ℤ) : ℝ) - f (n : ℝ)
  have hθ_int : ∀ n ∈ Finset.Icc M (N - 1),
      θ n = ∫ x in (n : ℝ)..((n + 1 : ℤ) : ℝ), f' x := by
    intro n hn
    have hsub := h_Icc_sub n hn
    have hcont : ContinuousOn f (Set.Icc (n : ℝ) ((n + 1 : ℤ) : ℝ)) :=
      hf_diff.continuousOn.mono hsub
    have hderiv : ∀ x ∈ Set.Ioo (n : ℝ) ((n + 1 : ℤ) : ℝ), HasDerivAt f (f' x) x := by
      intro x hx
      have h_nhds : Set.Ioc a b ∈ nhds x := by
        refine Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) ?_
        intro y hy
        exact hsub ⟨hy.1.le, hy.2.le⟩
      have hd_within : DifferentiableWithinAt ℝ f (Set.Ioc a b) x :=
        hf_diff x (hsub ⟨hx.1.le, hx.2.le⟩)
      have hd_at : DifferentiableAt ℝ f x := hd_within.differentiableAt h_nhds
      have hderiv_eq : f' x = deriv f x := derivWithin_of_mem_nhds h_nhds
      rw [hderiv_eq]
      exact hd_at.hasDerivAt
    have hint : IntervalIntegrable f' MeasureTheory.volume (n : ℝ) ((n + 1 : ℤ) : ℝ) :=
      (hf'_cont.mono hsub).intervalIntegrable_of_Icc (by push_cast; linarith)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (by push_cast; linarith) hcont hderiv hint).symm
  have hθ_bd : ∀ n ∈ Finset.Icc M (N - 1), U⁻¹ ≤ θ n ∧ θ n ≤ 1 - U⁻¹ := by
    intro n hn
    rw [hθ_int n hn]
    have hsub := h_Icc_sub n hn
    have hint : IntervalIntegrable f' MeasureTheory.volume (n : ℝ) ((n + 1 : ℤ) : ℝ) :=
      (hf'_cont.mono hsub).intervalIntegrable_of_Icc (by push_cast; linarith)
    have hle_ab : (n : ℝ) ≤ ((n + 1 : ℤ) : ℝ) := by push_cast; linarith
    have hdiff_len : ((n + 1 : ℤ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
    constructor
    · have h_lo : ∫ x in (n : ℝ)..((n + 1 : ℤ) : ℝ), (U⁻¹ : ℝ) = U⁻¹ := by
        rw [intervalIntegral.integral_const, hdiff_len, smul_eq_mul, one_mul]
      rw [← h_lo]
      refine intervalIntegral.integral_mono_on hle_ab intervalIntegrable_const hint ?_
      intro x hx
      exact (hbd x (hsub hx)).1
    · have h_hi : ∫ x in (n : ℝ)..((n + 1 : ℤ) : ℝ), (1 - U⁻¹ : ℝ) = 1 - U⁻¹ := by
        rw [intervalIntegral.integral_const, hdiff_len, smul_eq_mul, one_mul]
      rw [← h_hi]
      refine intervalIntegral.integral_mono_on hle_ab hint intervalIntegrable_const ?_
      intro x hx
      exact (hbd x (hsub hx)).2
  have hθ_mono : ∀ n ∈ Finset.Icc M (N - 2), θ n ≤ θ (n + 1) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn1 : n ∈ Finset.Icc M (N - 1) := Finset.mem_Icc.2 ⟨hn.1, by omega⟩
    have hn2 : n + 1 ∈ Finset.Icc M (N - 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    rw [hθ_int n hn1, hθ_int (n + 1) hn2]
    have hcast1 : ((n + 1 : ℤ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hcast2 : ((n + 1 + 1 : ℤ) : ℝ) = ((n + 1 : ℤ) : ℝ) + 1 := by push_cast; ring
    have hshift :
        ∫ x in ((n + 1 : ℤ) : ℝ)..((n + 1 + 1 : ℤ) : ℝ), f' x =
        ∫ x in (n : ℝ)..((n + 1 : ℤ) : ℝ), f' (x + 1) := by
      rw [hcast1, hcast2, ← intervalIntegral.integral_comp_add_right (d := (1 : ℝ)), hcast1]
    rw [hshift]
    have hint1 : IntervalIntegrable f' MeasureTheory.volume (n : ℝ) ((n + 1 : ℤ) : ℝ) :=
      (hf'_cont.mono (h_Icc_sub n hn1)).intervalIntegrable_of_Icc (by push_cast; linarith)
    have hint2 : IntervalIntegrable (fun x => f' (x + 1))
        MeasureTheory.volume (n : ℝ) ((n + 1 : ℤ) : ℝ) := by
      have hcont2 : ContinuousOn (fun x => f' (x + 1))
          (Set.Icc (n : ℝ) ((n + 1 : ℤ) : ℝ)) := by
        refine hf'_cont.comp (continuous_id.add continuous_const).continuousOn ?_
        intro x hx
        refine h_Icc_sub (n + 1) hn2 ⟨?_, ?_⟩
        · push_cast; linarith [hx.1]
        · push_cast; linarith [hx.2]
      exact hcont2.intervalIntegrable_of_Icc (by push_cast; linarith)
    refine intervalIntegral.integral_mono_on (by push_cast; linarith) hint1 hint2 ?_
    intro x hx
    have hx1 : x ∈ Set.Ioc a b := h_Icc_sub n hn1 hx
    have hx2 : x + 1 ∈ Set.Ioc a b := by
      refine h_Icc_sub (n + 1) hn2 ⟨?_, ?_⟩
      · push_cast; linarith [hx.1]
      · push_cast; linarith [hx.2]
    exact hmono hx1 hx2 (by linarith)
  let c : ℤ → ℝ := fun n => Real.cos (π * θ n) / Real.sin (π * θ n)
  let z : ℤ → ℂ := fun n => Complex.exp (2 * π * I * f n)
  have hstep_z : ∀ n ∈ Finset.Icc M (N - 1),
      (z n + z (n + 1)) / 2 = -(I / 2) * (c n : ℂ) * (z (n + 1) - z n) := by
    intro n hn
    have hbd_n := hθ_bd n hn
    have hsin_ne : Real.sin (π * θ n) ≠ 0 := by
      have hpos : 0 < π * θ n := mul_pos Real.pi_pos (hU_inv_pos.trans_le hbd_n.1)
      have hlt : π * θ n < π := by nlinarith [Real.pi_pos, hbd_n.2, hU_inv_pos]
      exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
    have hz_next : z (n + 1) = z n * Complex.exp (2 * π * I * θ n) := by
      dsimp [z, θ]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hz_next]
    exact half_add_eq_cot_mul_sub (z n) (θ n) hsin_ne
  rw [show (∑ n ∈ Finset.Icc (⌊a⌋ + 1) ⌊b⌋, Complex.exp (2 * π * I * f n)) =
      ∑ n ∈ Finset.Icc M N, z n from rfl]
  rw [sum_Icc_by_parts hab_int z c hstep_z]
  let K : ℝ := Real.cos (π * U⁻¹) / Real.sin (π * U⁻¹)
  have hK_nonneg : 0 ≤ K := by
    have hpos : 0 < π * U⁻¹ := mul_pos Real.pi_pos hU_inv_pos
    have hle : π * U⁻¹ ≤ π / 2 := by nlinarith [Real.pi_pos, hU_inv_half]
    exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩)
      (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos])).le
  have hc_bd : ∀ n ∈ Finset.Icc M (N - 1), |c n| ≤ K := by
    intro n hn
    have hbd_n := hθ_bd n hn
    have hα0 : 0 < π * U⁻¹ := mul_pos Real.pi_pos hU_inv_pos
    have hαβ : π * U⁻¹ ≤ π * θ n := mul_le_mul_of_nonneg_left hbd_n.1 Real.pi_pos.le
    have hβπ : π * θ n < π := by nlinarith [Real.pi_pos, hbd_n.2, hU_inv_pos]
    have hupper : 0 ≤ K - c n := cot_sub_cot_nonneg hα0 hαβ hβπ
    have hπ_sub : Real.cos (π * (1 - U⁻¹)) / Real.sin (π * (1 - U⁻¹)) = -K := by
      rw [show π * (1 - U⁻¹) = π - π * U⁻¹ by ring, Real.cos_pi_sub, Real.sin_pi_sub]
      dsimp [K]; ring
    have hlower : 0 ≤ c n - (-K) := by
      rw [← hπ_sub]
      exact cot_sub_cot_nonneg (hα0.trans_le hαβ)
        (mul_le_mul_of_nonneg_left hbd_n.2 Real.pi_pos.le)
        (by nlinarith [Real.pi_pos, hU_inv_pos])
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hc_anti : ∀ n ∈ Finset.Icc M (N - 2), 0 ≤ c n - c (n + 1) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn1 : n ∈ Finset.Icc M (N - 1) := Finset.mem_Icc.2 ⟨hn.1, by omega⟩
    have hn2 : n + 1 ∈ Finset.Icc M (N - 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hbd1 := hθ_bd n hn1
    have hbd2 := hθ_bd (n + 1) hn2
    exact cot_sub_cot_nonneg (mul_pos Real.pi_pos (hU_inv_pos.trans_le hbd1.1))
      (mul_le_mul_of_nonneg_left (hθ_mono n (Finset.mem_Icc.2 hn)) Real.pi_pos.le)
      (by nlinarith [Real.pi_pos, hbd2.2, hU_inv_pos])
  have hz_norm : ∀ n : ℤ, ‖z n‖ = 1 := by
    intro n
    dsimp [z]
    rw [show (2 : ℂ) * π * I * (f (n : ℝ) : ℂ) = ((2 * π * f (n : ℝ) : ℝ) : ℂ) * I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have htri :
      ‖((1 / 2 : ℂ) + (I / 2) * (c M : ℂ)) * z M +
        ((1 / 2 : ℂ) - (I / 2) * (c (N - 1) : ℂ)) * z N -
        (I / 2) * ∑ n ∈ Finset.Icc M (N - 2), ((c n - c (n + 1) : ℝ) : ℂ) * z (n + 1)‖ ≤
      ‖((1 / 2 : ℂ) + (I / 2) * (c M : ℂ)) * z M‖ +
        ‖((1 / 2 : ℂ) - (I / 2) * (c (N - 1) : ℂ)) * z N‖ +
        ‖(I / 2) * ∑ n ∈ Finset.Icc M (N - 2), ((c n - c (n + 1) : ℝ) : ℂ) * z (n + 1)‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have ht1 : ‖((1 / 2 : ℂ) + (I / 2) * (c M : ℂ)) * z M‖ =
      Real.sqrt (1 + c M ^ 2) / 2 := by
    rw [norm_mul, hz_norm, mul_one, norm_half_add_I_mul]
  have ht2 : ‖((1 / 2 : ℂ) - (I / 2) * (c (N - 1) : ℂ)) * z N‖ =
      Real.sqrt (1 + c (N - 1) ^ 2) / 2 := by
    rw [norm_mul, hz_norm, mul_one, norm_half_sub_I_mul]
  have ht3 :
      ‖(I / 2) * ∑ n ∈ Finset.Icc M (N - 2), ((c n - c (n + 1) : ℝ) : ℂ) * z (n + 1)‖ ≤
      (c M - c (N - 1)) / 2 := by
    rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat]
    have hsum_le :
        ‖∑ n ∈ Finset.Icc M (N - 2), ((c n - c (n + 1) : ℝ) : ℂ) * z (n + 1)‖ ≤
        c M - c (N - 1) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∑ n ∈ Finset.Icc M (N - 2), ‖((c n - c (n + 1) : ℝ) : ℂ) * z (n + 1)‖ =
          ∑ n ∈ Finset.Icc M (N - 2), (c n - c (n + 1)) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [norm_mul, hz_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (hc_anti n hn)]
      rw [hterm]
      have htel := sum_Icc_sub_succ_int c (a := M) (b := N - 2) (by omega)
      rw [show N - 2 + 1 = N - 1 by omega] at htel
      exact htel.le
    linarith
  have hM_mem_Icc : M ∈ Finset.Icc M (N - 1) := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
  have hN1_mem_Icc : N - 1 ∈ Finset.Icc M (N - 1) := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
  have hquad : Real.sqrt (1 + c M ^ 2) / 2 + Real.sqrt (1 + c (N - 1) ^ 2) / 2 +
      (c M - c (N - 1)) / 2 ≤ Real.sqrt (1 + K ^ 2) + K :=
    quad_bound_G hK_nonneg (hc_bd M hM_mem_Icc) (hc_bd (N - 1) hN1_mem_Icc)
  have hcot_eq : Real.sqrt (1 + K ^ 2) + K =
      Real.cos (π * U⁻¹ / 2) / Real.sin (π * U⁻¹ / 2) :=
    sqrt_one_add_cot_sq_add_cot hU_inv_pos hU_inv_half
  have hcot_bound : Real.cos (π * U⁻¹ / 2) / Real.sin (π * U⁻¹ / 2) ≤ (2 / π) * U := by
    have hle := cot_le_inv (α := π * U⁻¹ / 2) (by positivity)
      (by nlinarith [Real.pi_pos, hU_inv_half])
    have hinv : (π * U⁻¹ / 2)⁻¹ = (2 / π) * U := by
      have hpi : π ≠ 0 := Real.pi_ne_zero
      field_simp
    rwa [hinv] at hle
  linarith

/-! ### General reduction to the monotone `[U⁻¹, 1 - U⁻¹]` case -/

/-- Corrected Cheng–Graham Lemma 2. -/
theorem cheng_graham_lemma_2_proved :
    ∀ (f : ℝ → ℝ) (a b U : ℝ), 0 < U →
      ContDiffOn ℝ 1 f (Set.Ioc a b) →
      (MonotoneOn (derivWithin f (Set.Ioc a b)) (Set.Ioc a b) ∨
        AntitoneOn (derivWithin f (Set.Ioc a b)) (Set.Ioc a b)) →
      (∀ x ∈ Set.Ioc a b, U⁻¹ ≤ distToInteger (derivWithin f (Set.Ioc a b) x)) →
      ‖∑ n ∈ Finset.Icc (⌊a⌋ + 1) ⌊b⌋, exp (2 * π * I * f n)‖ ≤ (2 / π) * U := by
  intro f a b U hU hf hmono_or hdist
  let M : ℤ := ⌊a⌋ + 1
  let N : ℤ := ⌊b⌋
  by_cases hNM : N < M
  · have hempty : Finset.Icc M N = ∅ := Finset.Icc_eq_empty_of_lt hNM
    change ‖∑ n ∈ Finset.Icc M N, Complex.exp (2 * π * I * f n)‖ ≤ (2 / π) * U
    rw [hempty, Finset.sum_empty, norm_zero]
    positivity
  · by_cases hMeq : M = N
    · change ‖∑ n ∈ Finset.Icc M N, Complex.exp (2 * π * I * f n)‖ ≤ (2 / π) * U
      rw [← hMeq, Finset.Icc_self, Finset.sum_singleton]
      have hnorm : ‖Complex.exp (2 * π * I * f (M : ℝ))‖ = 1 := by
        rw [show (2 : ℂ) * π * I * (f (M : ℝ) : ℂ) = ((2 * π * f (M : ℝ) : ℝ) : ℂ) * I by
          push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hnorm]
      have hM_mem : (M : ℝ) ∈ Set.Ioc a b := by
        refine ⟨?_, ?_⟩
        · dsimp [M]; push_cast; exact Int.lt_floor_add_one a
        · have hMN : (M : ℝ) = (N : ℝ) := by exact_mod_cast hMeq
          rw [hMN]; exact Int.floor_le b
      have hU2 : 2 ≤ U := by
        have h1 : U⁻¹ ≤ distToInteger (derivWithin f (Set.Ioc a b) (M : ℝ)) := hdist (M : ℝ) hM_mem
        have h2 : distToInteger (derivWithin f (Set.Ioc a b) (M : ℝ)) ≤ 1 / 2 :=
          distToInteger_le_half _
        have hinv : U⁻¹ ≤ 1 / 2 := h1.trans h2
        have hmul := mul_le_mul_of_nonneg_left hinv hU.le
        rw [mul_inv_cancel₀ hU.ne'] at hmul
        linarith
      have h1_le : 1 ≤ (2 / π) * 2 := by
        rw [show (2 / π) * 2 = 4 / π by ring, le_div_iff₀ Real.pi_pos, one_mul]
        exact Real.pi_lt_four.le
      exact h1_le.trans (mul_le_mul_of_nonneg_left hU2 (by positivity))
    · have hMN : M < N := by omega
      let f' : ℝ → ℝ := derivWithin f (Set.Ioc a b)
      have hf'_cont : ContinuousOn f' (Set.Ioc a b) :=
        hf.continuousOn_derivWithin (uniqueDiffOn_Ioc a b) le_rfl
      have hM_mem : (M : ℝ) ∈ Set.Ioc a b := by
        refine ⟨?_, ?_⟩
        · dsimp [M]; push_cast; exact Int.lt_floor_add_one a
        · have hle : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN.le
          exact hle.trans (Int.floor_le b)
      let k : ℤ := ⌊f' (M : ℝ)⌋
      have hk_M : (k : ℝ) + U⁻¹ ≤ f' (M : ℝ) ∧ f' (M : ℝ) ≤ (k : ℝ) + 1 - U⁻¹ := by
        have hdM := hdist (M : ℝ) hM_mem
        have hfract : Int.fract (f' (M : ℝ)) = f' (M : ℝ) - (k : ℝ) := by
          change f' (M : ℝ) - (⌊f' (M : ℝ)⌋ : ℝ) = f' (M : ℝ) - (k : ℝ)
          rfl
        have h1 := hdM.trans (min_le_left _ _)
        have h2 := hdM.trans (min_le_right _ _)
        rw [hfract] at h1 h2
        exact ⟨by linarith, by linarith⟩
      have hU_inv_pos : 0 < U⁻¹ := inv_pos.mpr hU
      have hk_range : ∀ x ∈ Set.Ioc a b,
          (k : ℝ) + U⁻¹ ≤ f' x ∧ f' x ≤ (k : ℝ) + 1 - U⁻¹ := by
        intro x hx
        have hgt : (k : ℝ) < f' x := by
          by_contra hle
          push Not at hle
          have hsub_iv : Set.Icc (min (M : ℝ) x) (max (M : ℝ) x) ⊆ Set.Ioc a b := by
            intro y hy
            refine ⟨?_, ?_⟩
            · exact lt_of_lt_of_le (lt_min hM_mem.1 hx.1) hy.1
            · exact hy.2.trans (max_le hM_mem.2 hx.2)
          have hcont_iv : ContinuousOn f' (Set.Icc (min (M : ℝ) x) (max (M : ℝ) x)) :=
            hf'_cont.mono hsub_iv
          have hex : ∃ c ∈ Set.Icc (min (M : ℝ) x) (max (M : ℝ) x), f' c = (k : ℝ) := by
            rcases le_total (M : ℝ) x with hMx | hxM
            · rw [min_eq_left hMx, max_eq_right hMx] at hcont_iv ⊢
              exact intermediate_value_Icc' hMx hcont_iv ⟨hle, by linarith [hk_M.1]⟩
            · rw [min_eq_right hxM, max_eq_left hxM] at hcont_iv ⊢
              exact intermediate_value_Icc hxM hcont_iv ⟨hle, by linarith [hk_M.1]⟩
          rcases hex with ⟨c, hc_mem, hfc⟩
          have hc_dist := hdist c (hsub_iv hc_mem)
          change U⁻¹ ≤ distToInteger (f' c) at hc_dist
          rw [hfc, distToInteger_eq_zero_of_int] at hc_dist
          linarith
        have hlt : f' x < (k : ℝ) + 1 := by
          by_contra hge
          push Not at hge
          have hsub_iv : Set.Icc (min (M : ℝ) x) (max (M : ℝ) x) ⊆ Set.Ioc a b := by
            intro y hy
            refine ⟨?_, ?_⟩
            · exact lt_of_lt_of_le (lt_min hM_mem.1 hx.1) hy.1
            · exact hy.2.trans (max_le hM_mem.2 hx.2)
          have hcont_iv : ContinuousOn f' (Set.Icc (min (M : ℝ) x) (max (M : ℝ) x)) :=
            hf'_cont.mono hsub_iv
          have hex : ∃ c ∈ Set.Icc (min (M : ℝ) x) (max (M : ℝ) x), f' c = ((k + 1 : ℤ) : ℝ) := by
            push_cast
            rcases le_total (M : ℝ) x with hMx | hxM
            · rw [min_eq_left hMx, max_eq_right hMx] at hcont_iv ⊢
              exact intermediate_value_Icc hMx hcont_iv ⟨by linarith [hk_M.2], hge⟩
            · rw [min_eq_right hxM, max_eq_left hxM] at hcont_iv ⊢
              exact intermediate_value_Icc' hxM hcont_iv ⟨by linarith [hk_M.2], hge⟩
          rcases hex with ⟨c, hc_mem, hfc⟩
          have hc_dist := hdist c (hsub_iv hc_mem)
          change U⁻¹ ≤ distToInteger (f' c) at hc_dist
          rw [hfc, distToInteger_eq_zero_of_int] at hc_dist
          linarith
        have hfloor : ⌊f' x⌋ = k := by
          rw [Int.floor_eq_iff]
          exact ⟨hgt.le, hlt⟩
        have hfract : Int.fract (f' x) = f' x - (k : ℝ) := by
          change f' x - (⌊f' x⌋ : ℝ) = f' x - (k : ℝ)
          rw [hfloor]
        have hdx := hdist x hx
        change U⁻¹ ≤ distToInteger (f' x) at hdx
        have h1 := hdx.trans (min_le_left _ _)
        have h2 := hdx.trans (min_le_right _ _)
        rw [hfract] at h1 h2
        exact ⟨by linarith, by linarith⟩
      let g : ℝ → ℝ := fun x => f x - (k : ℝ) * x
      have hg : ContDiffOn ℝ 1 g (Set.Ioc a b) :=
        hf.sub (contDiffOn_const.mul contDiffOn_id)
      have hg' : ∀ x ∈ Set.Ioc a b, derivWithin g (Set.Ioc a b) x = f' x - (k : ℝ) := by
        intro x hx
        have hux : UniqueDiffWithinAt ℝ (Set.Ioc a b) x := uniqueDiffOn_Ioc a b x hx
        have hdf : DifferentiableWithinAt ℝ f (Set.Ioc a b) x := hf.differentiableOn_one x hx
        have hdk : DifferentiableWithinAt ℝ (fun y : ℝ => (k : ℝ) * y) (Set.Ioc a b) x :=
          (differentiable_id.const_mul (k : ℝ)).differentiableAt.differentiableWithinAt
        have hderiv_mul : derivWithin (fun y : ℝ => (k : ℝ) * y) (Set.Ioc a b) x = (k : ℝ) := by
          simpa [derivWithin_id _ _ hux] using
            derivWithin_const_mul (k : ℝ) (differentiableWithinAt_id (s := Set.Ioc a b) (x := x))
        change derivWithin (f - fun y : ℝ => (k : ℝ) * y) (Set.Ioc a b) x = f' x - (k : ℝ)
        rw [derivWithin_sub hdf hdk, hderiv_mul]
      have hnorm_g : ‖∑ n ∈ Finset.Icc M N, Complex.exp (2 * π * I * g n)‖ =
          ‖∑ n ∈ Finset.Icc M N, Complex.exp (2 * π * I * f n)‖ := by
        simpa [g] using norm_sum_exp_shift_mul (Finset.Icc M N) f k
      rw [← hnorm_g]
      rcases hmono_or with hmono | hanti
      · have hg_mono : MonotoneOn (derivWithin g (Set.Ioc a b)) (Set.Ioc a b) := by
          intro x hx y hy hxy
          rw [hg' x hx, hg' y hy]
          linarith [hmono hx hy hxy]
        have hg_bd : ∀ x ∈ Set.Ioc a b,
            U⁻¹ ≤ derivWithin g (Set.Ioc a b) x ∧ derivWithin g (Set.Ioc a b) x ≤ 1 - U⁻¹ := by
          intro x hx
          rw [hg' x hx]
          have hrx := hk_range x hx
          exact ⟨by linarith, by linarith⟩
        exact cheng_graham_lemma_2_monotone g a b U hU hMN hg hg_mono hg_bd
      · let h : ℝ → ℝ := fun x => x - g x
        have hnorm_h : ‖∑ n ∈ Finset.Icc M N, Complex.exp (2 * π * I * h n)‖ =
            ‖∑ n ∈ Finset.Icc M N, Complex.exp (2 * π * I * g n)‖ := by
          have hsum_eq : ∑ n ∈ Finset.Icc M N, Complex.exp (2 * π * I * h n) =
              ∑ n ∈ Finset.Icc M N, Complex.exp (2 * π * I * (-g n)) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            have hadd : (h (n : ℝ) : ℂ) = (-g (n : ℝ) : ℝ) + (n : ℤ) := by
              dsimp [h]; push_cast; ring
            rw [hadd, exp_two_pi_I_add_int]
            push_cast; rfl
          rw [hsum_eq, norm_sum_exp_neg]
        rw [← hnorm_h]
        have hh : ContDiffOn ℝ 1 h (Set.Ioc a b) := contDiffOn_id.sub hg
        have hh' : ∀ x ∈ Set.Ioc a b, derivWithin h (Set.Ioc a b) x = 1 - (f' x - (k : ℝ)) := by
          intro x hx
          have hux : UniqueDiffWithinAt ℝ (Set.Ioc a b) x := uniqueDiffOn_Ioc a b x hx
          have hdg : DifferentiableWithinAt ℝ g (Set.Ioc a b) x := hg.differentiableOn_one x hx
          change derivWithin (id - g) (Set.Ioc a b) x = 1 - (f' x - (k : ℝ))
          rw [derivWithin_sub differentiableWithinAt_id hdg, derivWithin_id _ _ hux, hg' x hx]
        have hh_mono : MonotoneOn (derivWithin h (Set.Ioc a b)) (Set.Ioc a b) := by
          intro x hx y hy hxy
          rw [hh' x hx, hh' y hy]
          linarith [hanti hx hy hxy]
        have hh_bd : ∀ x ∈ Set.Ioc a b,
            U⁻¹ ≤ derivWithin h (Set.Ioc a b) x ∧ derivWithin h (Set.Ioc a b) x ≤ 1 - U⁻¹ := by
          intro x hx
          rw [hh' x hx]
          have hrx := hk_range x hx
          exact ⟨by linarith, by linarith⟩
        exact cheng_graham_lemma_2_monotone h a b U hU hMN hh hh_mono hh_bd

end Hiary
