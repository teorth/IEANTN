/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenzhuo Zhao
-/
import Patel.Basic
import Patel.ChengGraham3
import Patel.WeylA
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# van der Corput `k`-th derivative exponential-sum bounds (`k = 2 .. 5`)

Implements `van_der_corput_2`, `van_der_corput_step`, and `van_der_corput_5`.
-/

namespace Patel

open Complex Real
open scoped BigOperators

/-! ### Base case `k = 2` and inductive step `van_der_corput_step` -/

/-- Second-derivative van der Corput bound on `Set.Ioo N (N + L + 1)`. -/
theorem van_der_corput_2 (f : ℝ → ℝ) (N L : ℕ) (R lam : ℝ) (hR : 2 ≤ R) (hlam : 0 < lam)
    (hf : ContDiffOn ℝ 2 f (Set.Ioo (N : ℝ) ((N + L + 1 : ℕ) : ℝ)))
    (hbd : ∀ x ∈ Set.Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ),
      lam ≤ |iteratedDeriv 2 f x| ∧ |iteratedDeriv 2 f x| ≤ R * lam) :
    ‖∑ n ∈ Finset.Icc (N + 1) (N + L), Complex.exp (2 * π * I * f n)‖ ≤
      (2.76 * R) * (L : ℝ) * lam ^ (1 / 2 : ℝ) + 5.52 * lam ^ (-(1 / 2 : ℝ)) := by
  by_cases hL0 : L = 0
  · subst hL0
    have hempty : Finset.Icc (N + 1) (N + 0) = ∅ := by
      ext n; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty, norm_zero]
    positivity
  · by_cases hlam_gt : 1 / 16 < lam
    · have htriv : ‖∑ n ∈ Finset.Icc (N + 1) (N + L), Complex.exp (2 * π * I * f n)‖ ≤ (L : ℝ) := by
        refine (norm_sum_cexp_le_card _ _).trans ?_
        rw [Nat.card_Icc]
        exact_mod_cast (by omega : N + L + 1 - (N + 1) ≤ L)
      have hsqrt_gt : (1 / 4 : ℝ) < lam ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      have h1 : (L : ℝ) ≤ 4 * (L : ℝ) * lam ^ (1 / 2 : ℝ) := by nlinarith
      have h2 : 4 * (L : ℝ) * lam ^ (1 / 2 : ℝ) ≤ (2.76 * R) * (L : ℝ) * lam ^ (1 / 2 : ℝ) := by
        have hR4 : (4 : ℝ) ≤ 2.76 * R := by linarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hR4 (by positivity)) (Real.rpow_nonneg hlam.le _)
      have h3 : 0 ≤ 5.52 * lam ^ (-(1 / 2 : ℝ)) := by positivity
      linarith
    · push Not at hlam_gt
      by_cases hL1 : L = 1
      · subst hL1
        rw [Finset.Icc_self, Finset.sum_singleton]
        have h1 : ‖Complex.exp (2 * π * I * f ((N + 1 : ℕ) : ℝ))‖ = 1 := by
          rw [show (2 : ℂ) * π * I * (f ((N + 1 : ℕ) : ℝ) : ℂ) =
            ((2 * π * f ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) * I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        have hinv : (4 : ℝ) ≤ lam ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg hlam.le, ← Real.sqrt_eq_rpow, ← inv_inv (4 : ℝ)]
          refine inv_anti₀ (Real.sqrt_pos.mpr hlam) ?_
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4⁻¹)]
          exact Real.sqrt_le_sqrt (by linarith)
        have h_nonneg : 0 ≤ (2.76 * R) * ((1 : ℕ) : ℝ) * lam ^ (1 / 2 : ℝ) := by positivity
        linarith
      · have hL2 : 2 ≤ L := by omega
        let J : Set ℝ := Set.Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ)
        let U : Set ℝ := Set.Ioo (N : ℝ) ((N + L + 1 : ℕ) : ℝ)
        have hJU : J ⊆ U := by
          intro x hx
          exact ⟨lt_of_lt_of_le (by exact_mod_cast (by omega : N < N + 1)) hx.1,
            lt_of_le_of_lt hx.2 (by exact_mod_cast (by omega : N + L < N + L + 1))⟩
        have hJ_lt : ((N + 1 : ℕ) : ℝ) < ((N + L : ℕ) : ℝ) := by
          exact_mod_cast (by omega : N + 1 < N + L)
        have hU_J : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hJ_lt
        let W : ℝ := lam⁻¹
        let V : ℝ := (R * lam)⁻¹
        have hW : 1 < W := by
          have : (16 : ℝ) ≤ W := by
            dsimp [W]
            rw [← inv_inv (16 : ℝ)]
            exact inv_anti₀ hlam (by linarith)
          linarith
        have hV : 0 < V := inv_pos.mpr (by positivity)
        have hVW : V < W := by
          dsimp [V, W]
          rw [inv_lt_inv₀ (by positivity) hlam]
          nlinarith
        have hcg3 := cheng_graham_lemma_3_proved f N L V W hV hVW hW (hf.mono hJU) ?_
        · have hV_inv : V⁻¹ = R * lam := by dsimp [V]; exact inv_inv _
          have hsqrt_le : 2 * Real.sqrt (W / π) + 1 ≤ 1.38 * lam ^ (-(1 / 2 : ℝ)) := by
            have hW_pos : 0 < W := by linarith
            have hsqrt_pi : (1.772 : ℝ) ≤ Real.sqrt π := by
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.772)]
              exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_d4])
            have hW_rpow : Real.sqrt W = lam ^ (-(1 / 2 : ℝ)) := by
              rw [Real.rpow_neg hlam.le, ← Real.sqrt_eq_rpow, Real.sqrt_inv]
            have h1 : Real.sqrt (W / π) = Real.sqrt W / Real.sqrt π := Real.sqrt_div hW_pos.le _
            have h2 : Real.sqrt W / Real.sqrt π ≤ Real.sqrt W / 1.772 :=
              div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) hsqrt_pi
            have h3 : (1 : ℝ) ≤ 0.25 * Real.sqrt W := by
              have h4 : (4 : ℝ) ≤ Real.sqrt W := by
                rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
                refine Real.sqrt_le_sqrt ?_
                dsimp [W]
                rw [show (4 : ℝ) ^ 2 = (16⁻¹)⁻¹ by norm_num]
                exact inv_anti₀ hlam (by linarith)
              linarith
            have hsqW : 0 ≤ Real.sqrt W := Real.sqrt_nonneg W
            have h2' : 2 * (Real.sqrt W / Real.sqrt π) ≤ 1.13 * Real.sqrt W := by
              calc 2 * (Real.sqrt W / Real.sqrt π)
                  ≤ 2 * (Real.sqrt W / 1.772) := by linarith
                _ = (2 / 1.772) * Real.sqrt W := by ring
                _ ≤ 1.13 * Real.sqrt W := mul_le_mul_of_nonneg_right (by norm_num) hsqW
            rw [h1, ← hW_rpow]
            linarith
          have hlam_inv : lam ^ (-(1 / 2 : ℝ)) * lam = lam ^ (1 / 2 : ℝ) := by
            conv_lhs => rhs; rw [← Real.rpow_one lam]
            rw [← Real.rpow_add hlam]
            congr 1; norm_num
          have hmul : 2 * ((L : ℝ) / V + 2) * (2 * Real.sqrt (W / π) + 1) ≤
              2 * (R * lam * (L : ℝ) + 2) * (1.38 * lam ^ (-(1 / 2 : ℝ))) := by
            refine mul_le_mul (by rw [div_eq_mul_inv, hV_inv]; exact le_of_eq (by ring))
              hsqrt_le (by positivity) (by positivity)
          have hexp : 2 * (R * lam * (L : ℝ) + 2) * (1.38 * lam ^ (-(1 / 2 : ℝ))) =
              (2.76 * R) * (L : ℝ) * lam ^ (1 / 2 : ℝ) + 5.52 * lam ^ (-(1 / 2 : ℝ)) := by
            calc 2 * (R * lam * (L : ℝ) + 2) * (1.38 * lam ^ (-(1 / 2 : ℝ)))
                = (2.76 * R) * (L : ℝ) * (lam ^ (-(1 / 2 : ℝ)) * lam) +
                    5.52 * lam ^ (-(1 / 2 : ℝ)) := by ring
              _ = (2.76 * R) * (L : ℝ) * lam ^ (1 / 2 : ℝ) +
                    5.52 * lam ^ (-(1 / 2 : ℝ)) := by rw [hlam_inv]
          exact hcg3.trans (hmul.trans_eq hexp)
        · intro x hx
          have h_eq : iteratedDerivWithin 2 f J x = iteratedDeriv 2 f x :=
            iteratedDerivWithin_eq_iteratedDeriv hU_J
              (hf.contDiffAt (isOpen_Ioo.mem_nhds (hJU hx))) hx
          rw [h_eq, inv_inv, inv_inv]
          exact hbd x hx

/-- Inductive `k`-th derivative van der Corput step (`m → m + 1`, `K → 2K + 2`). -/
theorem van_der_corput_step (m K : ℕ) (hK : 2 ≤ K) (R A B q : ℝ)
    (_hR : 2 ≤ R) (hA : 1 ≤ A) (hB : 1 ≤ B) (hq0 : 0 ≤ q) (_hq1 : q ≤ 1)
    (hIH : ∀ (N' L' : ℕ) (g : ℝ → ℝ) (μ : ℝ), 0 < μ →
      ContDiffOn ℝ m g (Set.Ioo (N' : ℝ) ((N' + L' + 1 : ℕ) : ℝ)) →
      (∀ x ∈ Set.Icc ((N' + 1 : ℕ) : ℝ) ((N' + L' : ℕ) : ℝ),
        μ ≤ |iteratedDeriv m g x| ∧ |iteratedDeriv m g x| ≤ R * μ) →
      ‖∑ n ∈ Finset.Icc (N' + 1) (N' + L'), Complex.exp (2 * π * I * g n)‖ ≤
        A * (L' : ℝ) * μ ^ (1 / (K : ℝ)) + B * (L' : ℝ) ^ q * μ ^ (-(1 / (K : ℝ))))
    (f : ℝ → ℝ) (N L : ℕ) (lam : ℝ) (hlam : 0 < lam)
    (hf : ContDiffOn ℝ (m + 1) f (Set.Ioo (N : ℝ) ((N + L + 1 : ℕ) : ℝ)))
    (hbd : ∀ x ∈ Set.Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ),
      lam ≤ |iteratedDeriv (m + 1) f x| ∧ |iteratedDeriv (m + 1) f x| ≤ R * lam) :
    ‖∑ n ∈ Finset.Icc (N + 1) (N + L), Complex.exp (2 * π * I * f n)‖ ≤
      Real.sqrt (2 + 2 * A * (2 : ℝ) ^ (1 / (K : ℝ))) * (L : ℝ) *
        lam ^ (1 / ((2 * K + 2 : ℕ) : ℝ)) +
      Real.sqrt (4 * B / ((1 - 1 / (K : ℝ)) * (2 - 1 / (K : ℝ)))) *
        (L : ℝ) ^ ((1 + q) / 2) * lam ^ (-(1 / ((2 * K + 2 : ℕ) : ℝ))) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK1 : 1 - 1 / (K : ℝ) > 0 := by
    have : (1 : ℝ) / (K : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hK)
    linarith
  have hK2 : 2 - 1 / (K : ℝ) > 0 := by linarith
  have hAnew_ge_1 : 1 ≤ Real.sqrt (2 + 2 * A * (2 : ℝ) ^ (1 / (K : ℝ))) := by
    conv_lhs => rw [← Real.sqrt_one]
    refine Real.sqrt_le_sqrt ?_
    have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / (K : ℝ)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hmul : 1 ≤ A * (2 : ℝ) ^ (1 / (K : ℝ)) :=
      one_le_mul_of_one_le_of_one_le hA h2pow
    linarith
  have hBnew_ge_1 : 1 ≤ Real.sqrt (4 * B / ((1 - 1 / (K : ℝ)) * (2 - 1 / (K : ℝ)))) := by
    conv_lhs => rw [← Real.sqrt_one]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ (mul_pos hK1 hK2)]
    have h1 : 1 - 1 / (K : ℝ) ≤ 1 := by linarith [show 0 ≤ 1 / (K : ℝ) by positivity]
    have h2 : 2 - 1 / (K : ℝ) ≤ 2 := by linarith [show 0 ≤ 1 / (K : ℝ) by positivity]
    have hprod : (1 - 1 / (K : ℝ)) * (2 - 1 / (K : ℝ)) ≤ 2 := by nlinarith
    linarith
  by_cases hL0 : L = 0
  · subst hL0
    have hempty : Finset.Icc (N + 1) (N + 0) = ∅ := by
      ext n; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty, norm_zero]
    positivity
  · have hL_pos : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr hL0
    have hL_ge_1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
    have htriv : ‖∑ n ∈ Finset.Icc (N + 1) (N + L), Complex.exp (2 * π * I * f n)‖ ≤ (L : ℝ) := by
      refine (norm_sum_cexp_le_card _ _).trans ?_
      rw [Nat.card_Icc]
      exact_mod_cast (by omega : N + L + 1 - (N + 1) ≤ L)
    let x₀ : ℝ := lam ^ (-(1 / ((K + 1 : ℕ) : ℝ)))
    have hx₀_pos : 0 < x₀ := Real.rpow_pos_of_pos hlam _
    have hKp1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
    by_cases hx₀_lt1 : x₀ < 1
    · have hlam_gt1 : 1 < lam := by
        have h1 : x₀ ^ ((K + 1 : ℕ) : ℝ) < 1 :=
          Real.rpow_lt_one hx₀_pos.le hx₀_lt1 hKp1_pos
        have h2 : x₀ ^ ((K + 1 : ℕ) : ℝ) = lam⁻¹ := by
          dsimp [x₀]
          rw [← Real.rpow_mul hlam.le, neg_mul,
            one_div_mul_cancel hKp1_pos.ne', Real.rpow_neg_one]
        rw [h2, inv_lt_one_iff₀] at h1
        rcases h1 with hneg | hgt
        · linarith
        · exact hgt
      have hlam_rpow : 1 ≤ lam ^ (1 / ((2 * K + 2 : ℕ) : ℝ)) :=
        Real.one_le_rpow hlam_gt1.le (by positivity)
      have h1 : (L : ℝ) ≤ Real.sqrt (2 + 2 * A * (2 : ℝ) ^ (1 / (K : ℝ))) * (L : ℝ) *
          lam ^ (1 / ((2 * K + 2 : ℕ) : ℝ)) := by
        have hmul : 1 ≤ Real.sqrt (2 + 2 * A * (2 : ℝ) ^ (1 / (K : ℝ))) *
            lam ^ (1 / ((2 * K + 2 : ℕ) : ℝ)) :=
          one_le_mul_of_one_le_of_one_le hAnew_ge_1 hlam_rpow
        calc (L : ℝ) = 1 * (L : ℝ) := (one_mul _).symm
          _ ≤ (Real.sqrt (2 + 2 * A * (2 : ℝ) ^ (1 / (K : ℝ))) *
                lam ^ (1 / ((2 * K + 2 : ℕ) : ℝ))) * (L : ℝ) :=
              mul_le_mul_of_nonneg_right hmul (by positivity)
          _ = _ := by ring
      have h2 : 0 ≤ Real.sqrt (4 * B / ((1 - 1 / (K : ℝ)) * (2 - 1 / (K : ℝ)))) *
          (L : ℝ) ^ ((1 + q) / 2) * lam ^ (-(1 / ((2 * K + 2 : ℕ) : ℝ))) := by positivity
      linarith
    · push Not at hx₀_lt1
      by_cases hL_lt_x₀ : (L : ℝ) < x₀
      · have hL_half : (L : ℝ) ^ (1 / 2 : ℝ) ≤ (L : ℝ) ^ ((1 + q) / 2) :=
          Real.rpow_le_rpow_of_exponent_le hL_ge_1 (by linarith)
        have hL_x₀ : (L : ℝ) ^ (1 / 2 : ℝ) ≤ lam ^ (-(1 / ((2 * K + 2 : ℕ) : ℝ))) := by
          have h1 := Real.rpow_le_rpow (by positivity) hL_lt_x₀.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
          have h2 : x₀ ^ (1 / 2 : ℝ) = lam ^ (-(1 / ((2 * K + 2 : ℕ) : ℝ))) := by
            dsimp [x₀]
            rw [← Real.rpow_mul hlam.le]
            congr 1
            have hKp1_ne : (K : ℝ) + 1 ≠ 0 := by positivity
            push_cast
            field_simp
          exact h1.trans_eq h2
        have hL_eq : (L : ℝ) = (L : ℝ) ^ (1 / 2 : ℝ) * (L : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add (by positivity : 0 < (L : ℝ))]
          norm_num
        have hbound2 : (L : ℝ) ≤
            Real.sqrt (4 * B / ((1 - 1 / (K : ℝ)) * (2 - 1 / (K : ℝ)))) *
              (L : ℝ) ^ ((1 + q) / 2) * lam ^ (-(1 / ((2 * K + 2 : ℕ) : ℝ))) := by
          have hmul : (L : ℝ) ^ (1 / 2 : ℝ) * (L : ℝ) ^ (1 / 2 : ℝ) ≤
              (L : ℝ) ^ ((1 + q) / 2) * lam ^ (-(1 / ((2 * K + 2 : ℕ) : ℝ))) :=
            mul_le_mul hL_half hL_x₀ (by positivity) (by positivity)
          have hL_le : (L : ℝ) ≤ (L : ℝ) ^ ((1 + q) / 2) * lam ^ (-(1 / ((2 * K + 2 : ℕ) : ℝ))) :=
            hL_eq.trans_le hmul
          calc (L : ℝ) = 1 * (L : ℝ) := (one_mul _).symm
            _ ≤ Real.sqrt (4 * B / ((1 - 1 / (K : ℝ)) * (2 - 1 / (K : ℝ)))) *
                ((L : ℝ) ^ ((1 + q) / 2) * lam ^ (-(1 / ((2 * K + 2 : ℕ) : ℝ)))) :=
                mul_le_mul hBnew_ge_1 hL_le (by positivity) (by positivity)
            _ = _ := by ring
        have h1 : 0 ≤ Real.sqrt (2 + 2 * A * (2 : ℝ) ^ (1 / (K : ℝ))) * (L : ℝ) *
            lam ^ (1 / ((2 * K + 2 : ℕ) : ℝ)) := by positivity
        linarith
      · push Not at hL_lt_x₀
        let H : ℕ := ⌈x₀⌉₊
        have hH_ge_1 : 1 ≤ H := Nat.ceil_pos.mpr hx₀_pos
        have hH_le_L : H ≤ L := Nat.ceil_le.2 hL_lt_x₀
        have hx₀_le_H : x₀ ≤ (H : ℝ) := Nat.le_ceil x₀
        have hH_le_2x₀ : (H : ℝ) ≤ 2 * x₀ := by
          have hlt := Nat.ceil_lt_add_one hx₀_pos.le
          linarith
        have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
        let U : Set ℝ := Set.Ioo (N : ℝ) ((N + L + 1 : ℕ) : ℝ)
        have hU_open : IsOpen U := isOpen_Ioo
        have hf_diff_m : DifferentiableOn ℝ (iteratedDerivWithin m f U) U :=
          hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast (by omega : m < m + 1))
            hU_open.uniqueDiffOn
        have hf_eq_m : Set.EqOn (iteratedDerivWithin m f U) (iteratedDeriv m f) U :=
          iteratedDerivWithin_of_isOpen hU_open
        have h_deriv_m : ∀ z ∈ U, HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f z) z := by
          intro z hz
          have h_nhds : U ∈ nhds z := hU_open.mem_nhds hz
          have hd_within : DifferentiableAt ℝ (iteratedDerivWithin m f U) z :=
            (hf_diff_m z hz).differentiableAt h_nhds
          have hd : DifferentiableAt ℝ (iteratedDeriv m f) z :=
            hd_within.congr_of_eventuallyEq
              (Filter.eventuallyEq_of_mem h_nhds (fun y hy => (hf_eq_m hy).symm))
          rw [iteratedDeriv_succ]
          exact hd.hasDerivAt
        have h_g_bound : ∀ h ∈ Finset.Icc 1 (H - 1),
            ‖∑ n ∈ Finset.Icc (N + 1) (N + L - h),
              Complex.exp (2 * π * I * (f ((n + h : ℕ) : ℝ) - f (n : ℝ)))‖ ≤
              A * (L : ℝ) * lam ^ (1 / (K : ℝ)) * (h : ℝ) ^ (1 / (K : ℝ)) +
              B * (L : ℝ) ^ q * lam ^ (-(1 / (K : ℝ))) * (h : ℝ) ^ (-(1 / (K : ℝ))) := by
          intro h hh
          rw [Finset.mem_Icc] at hh
          have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
          have hh_lt_L : h < L := by omega
          let L' : ℕ := L - h
          have hNL' : N + L' = N + L - h := by omega
          let g_h : ℝ → ℝ := fun y => f (y + (h : ℝ)) - f y
          let U' : Set ℝ := Set.Ioo (N : ℝ) ((N + L' + 1 : ℕ) : ℝ)
          have hU'_sub : U' ⊆ U := by
            intro x hx
            exact ⟨hx.1, lt_of_lt_of_le hx.2
              (by exact_mod_cast (by omega : N + L' + 1 ≤ N + L + 1))⟩
          have hU'_shift : Set.MapsTo (fun y => y + (h : ℝ)) U' U := by
            intro x hx
            refine ⟨by linarith [hx.1], ?_⟩
            have htop : ((N + L' + 1 : ℕ) : ℝ) + (h : ℝ) = ((N + L + 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : N + L' + 1 + h = N + L + 1)
            linarith [hx.2]
          have hg_cont : ContDiffOn ℝ m g_h U' := by
            have h1 : ContDiffOn ℝ (m + 1) (fun y => f (y + (h : ℝ))) U' :=
              hf.comp (contDiffOn_id.add contDiffOn_const) hU'_shift
            exact (h1.sub (hf.mono hU'_sub)).of_le (by exact_mod_cast (by omega : m ≤ m + 1))
          have hg_bd : ∀ x ∈ Set.Icc ((N + 1 : ℕ) : ℝ) ((N + L' : ℕ) : ℝ),
              (h : ℝ) * lam ≤ |iteratedDeriv m g_h x| ∧
              |iteratedDeriv m g_h x| ≤ R * ((h : ℝ) * lam) := by
            intro x hx
            have hx_U' : x ∈ U' :=
              ⟨lt_of_lt_of_le (by exact_mod_cast (by omega : N < N + 1)) hx.1,
                lt_of_le_of_lt hx.2 (by exact_mod_cast (by omega : N + L' < N + L' + 1))⟩
            have hx_U : x ∈ U := hU'_sub hx_U'
            have hxh_U : x + (h : ℝ) ∈ U := hU'_shift hx_U'
            have hf1 : ContDiffAt ℝ m (fun y => f (y + (h : ℝ))) x :=
              (hf.contDiffAt (hU_open.mem_nhds hxh_U)).comp x
                (contDiffAt_id.add contDiffAt_const) |>.of_le
                  (by exact_mod_cast (by omega : m ≤ m + 1))
            have hf2 : ContDiffAt ℝ m f x :=
              (hf.contDiffAt (hU_open.mem_nhds hx_U)).of_le
                (by exact_mod_cast (by omega : m ≤ m + 1))
            have h_id : iteratedDeriv m g_h x =
                iteratedDeriv m f (x + (h : ℝ)) - iteratedDeriv m f x := by
              dsimp [g_h]
              rw [iteratedDeriv_fun_sub hf1 hf2]
              congr 1
              exact congrFun (iteratedDeriv_comp_add_const m f (h : ℝ)) x
            have hsub_U : Set.Icc x (x + (h : ℝ)) ⊆ U := by
              intro z hz
              exact ⟨lt_of_lt_of_le hx_U.1 hz.1, lt_of_le_of_lt hz.2 hxh_U.2⟩
            have hcont_m : ContinuousOn (iteratedDeriv m f) (Set.Icc x (x + (h : ℝ))) :=
              fun z hz => (h_deriv_m z (hsub_U hz)).continuousAt.continuousWithinAt
            have hderiv_m' : ∀ z ∈ Set.Ioo x (x + (h : ℝ)),
                HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f z) z :=
              fun z hz => h_deriv_m z (hsub_U ⟨hz.1.le, hz.2.le⟩)
            obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (iteratedDeriv m f)
              (iteratedDeriv (m + 1) f) (by linarith) hcont_m hderiv_m'
            have hden : x + (h : ℝ) - x = (h : ℝ) := by ring
            rw [hden, eq_div_iff hh_pos.ne'] at hc_eq
            have hc_J : c ∈ Set.Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ) := by
              refine ⟨hx.1.trans hc_mem.1.le, ?_⟩
              have hxh_le : x + (h : ℝ) ≤ ((N + L : ℕ) : ℝ) := by
                have hcast : ((N + L' : ℕ) : ℝ) + (h : ℝ) = ((N + L : ℕ) : ℝ) := by
                  exact_mod_cast (by omega : N + L' + h = N + L)
                linarith [hx.2]
              exact hc_mem.2.le.trans hxh_le
            have hc_bd := hbd c hc_J
            rw [h_id, ← hc_eq, abs_mul, abs_of_pos hh_pos]
            exact ⟨by nlinarith [hc_bd.1], by nlinarith [hc_bd.2]⟩
          have hIH_h := hIH N L' g_h ((h : ℝ) * lam) (mul_pos hh_pos hlam) hg_cont hg_bd
          have hsum_eq : ∑ n ∈ Finset.Icc (N + 1) (N + L'), Complex.exp (2 * π * I * g_h n) =
              ∑ n ∈ Finset.Icc (N + 1) (N + L - h),
                Complex.exp (2 * π * I * (f ((n + h : ℕ) : ℝ) - f (n : ℝ))) := by
            rw [hNL']
            refine Finset.sum_congr rfl fun n _ => ?_
            dsimp [g_h]
            push_cast
            rfl
          rw [hsum_eq] at hIH_h
          have hL'_le : (L' : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : L' ≤ L)
          have hL'_q : (L' : ℝ) ^ q ≤ (L : ℝ) ^ q := Real.rpow_le_rpow (by positivity) hL'_le hq0
          have hrpow1 : ((h : ℝ) * lam) ^ (1 / (K : ℝ)) =
              lam ^ (1 / (K : ℝ)) * (h : ℝ) ^ (1 / (K : ℝ)) := by
            rw [Real.mul_rpow hh_pos.le hlam.le, mul_comm]
          have hrpow2 : ((h : ℝ) * lam) ^ (-(1 / (K : ℝ))) =
              lam ^ (-(1 / (K : ℝ))) * (h : ℝ) ^ (-(1 / (K : ℝ))) := by
            rw [Real.mul_rpow hh_pos.le hlam.le, mul_comm]
          rw [hrpow1, hrpow2] at hIH_h
          have hterm1 : A * (L' : ℝ) * (lam ^ (1 / (K : ℝ)) * (h : ℝ) ^ (1 / (K : ℝ))) ≤
              A * (L : ℝ) * lam ^ (1 / (K : ℝ)) * (h : ℝ) ^ (1 / (K : ℝ)) := by
            have hmul := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hL'_le (by positivity : 0 ≤ A))
              (by positivity : 0 ≤ lam ^ (1 / (K : ℝ)) * (h : ℝ) ^ (1 / (K : ℝ)))
            exact hmul.trans_eq (by ring)
          have hterm2 : B * (L' : ℝ) ^ q * (lam ^ (-(1 / (K : ℝ))) * (h : ℝ) ^ (-(1 / (K : ℝ)))) ≤
              B * (L : ℝ) ^ q * lam ^ (-(1 / (K : ℝ))) * (h : ℝ) ^ (-(1 / (K : ℝ))) := by
            have hmul := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hL'_q (by positivity : 0 ≤ B))
              (by positivity : 0 ≤ lam ^ (-(1 / (K : ℝ))) * (h : ℝ) ^ (-(1 / (K : ℝ))))
            exact hmul.trans_eq (by ring)
          linarith
        have hWeyl := weyl_A_process f N L H hH_ge_1
        have h_coeff : ((L + H : ℝ) / (H : ℝ)) ≤ 2 * (L : ℝ) / (H : ℝ) := by
          apply div_le_div_of_nonneg_right _ hH_pos.le
          have : (H : ℝ) ≤ (L : ℝ) := by exact_mod_cast hH_le_L
          linarith
        have h_hsum1 := sum_one_sub_div_mul_rpow_le hH_ge_1 (p := 1 / (K : ℝ)) (by positivity)
        have h_hsum2 := sum_one_sub_div_mul_neg_rpow_le hH_ge_1 (p := 1 / (K : ℝ))
          (by positivity) (by
            rw [one_div]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < K)))
        have h_inner_bd :
            (L : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 (H - 1),
              (1 - (h : ℝ) / H) *
                ‖∑ n ∈ Finset.Icc (N + 1) (N + L - h),
                  Complex.exp (2 * π * I * (f ((n + h : ℕ) : ℝ) - f (n : ℝ)))‖ ≤
            (L : ℝ) +
              A * (L : ℝ) * lam ^ (1 / (K : ℝ)) * (H : ℝ) ^ (1 + 1 / (K : ℝ)) +
              2 * B * (L : ℝ) ^ q * lam ^ (-(1 / (K : ℝ))) *
                ((H : ℝ) ^ (1 - 1 / (K : ℝ)) / ((1 - 1 / (K : ℝ)) * (2 - 1 / (K : ℝ)))) := by
          have h_sum_split :
              2 * ∑ h ∈ Finset.Icc 1 (H - 1), (1 - (h : ℝ) / H) *
                ‖∑ n ∈ Finset.Icc (N + 1) (N + L - h),
                  Complex.exp (2 * π * I * (f ((n + h : ℕ) : ℝ) - f (n : ℝ)))‖ ≤
              A * (L : ℝ) * lam ^ (1 / (K : ℝ)) *
                (2 * ∑ h ∈ Finset.Icc 1 (H - 1), (1 - (h : ℝ) / H) * (h : ℝ) ^ (1 / (K : ℝ))) +
              2 * B * (L : ℝ) ^ q * lam ^ (-(1 / (K : ℝ))) *
                ∑ h ∈ Finset.Icc 1 (H - 1), (1 - (h : ℝ) / H) * (h : ℝ) ^ (-(1 / (K : ℝ))) := by
            have hstep : ∀ h ∈ Finset.Icc 1 (H - 1),
                (1 - (h : ℝ) / H) *
                  ‖∑ n ∈ Finset.Icc (N + 1) (N + L - h),
                    Complex.exp (2 * π * I * (f ((n + h : ℕ) : ℝ) - f (n : ℝ)))‖ ≤
                A * (L : ℝ) * lam ^ (1 / (K : ℝ)) * ((1 - (h : ℝ) / H) * (h : ℝ) ^ (1 / (K : ℝ))) +
                B * (L : ℝ) ^ q * lam ^ (-(1 / (K : ℝ))) *
                  ((1 - (h : ℝ) / H) * (h : ℝ) ^ (-(1 / (K : ℝ)))) := by
              intro h hh
              have hh' := hh
              rw [Finset.mem_Icc] at hh'
              have hh_le : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : h ≤ H)
              have hc : 0 ≤ 1 - (h : ℝ) / H := by linarith [div_le_one_of_le₀ hh_le hH_pos.le]
              refine (mul_le_mul_of_nonneg_left (h_g_bound h hh) hc).trans_eq ?_
              ring
            calc 2 * ∑ h ∈ Finset.Icc 1 (H - 1), _
                ≤ 2 * ∑ h ∈ Finset.Icc 1 (H - 1),
                    (A * (L : ℝ) * lam ^ (1 / (K : ℝ)) *
                      ((1 - (h : ℝ) / H) * (h : ℝ) ^ (1 / (K : ℝ))) +
                    B * (L : ℝ) ^ q * lam ^ (-(1 / (K : ℝ))) *
                      ((1 - (h : ℝ) / H) * (h : ℝ) ^ (-(1 / (K : ℝ))))) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep) (by norm_num)
              _ = _ := by
                  rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, ← Finset.mul_sum]
                  ring
          have h1 := mul_le_mul_of_nonneg_left h_hsum1
            (by positivity : 0 ≤ A * (L : ℝ) * lam ^ (1 / (K : ℝ)))
          have h2 := mul_le_mul_of_nonneg_left h_hsum2
            (by positivity : 0 ≤ 2 * B * (L : ℝ) ^ q * lam ^ (-(1 / (K : ℝ))))
          linarith
        have h_nonneg_inner : 0 ≤ (L : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 (H - 1),
            (1 - (h : ℝ) / H) *
              ‖∑ n ∈ Finset.Icc (N + 1) (N + L - h),
                Complex.exp (2 * π * I * (f ((n + h : ℕ) : ℝ) - f (n : ℝ)))‖ := by
          refine add_nonneg (by positivity) (mul_nonneg (by norm_num) ?_)
          refine Finset.sum_nonneg fun h hh => mul_nonneg ?_ (norm_nonneg _)
          rw [Finset.mem_Icc] at hh
          have hh_le : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : h ≤ H)
          linarith [div_le_one_of_le₀ hh_le hH_pos.le]
        have h_sq_bd :
            ‖∑ n ∈ Finset.Icc (N + 1) (N + L), Complex.exp (2 * π * I * f n)‖ ^ 2 ≤
              (2 + 2 * A * (2 : ℝ) ^ (1 / (K : ℝ))) * (L : ℝ) ^ 2 *
                lam ^ (1 / ((K + 1 : ℕ) : ℝ)) +
              (4 * B / ((1 - 1 / (K : ℝ)) * (2 - 1 / (K : ℝ)))) *
                (L : ℝ) ^ (1 + q) * lam ^ (-(1 / ((K + 1 : ℕ) : ℝ))) := by
          have hcomb := hWeyl.trans (mul_le_mul h_coeff h_inner_bd h_nonneg_inner (by positivity))
          have h_inv_H : (H : ℝ)⁻¹ ≤ lam ^ (1 / ((K + 1 : ℕ) : ℝ)) := by
            have h1 : (H : ℝ)⁻¹ ≤ x₀⁻¹ := inv_anti₀ hx₀_pos hx₀_le_H
            have h2 : x₀⁻¹ = lam ^ (1 / ((K + 1 : ℕ) : ℝ)) := by
              dsimp [x₀]
              rw [← Real.rpow_neg_one, ← Real.rpow_mul hlam.le]
              congr 1; ring
            exact h1.trans_eq h2
          have h_H_pos_rpow : (H : ℝ) ^ (1 / (K : ℝ)) ≤
              (2 : ℝ) ^ (1 / (K : ℝ)) * lam ^ (-(1 / ((K * (K + 1) : ℕ) : ℝ))) := by
            have h1 := Real.rpow_le_rpow hH_pos.le hH_le_2x₀ (by positivity : 0 ≤ 1 / (K : ℝ))
            have h2 : (2 * x₀) ^ (1 / (K : ℝ)) =
                (2 : ℝ) ^ (1 / (K : ℝ)) * lam ^ (-(1 / ((K * (K + 1) : ℕ) : ℝ))) := by
              rw [Real.mul_rpow (by norm_num) hx₀_pos.le]
              congr 1
              dsimp [x₀]
              rw [← Real.rpow_mul hlam.le]
              congr 1
              have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
              have hKp1_ne : (K : ℝ) + 1 ≠ 0 := by positivity
              push_cast
              field_simp
            exact h1.trans_eq h2
          have h_H_neg_rpow : (H : ℝ) ^ (-(1 / (K : ℝ))) ≤
              lam ^ (1 / ((K * (K + 1) : ℕ) : ℝ)) := by
            have h1 := Real.rpow_le_rpow_of_nonpos hx₀_pos hx₀_le_H
              (neg_nonpos.mpr (by positivity : (0 : ℝ) ≤ 1 / (K : ℝ)))
            have h2 : x₀ ^ (-(1 / (K : ℝ))) = lam ^ (1 / ((K * (K + 1) : ℕ) : ℝ)) := by
              dsimp [x₀]
              rw [← Real.rpow_mul hlam.le]
              congr 1
              have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
              have hKp1_ne : (K : ℝ) + 1 ≠ 0 := by positivity
              push_cast
              field_simp
            exact h1.trans_eq h2
          have h_t1 : (2 * (L : ℝ) / (H : ℝ)) * (L : ℝ) ≤
              2 * (L : ℝ) ^ 2 * lam ^ (1 / ((K + 1 : ℕ) : ℝ)) := by
            calc (2 * (L : ℝ) / (H : ℝ)) * (L : ℝ)
                = 2 * (L : ℝ) ^ 2 * (H : ℝ)⁻¹ := by ring
              _ ≤ 2 * (L : ℝ) ^ 2 * lam ^ (1 / ((K + 1 : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_left h_inv_H (by positivity)
          have h_t2 : (2 * (L : ℝ) / (H : ℝ)) *
                (A * (L : ℝ) * lam ^ (1 / (K : ℝ)) * (H : ℝ) ^ (1 + 1 / (K : ℝ))) ≤
              (2 * A * (2 : ℝ) ^ (1 / (K : ℝ))) * (L : ℝ) ^ 2 *
                lam ^ (1 / ((K + 1 : ℕ) : ℝ)) := by
            have hHrpow : (H : ℝ) ^ (1 + 1 / (K : ℝ)) / (H : ℝ) = (H : ℝ) ^ (1 / (K : ℝ)) := by
              rw [Real.rpow_add hH_pos, Real.rpow_one]
              field_simp [hH_pos.ne']
            have hlam_eq : lam ^ (1 / (K : ℝ)) * lam ^ (-(1 / ((K * (K + 1) : ℕ) : ℝ))) =
                lam ^ (1 / ((K + 1 : ℕ) : ℝ)) := by
              rw [← Real.rpow_add hlam]
              congr 1
              push_cast
              have : (K : ℝ) ≠ 0 := hK_pos.ne'
              have : (K : ℝ) + 1 ≠ 0 := by linarith
              field_simp
              ring
            calc (2 * (L : ℝ) / (H : ℝ)) *
                  (A * (L : ℝ) * lam ^ (1 / (K : ℝ)) * (H : ℝ) ^ (1 + 1 / (K : ℝ)))
                = 2 * A * (L : ℝ) ^ 2 * lam ^ (1 / (K : ℝ)) *
                    ((H : ℝ) ^ (1 + 1 / (K : ℝ)) / (H : ℝ)) := by ring
              _ = 2 * A * (L : ℝ) ^ 2 * lam ^ (1 / (K : ℝ)) * (H : ℝ) ^ (1 / (K : ℝ)) := by
                  rw [hHrpow]
              _ ≤ 2 * A * (L : ℝ) ^ 2 * lam ^ (1 / (K : ℝ)) *
                    ((2 : ℝ) ^ (1 / (K : ℝ)) * lam ^ (-(1 / ((K * (K + 1) : ℕ) : ℝ)))) :=
                  mul_le_mul_of_nonneg_left h_H_pos_rpow (by positivity)
              _ = (2 * A * (2 : ℝ) ^ (1 / (K : ℝ))) * (L : ℝ) ^ 2 *
                    (lam ^ (1 / (K : ℝ)) * lam ^ (-(1 / ((K * (K + 1) : ℕ) : ℝ)))) := by ring
              _ = _ := by rw [hlam_eq]
          have h_t3 : (2 * (L : ℝ) / (H : ℝ)) *
                (2 * B * (L : ℝ) ^ q * lam ^ (-(1 / (K : ℝ))) *
                  ((H : ℝ) ^ (1 - 1 / (K : ℝ)) / ((1 - 1 / (K : ℝ)) * (2 - 1 / (K : ℝ))))) ≤
              (4 * B / ((1 - 1 / (K : ℝ)) * (2 - 1 / (K : ℝ)))) *
                (L : ℝ) ^ (1 + q) * lam ^ (-(1 / ((K + 1 : ℕ) : ℝ))) := by
            have hHrpow : (H : ℝ) ^ (1 - 1 / (K : ℝ)) / (H : ℝ) = (H : ℝ) ^ (-(1 / (K : ℝ))) := by
              rw [sub_eq_add_neg, Real.rpow_add hH_pos, Real.rpow_one]
              field_simp [hH_pos.ne']
            have hLrpow : (L : ℝ) * (L : ℝ) ^ q = (L : ℝ) ^ (1 + q) := by
              rw [Real.rpow_add (by positivity : 0 < (L : ℝ)), Real.rpow_one]
            have hlam_eq : lam ^ (-(1 / (K : ℝ))) * lam ^ (1 / ((K * (K + 1) : ℕ) : ℝ)) =
                lam ^ (-(1 / ((K + 1 : ℕ) : ℝ))) := by
              rw [← Real.rpow_add hlam]
              congr 1
              push_cast
              have : (K : ℝ) ≠ 0 := hK_pos.ne'
              have : (K : ℝ) + 1 ≠ 0 := by linarith
              field_simp
              ring
            calc (2 * (L : ℝ) / (H : ℝ)) *
                  (2 * B * (L : ℝ) ^ q * lam ^ (-(1 / (K : ℝ))) *
                    ((H : ℝ) ^ (1 - 1 / (K : ℝ)) / ((1 - 1 / (K : ℝ)) * (2 - 1 / (K : ℝ)))))
                = (4 * B / ((1 - 1 / (K : ℝ)) * (2 - 1 / (K : ℝ)))) *
                    ((L : ℝ) * (L : ℝ) ^ q) * lam ^ (-(1 / (K : ℝ))) *
                    ((H : ℝ) ^ (1 - 1 / (K : ℝ)) / (H : ℝ)) := by ring
              _ = (4 * B / ((1 - 1 / (K : ℝ)) * (2 - 1 / (K : ℝ)))) *
                    (L : ℝ) ^ (1 + q) * lam ^ (-(1 / (K : ℝ))) * (H : ℝ) ^ (-(1 / (K : ℝ))) := by
                  rw [hHrpow, hLrpow]
              _ ≤ (4 * B / ((1 - 1 / (K : ℝ)) * (2 - 1 / (K : ℝ)))) *
                    (L : ℝ) ^ (1 + q) * lam ^ (-(1 / (K : ℝ))) *
                    lam ^ (1 / ((K * (K + 1) : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_left h_H_neg_rpow (by positivity)
              _ = (4 * B / ((1 - 1 / (K : ℝ)) * (2 - 1 / (K : ℝ)))) *
                    (L : ℝ) ^ (1 + q) *
                    (lam ^ (-(1 / (K : ℝ))) * lam ^ (1 / ((K * (K + 1) : ℕ) : ℝ))) := by ring
              _ = _ := by rw [hlam_eq]
          have hdist :
              (2 * (L : ℝ) / (H : ℝ)) *
                ((L : ℝ) + A * (L : ℝ) * lam ^ (1 / (K : ℝ)) * (H : ℝ) ^ (1 + 1 / (K : ℝ)) +
                  2 * B * (L : ℝ) ^ q * lam ^ (-(1 / (K : ℝ))) *
                    ((H : ℝ) ^ (1 - 1 / (K : ℝ)) / ((1 - 1 / (K : ℝ)) * (2 - 1 / (K : ℝ))))) =
              (2 * (L : ℝ) / (H : ℝ)) * (L : ℝ) +
              (2 * (L : ℝ) / (H : ℝ)) *
                (A * (L : ℝ) * lam ^ (1 / (K : ℝ)) * (H : ℝ) ^ (1 + 1 / (K : ℝ))) +
              (2 * (L : ℝ) / (H : ℝ)) *
                (2 * B * (L : ℝ) ^ q * lam ^ (-(1 / (K : ℝ))) *
                  ((H : ℝ) ^ (1 - 1 / (K : ℝ)) / ((1 - 1 / (K : ℝ)) * (2 - 1 / (K : ℝ))))) := by
            ring
          rw [hdist] at hcomb
          linarith
        have hsqrt := Real.sqrt_le_sqrt h_sq_bd
        rw [Real.sqrt_sq (norm_nonneg _)] at hsqrt
        have hsplit_sqrt := hsqrt.trans (real_sqrt_add_le (by positivity) (by positivity))
        have hs1 : Real.sqrt ((2 + 2 * A * (2 : ℝ) ^ (1 / (K : ℝ))) * (L : ℝ) ^ 2 *
              lam ^ (1 / ((K + 1 : ℕ) : ℝ))) =
            Real.sqrt (2 + 2 * A * (2 : ℝ) ^ (1 / (K : ℝ))) * (L : ℝ) *
              lam ^ (1 / ((2 * K + 2 : ℕ) : ℝ)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_sq (by positivity)]
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlam.le]
          congr 1
          have hKp1_ne : (K : ℝ) + 1 ≠ 0 := by positivity
          push_cast
          field_simp
        have hs2 : Real.sqrt ((4 * B / ((1 - 1 / (K : ℝ)) * (2 - 1 / (K : ℝ)))) *
              (L : ℝ) ^ (1 + q) * lam ^ (-(1 / ((K + 1 : ℕ) : ℝ)))) =
            Real.sqrt (4 * B / ((1 - 1 / (K : ℝ)) * (2 - 1 / (K : ℝ)))) *
              (L : ℝ) ^ ((1 + q) / 2) * lam ^ (-(1 / ((2 * K + 2 : ℕ) : ℝ))) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
          congr 1
          · congr 1
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ (L : ℝ))]
            congr 1; ring
          · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlam.le]
            congr 1
            have hKp1_ne : (K : ℝ) + 1 ≠ 0 := by positivity
            push_cast
            field_simp
        rwa [hs1, hs2] at hsplit_sqrt

/-! ### Concrete specialization `k = 5, R = 32` -/

private lemma two_rpow_inv_nat_le {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : 0 ≤ b) (hb_pow : 2 ≤ b ^ n) :
    (2 : ℝ) ^ (1 / (n : ℝ)) ≤ b := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [← Real.rpow_le_rpow_iff (by positivity) hb hn_pos, ← Real.rpow_mul (by norm_num),
    one_div_mul_cancel hn_pos.ne', Real.rpow_one, Real.rpow_natCast]
  exact hb_pow

private lemma van_der_corput_3 (f : ℝ → ℝ) (N L : ℕ) (lam : ℝ) (hlam : 0 < lam)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo (N : ℝ) ((N + L + 1 : ℕ) : ℝ)))
    (hbd : ∀ x ∈ Set.Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ),
      lam ≤ |iteratedDeriv 3 f x| ∧ |iteratedDeriv 3 f x| ≤ 32 * lam) :
    ‖∑ n ∈ Finset.Icc (N + 1) (N + L), Complex.exp (2 * π * I * f n)‖ ≤
      16 * (L : ℝ) * lam ^ (1 / 6 : ℝ) + 5.7 * (L : ℝ) ^ (1 / 2 : ℝ) * lam ^ (-(1 / 6 : ℝ)) := by
  have hIH : ∀ (N' L' : ℕ) (g : ℝ → ℝ) (μ : ℝ), 0 < μ →
      ContDiffOn ℝ 2 g (Set.Ioo (N' : ℝ) ((N' + L' + 1 : ℕ) : ℝ)) →
      (∀ x ∈ Set.Icc ((N' + 1 : ℕ) : ℝ) ((N' + L' : ℕ) : ℝ),
        μ ≤ |iteratedDeriv 2 g x| ∧ |iteratedDeriv 2 g x| ≤ 32 * μ) →
      ‖∑ n ∈ Finset.Icc (N' + 1) (N' + L'), Complex.exp (2 * π * I * g n)‖ ≤
        88.32 * (L' : ℝ) * μ ^ (1 / (2 : ℕ) : ℝ) +
        5.52 * (L' : ℝ) ^ (0 : ℝ) * μ ^ (-(1 / (2 : ℕ) : ℝ)) := by
    intro N' L' g μ hμ hg hgb
    have h2 := van_der_corput_2 g N' L' 32 μ (by norm_num) hμ hg hgb
    norm_num only [Real.rpow_zero] at h2 ⊢
    linarith [show (2.76 : ℝ) * 32 = 88.32 by norm_num]
  have hstep := van_der_corput_step 2 2 (by omega) 32 88.32 5.52 0
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) hIH f N L lam hlam hf hbd
  have hA : Real.sqrt (2 + 2 * 88.32 * (2 : ℝ) ^ (1 / ((2 : ℕ) : ℝ))) ≤ 16 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have h2 : (2 : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) ≤ 1.42 :=
      two_rpow_inv_nat_le (by omega) (by norm_num) (by norm_num)
    nlinarith
  have hB : Real.sqrt (4 * 5.52 / ((1 - 1 / ((2 : ℕ) : ℝ)) * (2 - 1 / ((2 : ℕ) : ℝ)))) ≤ 5.7 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    norm_num
  have hpow1 : (1 : ℝ) / ((2 * 2 + 2 : ℕ) : ℝ) = 1 / 6 := by norm_num
  have hpow2 : (1 + (0 : ℝ)) / 2 = 1 / 2 := by norm_num
  rw [hpow1, hpow2] at hstep
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ (L : ℝ)))
    (by positivity : 0 ≤ lam ^ (1 / 6 : ℝ))
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ (L : ℝ) ^ (1 / 2 : ℝ)))
    (by positivity : 0 ≤ lam ^ (-(1 / 6 : ℝ)))
  linarith

private lemma van_der_corput_4 (f : ℝ → ℝ) (N L : ℕ) (lam : ℝ) (hlam : 0 < lam)
    (hf : ContDiffOn ℝ 4 f (Set.Ioo (N : ℝ) ((N + L + 1 : ℕ) : ℝ)))
    (hbd : ∀ x ∈ Set.Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ),
      lam ≤ |iteratedDeriv 4 f x| ∧ |iteratedDeriv 4 f x| ≤ 32 * lam) :
    ‖∑ n ∈ Finset.Icc (N + 1) (N + L), Complex.exp (2 * π * I * f n)‖ ≤
      6.2 * (L : ℝ) * lam ^ (1 / 14 : ℝ) + 3.9 * (L : ℝ) ^ (3 / 4 : ℝ) * lam ^ (-(1 / 14 : ℝ)) := by
  have hIH : ∀ (N' L' : ℕ) (g : ℝ → ℝ) (μ : ℝ), 0 < μ →
      ContDiffOn ℝ 3 g (Set.Ioo (N' : ℝ) ((N' + L' + 1 : ℕ) : ℝ)) →
      (∀ x ∈ Set.Icc ((N' + 1 : ℕ) : ℝ) ((N' + L' : ℕ) : ℝ),
        μ ≤ |iteratedDeriv 3 g x| ∧ |iteratedDeriv 3 g x| ≤ 32 * μ) →
      ‖∑ n ∈ Finset.Icc (N' + 1) (N' + L'), Complex.exp (2 * π * I * g n)‖ ≤
        16 * (L' : ℝ) * μ ^ (1 / ((6 : ℕ) : ℝ)) +
        5.7 * (L' : ℝ) ^ (1 / 2 : ℝ) * μ ^ (-(1 / ((6 : ℕ) : ℝ))) := by
    intro N' L' g μ hμ hg hgb
    simpa [show (1 : ℝ) / ((6 : ℕ) : ℝ) = 1 / 6 by norm_num] using
      van_der_corput_3 g N' L' μ hμ hg hgb
  have hstep := van_der_corput_step 3 6 (by omega) 32 16 5.7 (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hIH f N L lam hlam hf hbd
  have hA : Real.sqrt (2 + 2 * 16 * (2 : ℝ) ^ (1 / ((6 : ℕ) : ℝ))) ≤ 6.2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have h2 : (2 : ℝ) ^ (1 / ((6 : ℕ) : ℝ)) ≤ 1.13 :=
      two_rpow_inv_nat_le (by omega) (by norm_num) (by norm_num)
    nlinarith
  have hB : Real.sqrt (4 * 5.7 / ((1 - 1 / ((6 : ℕ) : ℝ)) * (2 - 1 / ((6 : ℕ) : ℝ)))) ≤ 3.9 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    norm_num
  have hpow1 : (1 : ℝ) / ((2 * 6 + 2 : ℕ) : ℝ) = 1 / 14 := by norm_num
  have hpow2 : (1 + (1 / 2 : ℝ)) / 2 = 3 / 4 := by norm_num
  rw [hpow1, hpow2] at hstep
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ (L : ℝ)))
    (by positivity : 0 ≤ lam ^ (1 / 14 : ℝ))
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ (L : ℝ) ^ (3 / 4 : ℝ)))
    (by positivity : 0 ≤ lam ^ (-(1 / 14 : ℝ)))
  linarith

/-- Concrete `k = 5, R = 32` van der Corput exponential-sum bound. -/
theorem van_der_corput_5 (f : ℝ → ℝ) (N L : ℕ) (lam : ℝ) (hlam : 0 < lam)
    (hf : ContDiffOn ℝ 5 f (Set.Ioo (N : ℝ) ((N + L + 1 : ℕ) : ℝ)))
    (hbd : ∀ x ∈ Set.Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ),
      lam ≤ |iteratedDeriv 5 f x| ∧ |iteratedDeriv 5 f x| ≤ 32 * lam) :
    ‖∑ n ∈ Finset.Icc (N + 1) (N + L), Complex.exp (2 * π * I * f n)‖ ≤
      3.9 * (L : ℝ) * lam ^ (1 / 30 : ℝ) +
        3.0 * (L : ℝ) ^ (7 / 8 : ℝ) * lam ^ (-(1 / 30 : ℝ)) := by
  have hIH : ∀ (N' L' : ℕ) (g : ℝ → ℝ) (μ : ℝ), 0 < μ →
      ContDiffOn ℝ 4 g (Set.Ioo (N' : ℝ) ((N' + L' + 1 : ℕ) : ℝ)) →
      (∀ x ∈ Set.Icc ((N' + 1 : ℕ) : ℝ) ((N' + L' : ℕ) : ℝ),
        μ ≤ |iteratedDeriv 4 g x| ∧ |iteratedDeriv 4 g x| ≤ 32 * μ) →
      ‖∑ n ∈ Finset.Icc (N' + 1) (N' + L'), Complex.exp (2 * π * I * g n)‖ ≤
        6.2 * (L' : ℝ) * μ ^ (1 / ((14 : ℕ) : ℝ)) +
        3.9 * (L' : ℝ) ^ (3 / 4 : ℝ) * μ ^ (-(1 / ((14 : ℕ) : ℝ))) := by
    intro N' L' g μ hμ hg hgb
    simpa [show (1 : ℝ) / ((14 : ℕ) : ℝ) = 1 / 14 by norm_num] using
      van_der_corput_4 g N' L' μ hμ hg hgb
  have hstep := van_der_corput_step 4 14 (by omega) 32 6.2 3.9 (3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hIH f N L lam hlam hf hbd
  have hA : Real.sqrt (2 + 2 * 6.2 * (2 : ℝ) ^ (1 / ((14 : ℕ) : ℝ))) ≤ 3.9 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have h2 : (2 : ℝ) ^ (1 / ((14 : ℕ) : ℝ)) ≤ 1.06 :=
      two_rpow_inv_nat_le (by omega) (by norm_num) (by norm_num)
    nlinarith
  have hB : Real.sqrt (4 * 3.9 / ((1 - 1 / ((14 : ℕ) : ℝ)) * (2 - 1 / ((14 : ℕ) : ℝ)))) ≤ 3.0 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    norm_num
  have hpow1 : (1 : ℝ) / ((2 * 14 + 2 : ℕ) : ℝ) = 1 / 30 := by norm_num
  have hpow2 : (1 + (3 / 4 : ℝ)) / 2 = 7 / 8 := by norm_num
  rw [hpow1, hpow2] at hstep
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ (L : ℝ)))
    (by positivity : 0 ≤ lam ^ (1 / 30 : ℝ))
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ (L : ℝ) ^ (7 / 8 : ℝ)))
    (by positivity : 0 ≤ lam ^ (-(1 / 30 : ℝ)))
  linarith

end Patel
