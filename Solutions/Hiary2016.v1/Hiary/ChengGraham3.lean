/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenzhuo Zhao
-/
import Hiary.ChengGraham2
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Corrected Cheng–Graham Lemma 3

Proves `‖∑_{n=N+1}^{N+L} exp(2πi f(n))‖ ≤ 2 * (L / V + 2) * (2 √(W / π) + 1)` under
`ContDiffOn ℝ 2 f [N+1, N+L]` and `W⁻¹ ≤ |f''| ≤ V⁻¹` on `[N+1, N+L]`.
-/

namespace Hiary

open Complex Real
open scoped BigOperators

private lemma cheng_graham_lemma_3_pos (f : ℝ → ℝ) (N L : ℕ) (hL : 2 ≤ L)
    (V W : ℝ) (hV : 0 < V) (hW : 1 < W)
    (hf : ContDiffOn ℝ 2 f (Set.Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ)))
    (hbd : ∀ x ∈ Set.Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ),
      W⁻¹ ≤ iteratedDerivWithin 2 f (Set.Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ)) x ∧
      iteratedDerivWithin 2 f (Set.Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ)) x ≤ V⁻¹) :
    ‖∑ n ∈ Finset.Icc (N + 1) (N + L), Complex.exp (2 * π * I * f n)‖ ≤
      2 * ((L : ℝ) / V + 2) * (2 * Real.sqrt (W / π) + 1) := by
  let a₀ : ℝ := ((N + 1 : ℕ) : ℝ)
  let b₀ : ℝ := ((N + L : ℕ) : ℝ)
  let J : Set ℝ := Set.Icc a₀ b₀
  have ha₀b₀ : a₀ < b₀ := by dsimp [a₀, b₀]; exact_mod_cast (by omega : N + 1 < N + L)
  have hU : UniqueDiffOn ℝ J := uniqueDiffOn_Icc ha₀b₀
  let f' : ℝ → ℝ := derivWithin f J
  let f'' : ℝ → ℝ := iteratedDerivWithin 2 f J
  have hf'_eq : f' = iteratedDerivWithin 1 f J := by
    ext x; simp [f', iteratedDerivWithin_succ']
  have hf'_diff : DifferentiableOn ℝ f' J := by
    rw [hf'_eq]
    exact hf.differentiableOn_iteratedDerivWithin (by norm_num) hU
  have hf''_eq : f'' = derivWithin f' J := by
    dsimp [f'']
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, ← hf'_eq]
  have hmvt : ∀ x y : ℝ, x ∈ J → y ∈ J → x ≤ y →
      W⁻¹ * (y - x) ≤ f' y - f' x ∧ f' y - f' x ≤ V⁻¹ * (y - x) := by
    intro x y hx hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · have hsub : Set.Icc x y ⊆ J := Set.Icc_subset_Icc hx.1 hy.2
      have hcont : ContinuousOn f' (Set.Icc x y) := hf'_diff.continuousOn.mono hsub
      have hderiv : ∀ z ∈ Set.Ioo x y, HasDerivAt f' (f'' z) z := by
        intro z hz
        have h_nhds : J ∈ nhds z :=
          Filter.mem_of_superset (Ioo_mem_nhds hz.1 hz.2) (fun u hu => hsub ⟨hu.1.le, hu.2.le⟩)
        have hd_at : DifferentiableAt ℝ f' z :=
          (hf'_diff z (hsub ⟨hz.1.le, hz.2.le⟩)).differentiableAt h_nhds
        rw [hf''_eq, derivWithin_of_mem_nhds h_nhds]
        exact hd_at.hasDerivAt
      obtain ⟨c, hc_mem, hslope⟩ := exists_hasDerivAt_eq_slope f' f'' hlt hcont hderiv
      have hcI : c ∈ J := hsub ⟨hc_mem.1.le, hc_mem.2.le⟩
      have hc_bd := hbd c hcI
      have hyx_pos : 0 < y - x := sub_pos.mpr hlt
      have hdiff_eq : f' y - f' x = f'' c * (y - x) := by
        rw [hslope, div_mul_cancel₀ _ hyx_pos.ne']
      rw [hdiff_eq]
      exact ⟨mul_le_mul_of_nonneg_right hc_bd.1 hyx_pos.le,
        mul_le_mul_of_nonneg_right hc_bd.2 hyx_pos.le⟩
  have hf'_strict : StrictMonoOn f' J := by
    intro x hx y hy hxy
    have hlo := (hmvt x y hx hy hxy.le).1
    have hpos : 0 < W⁻¹ * (y - x) := mul_pos (inv_pos.mpr (by linarith)) (sub_pos.mpr hxy)
    linarith
  have ha₀_mem : a₀ ∈ J := ⟨le_rfl, ha₀b₀.le⟩
  have hb₀_mem : b₀ ∈ J := ⟨ha₀b₀.le, le_rfl⟩
  let α : ℝ := f' a₀
  let β : ℝ := f' b₀
  have hβα : β - α ≤ (L : ℝ) / V := by
    have hhi := (hmvt a₀ b₀ ha₀_mem hb₀_mem ha₀b₀.le).2
    have hlen : b₀ - a₀ = (L : ℝ) - 1 := by dsimp [a₀, b₀]; push_cast; ring
    rw [hlen] at hhi
    have hV_nonneg : 0 ≤ V⁻¹ := (inv_pos.mpr hV).le
    have hL_le : V⁻¹ * ((L : ℝ) - 1) ≤ V⁻¹ * (L : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) hV_nonneg
    have hdiv : V⁻¹ * (L : ℝ) = (L : ℝ) / V := by rw [div_eq_mul_inv, mul_comm]
    linarith
  let η : ℝ := min (1 / 2 : ℝ) (1 / Real.sqrt (π * W))
  have hπW_pos : 0 < π * W := mul_pos Real.pi_pos (by linarith)
  have hη_pos : 0 < η := lt_min (by norm_num) (one_div_pos.mpr (Real.sqrt_pos.mpr hπW_pos))
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  let S : Finset ℕ := Finset.Icc (N + 1) (N + L)
  let M_set : Finset ℤ := Finset.Icc ⌊α + η⌋ ⌊β + η⌋
  have hn_mem_I : ∀ n ∈ S, (n : ℝ) ∈ J := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    exact ⟨by dsimp [a₀]; exact_mod_cast hn.1, by dsimp [b₀]; exact_mod_cast hn.2⟩
  have hmaps : ∀ n ∈ S, ⌊f' (n : ℝ) + η⌋ ∈ M_set := by
    intro n hn
    have hnI := hn_mem_I n hn
    rw [Finset.mem_Icc] at hn ⊢
    have h1 : α ≤ f' (n : ℝ) :=
      hf'_strict.monotoneOn ha₀_mem hnI (by dsimp [a₀]; exact_mod_cast hn.1)
    have h2 : f' (n : ℝ) ≤ β :=
      hf'_strict.monotoneOn hnI hb₀_mem (by dsimp [b₀]; exact_mod_cast hn.2)
    exact ⟨Int.floor_mono (by linarith), Int.floor_mono (by linarith)⟩
  have h_fiber_eq :
      ∑ n ∈ S, Complex.exp (2 * π * I * f n) =
        ∑ m ∈ M_set, ∑ n ∈ S.filter (fun n : ℕ => ⌊f' (n : ℝ) + η⌋ = m),
          Complex.exp (2 * π * I * f n) :=
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  have hcard_M : (M_set.card : ℝ) ≤ (L : ℝ) / V + 2 := by
    by_cases hle : ⌊β + η⌋ < ⌊α + η⌋
    · have hempty : M_set = ∅ := Finset.Icc_eq_empty_of_lt hle
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
    · push Not at hle
      have hcard_Z : (M_set.card : ℤ) = ⌊β + η⌋ + 1 - ⌊α + η⌋ := by
        dsimp [M_set]
        rw [Int.card_Icc]
        omega
      have hcard_R : (M_set.card : ℝ) = (⌊β + η⌋ : ℝ) + 1 - (⌊α + η⌋ : ℝ) := by
        exact_mod_cast hcard_Z
      have h1 : (⌊β + η⌋ : ℝ) ≤ β + η := Int.floor_le _
      have h2 : α + η - 1 < (⌊α + η⌋ : ℝ) := by linarith [Int.lt_floor_add_one (α + η)]
      linarith
  have h_each_fiber : ∀ m ∈ M_set,
      ‖∑ n ∈ S.filter (fun n : ℕ => ⌊f' (n : ℝ) + η⌋ = m), Complex.exp (2 * π * I * f n)‖ ≤
        2 * (2 * Real.sqrt (W / π) + 1) := by
    intro m _
    let F_m : Finset ℕ := S.filter (fun n => ⌊f' (n : ℝ) + η⌋ = m)
    let B_m : Finset ℕ := F_m.filter (fun n => f' (n : ℝ) ≤ (m : ℝ) + η)
    let G_m : Finset ℕ := F_m.filter (fun n => ¬(f' (n : ℝ) ≤ (m : ℝ) + η))
    have hsplit_BG :
        ∑ n ∈ F_m, Complex.exp (2 * π * I * f n) =
          (∑ n ∈ B_m, Complex.exp (2 * π * I * f n)) +
          ∑ n ∈ G_m, Complex.exp (2 * π * I * f n) := by
      dsimp [B_m, G_m]
      exact (Finset.sum_filter_add_sum_filter_not
        F_m (fun n => f' (n : ℝ) ≤ (m : ℝ) + η) _).symm
    have hF_range : ∀ n ∈ F_m, (m : ℝ) - η ≤ f' (n : ℝ) ∧ f' (n : ℝ) < (m : ℝ) + 1 - η := by
      intro n hn
      rw [Finset.mem_filter] at hn
      have hfl := Int.floor_eq_iff.1 hn.2
      exact ⟨by linarith [hfl.1], by linarith [hfl.2]⟩
    have hB_bound : ‖∑ n ∈ B_m, Complex.exp (2 * π * I * f n)‖ ≤ 2 * η * W + 1 := by
      by_cases hB : B_m.Nonempty
      · let n_min : ℕ := B_m.min' hB
        let n_max : ℕ := B_m.max' hB
        have hn_min_mem : n_min ∈ B_m := Finset.min'_mem B_m hB
        have hn_max_mem : n_max ∈ B_m := Finset.max'_mem B_m hB
        have hn_min_F : n_min ∈ F_m := (Finset.mem_filter.1 hn_min_mem).1
        have hn_max_F : n_max ∈ F_m := (Finset.mem_filter.1 hn_max_mem).1
        have hn_min_S : n_min ∈ S := (Finset.mem_filter.1 hn_min_F).1
        have hn_max_S : n_max ∈ S := (Finset.mem_filter.1 hn_max_F).1
        have hmin_le_max : n_min ≤ n_max := Finset.min'_le B_m n_max hn_max_mem
        have hcard_le : B_m.card ≤ n_max + 1 - n_min := by
          have hsub : B_m ⊆ Finset.Icc n_min n_max := by
            intro n hn
            exact Finset.mem_Icc.2 ⟨Finset.min'_le B_m n hn, Finset.le_max' B_m n hn⟩
          have hc := Finset.card_le_card hsub
          rwa [Nat.card_Icc] at hc
        have hmvt_lo := (hmvt (n_min : ℝ) (n_max : ℝ) (hn_mem_I n_min hn_min_S)
          (hn_mem_I n_max hn_max_S) (by exact_mod_cast hmin_le_max)).1
        have hdiff_hi : f' (n_max : ℝ) - f' (n_min : ℝ) ≤ 2 * η := by
          have h1 := (Finset.mem_filter.1 hn_max_mem).2
          have h2 := (hF_range n_min hn_min_F).1
          linarith
        have hW_pos : 0 < W := by linarith
        have hlen_le : (n_max : ℝ) - (n_min : ℝ) ≤ 2 * η * W := by
          have hmul := mul_le_mul_of_nonneg_left (hmvt_lo.trans hdiff_hi) hW_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hW_pos.ne', one_mul,
            show W * (2 * η) = 2 * η * W by ring] at hmul
        have hcard_R : (B_m.card : ℝ) ≤ 2 * η * W + 1 := by
          have hc1 : (B_m.card : ℝ) ≤ (n_max : ℝ) - (n_min : ℝ) + 1 := by
            have hc_nat : B_m.card + n_min ≤ n_max + 1 := by omega
            have hc_real : (B_m.card : ℝ) + (n_min : ℝ) ≤ (n_max : ℝ) + 1 := by
              exact_mod_cast hc_nat
            linarith
          linarith
        have hsum_le : ‖∑ n ∈ B_m, Complex.exp (2 * π * I * f n)‖ ≤ (B_m.card : ℝ) := by
          refine (norm_sum_le _ _).trans ?_
          have h1 : ∑ n ∈ B_m, ‖Complex.exp (2 * π * I * f n)‖ = ∑ _ ∈ B_m, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [show (2 : ℂ) * π * I * (f (n : ℝ) : ℂ) = ((2 * π * f (n : ℝ) : ℝ) : ℂ) * I by
              push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I _
          rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact hsum_le.trans hcard_R
      · rw [Finset.not_nonempty_iff_eq_empty.1 hB, Finset.sum_empty, norm_zero]
        positivity
    rw [hsplit_BG]
    refine (norm_add_le _ _).trans ?_
    by_cases hW_le : W ≤ 4 / π
    · have hπW_le : π * W ≤ 4 := by
        calc π * W ≤ π * (4 / π) := mul_le_mul_of_nonneg_left hW_le Real.pi_pos.le
          _ = 4 := mul_div_cancel₀ 4 Real.pi_ne_zero
      have hsqrt_le : Real.sqrt (π * W) ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by linarith)
      have hη_eq : η = 1 / 2 := by
        refine min_eq_left ?_
        rw [one_div, one_div, inv_le_inv₀ (by norm_num) (Real.sqrt_pos.mpr hπW_pos)]
        exact hsqrt_le
      have hG_empty : G_m = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro n hn
        rw [Finset.mem_filter] at hn
        have hhi := (hF_range n hn.1).2
        rw [hη_eq] at hhi
        have hlt := hn.2
        rw [hη_eq] at hlt
        linarith
      rw [hG_empty, Finset.sum_empty, norm_zero, add_zero]
      have hW_lt_2 : W < 4 / 3 := by
        have h3 : (4 : ℝ) / π < 4 / 3 :=
          div_lt_div_of_pos_left (by norm_num) (by norm_num) Real.pi_gt_three
        linarith
      have hB' : ‖∑ n ∈ B_m, Complex.exp (2 * π * I * f n)‖ ≤ W + 1 := by
        rw [hη_eq] at hB_bound
        linarith
      have hsqrt_gt : 1 / 2 < Real.sqrt (W / π) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        refine Real.sqrt_lt_sqrt (by norm_num) ?_
        rw [lt_div_iff₀ Real.pi_pos]
        linarith [Real.pi_lt_four]
      linarith
    · push Not at hW_le
      have h4_lt_πW : 4 < π * W := by
        calc 4 = π * (4 / π) := (mul_div_cancel₀ 4 Real.pi_ne_zero).symm
          _ < π * W := mul_lt_mul_of_pos_left hW_le Real.pi_pos
      have h2_lt_sqrt : 2 < Real.sqrt (π * W) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      have hη_eq : η = 1 / Real.sqrt (π * W) := by
        refine min_eq_right ?_
        rw [one_div, one_div, inv_le_inv₀ (Real.sqrt_pos.mpr hπW_pos) (by norm_num)]
        exact h2_lt_sqrt.le
      have h2ηW : 2 * η * W = 2 * Real.sqrt (W / π) := by
        rw [hη_eq]
        have hsq : Real.sqrt (W / π) * Real.sqrt (π * W) = W := by
          rw [← Real.sqrt_mul (by positivity)]
          have hmul : W / π * (π * W) = W ^ 2 := by
            field_simp [Real.pi_ne_zero]
          rw [hmul, Real.sqrt_sq (by linarith)]
        have hsqrt_ne : Real.sqrt (π * W) ≠ 0 := (Real.sqrt_pos.mpr hπW_pos).ne'
        field_simp [hsqrt_ne]
        linarith
      have hB' :
          ‖∑ n ∈ B_m, Complex.exp (2 * π * I * f n)‖ ≤ 2 * Real.sqrt (W / π) + 1 := by
        linarith
      have hG_bound :
          ‖∑ n ∈ G_m, Complex.exp (2 * π * I * f n)‖ ≤ 1 + 2 * Real.sqrt (W / π) := by
        by_cases hG : G_m.Nonempty
        · let n_min : ℕ := G_m.min' hG
          let n_max : ℕ := G_m.max' hG
          have hn_min_mem : n_min ∈ G_m := Finset.min'_mem G_m hG
          have hn_max_mem : n_max ∈ G_m := Finset.max'_mem G_m hG
          have hn_min_F : n_min ∈ F_m := (Finset.mem_filter.1 hn_min_mem).1
          have hn_max_F : n_max ∈ F_m := (Finset.mem_filter.1 hn_max_mem).1
          have hn_min_S : n_min ∈ S := (Finset.mem_filter.1 hn_min_F).1
          have hn_max_S : n_max ∈ S := (Finset.mem_filter.1 hn_max_F).1
          have hmin_le_max : n_min ≤ n_max := Finset.min'_le G_m n_max hn_max_mem
          have hG_eq_Icc : G_m = Finset.Icc n_min n_max := by
            ext n
            constructor
            · intro hn
              exact Finset.mem_Icc.2 ⟨Finset.min'_le G_m n hn, Finset.le_max' G_m n hn⟩
            · intro hn
              rw [Finset.mem_Icc] at hn
              have hnS : n ∈ S := by
                rw [Finset.mem_Icc] at hn_min_S hn_max_S ⊢
                omega
              have hnI := hn_mem_I n hnS
              have hlo : f' (n_min : ℝ) ≤ f' (n : ℝ) :=
                hf'_strict.monotoneOn (hn_mem_I n_min hn_min_S) hnI (by exact_mod_cast hn.1)
              have hhi : f' (n : ℝ) ≤ f' (n_max : ℝ) :=
                hf'_strict.monotoneOn hnI (hn_mem_I n_max hn_max_S) (by exact_mod_cast hn.2)
              have hgt_min : (m : ℝ) + η < f' (n_min : ℝ) := by
                have := (Finset.mem_filter.1 hn_min_mem).2
                linarith
              have hlt_max : f' (n_max : ℝ) < (m : ℝ) + 1 - η := (hF_range n_max hn_max_F).2
              have hfl : ⌊f' (n : ℝ) + η⌋ = m := by
                rw [Int.floor_eq_iff]
                exact ⟨by linarith, by linarith⟩
              refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hnS, hfl⟩, ?_⟩
              linarith
          have hIcc_split : Finset.Icc n_min n_max =
              insert n_min (Finset.Icc (n_min + 1) n_max) := by
            ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot_min : n_min ∉ Finset.Icc (n_min + 1) n_max := by
            simp only [Finset.mem_Icc]; omega
          rw [hG_eq_Icc, hIcc_split, Finset.sum_insert hnot_min]
          refine (norm_add_le _ _).trans ?_
          have hfirst : ‖Complex.exp (2 * π * I * f (n_min : ℝ))‖ = 1 := by
            rw [show (2 : ℂ) * π * I * (f (n_min : ℝ) : ℂ) =
              ((2 * π * f (n_min : ℝ) : ℝ) : ℂ) * I by push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I _
          have h_sub_Ioc : Set.Ioc (n_min : ℝ) (n_max : ℝ) ⊆ J := by
            intro x hx
            have hminI := hn_mem_I n_min hn_min_S
            have hmaxI := hn_mem_I n_max hn_max_S
            exact ⟨hminI.1.trans hx.1.le, hx.2.trans hmaxI.2⟩
          have h_deriv_eq : ∀ x ∈ Set.Ioc (n_min : ℝ) (n_max : ℝ),
              derivWithin f (Set.Ioc (n_min : ℝ) (n_max : ℝ)) x = f' x := by
            intro x hx
            exact derivWithin_subset h_sub_Ioc (uniqueDiffOn_Ioc _ _ x hx)
              ((hf.differentiableOn (by norm_num)) x (h_sub_Ioc hx))
          have h_lemma2 := cheng_graham_lemma_2_proved f (n_min : ℝ) (n_max : ℝ) η⁻¹
            (inv_pos.mpr hη_pos) ((hf.mono h_sub_Ioc).of_le (by norm_num)) ?_ ?_
          · rw [sum_Icc_floor_nat_real n_min n_max
                (fun x => Complex.exp (2 * π * I * f x))] at h_lemma2
            have h2piη : (2 / π) * η⁻¹ = 2 * Real.sqrt (W / π) := by
              rw [hη_eq, one_div, inv_inv]
              have hsq : Real.sqrt (π * W) / π = Real.sqrt (W / π) := by
                rw [show W / π = (π * W) / π ^ 2 by field_simp [Real.pi_ne_zero],
                  Real.sqrt_div (by positivity), Real.sqrt_sq Real.pi_pos.le]
              linarith [show (2 / π) * Real.sqrt (π * W) = 2 * (Real.sqrt (π * W) / π) by ring]
            linarith
          · refine Or.inl ?_
            intro x hx y hy hxy
            rw [h_deriv_eq x hx, h_deriv_eq y hy]
            exact hf'_strict.monotoneOn (h_sub_Ioc hx) (h_sub_Ioc hy) hxy
          · intro x hx
            rw [h_deriv_eq x hx, inv_inv]
            have hgt_min : (m : ℝ) + η < f' (n_min : ℝ) := by
              have := (Finset.mem_filter.1 hn_min_mem).2; linarith
            have hlt_max : f' (n_max : ℝ) < (m : ℝ) + 1 - η :=
              (hF_range n_max hn_max_F).2
            have hlt1 : f' (n_min : ℝ) < f' x :=
              hf'_strict (hn_mem_I n_min hn_min_S) (h_sub_Ioc hx) hx.1
            have hle2 : f' x ≤ f' (n_max : ℝ) :=
              hf'_strict.monotoneOn (h_sub_Ioc hx) (hn_mem_I n_max hn_max_S) hx.2
            exact distToInteger_ge_of_mem_Icc (k := m)
              (by linarith) (by linarith) hη_pos.le
        · rw [Finset.not_nonempty_iff_eq_empty.1 hG, Finset.sum_empty, norm_zero]
          positivity
      linarith
  rw [h_fiber_eq]
  refine (norm_sum_le _ _).trans ?_
  have hsum_le :
      ∑ m ∈ M_set,
          ‖∑ n ∈ S.filter (fun n : ℕ => ⌊f' (n : ℝ) + η⌋ = m), Complex.exp (2 * π * I * f n)‖ ≤
        ∑ _ ∈ M_set, 2 * (2 * Real.sqrt (W / π) + 1) :=
    Finset.sum_le_sum fun m hm => h_each_fiber m hm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
  have hrhs_nonneg : 0 ≤ 2 * (2 * Real.sqrt (W / π) + 1) := by positivity
  exact (hsum_le.trans (mul_le_mul_of_nonneg_right hcard_M hrhs_nonneg)).trans_eq (by ring)

/-- Corrected Cheng–Graham Lemma 3. -/
theorem cheng_graham_lemma_3_proved :
    ∀ (f : ℝ → ℝ) (N L : ℕ) (V W : ℝ), 0 < V → V < W → 1 < W →
      ContDiffOn ℝ 2 f (Set.Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ)) →
      (∀ x ∈ Set.Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ),
        W⁻¹ ≤ |iteratedDerivWithin 2 f
          (Set.Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ)) x| ∧
        |iteratedDerivWithin 2 f
          (Set.Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ)) x| ≤ V⁻¹) →
      ‖∑ n ∈ Finset.Icc (N + 1) (N + L), exp (2 * π * I * f n)‖ ≤
        2 * ((L : ℝ) / V + 2) * (2 * Real.sqrt (W / π) + 1) := by
  intro f N L V W hV hVW hW hf hbd
  by_cases hL0 : L = 0
  · subst hL0
    have hempty : Finset.Icc (N + 1) (N + 0) = ∅ := by
      ext n; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty, norm_zero]
    positivity
  · by_cases hL1 : L = 1
    · subst hL1
      rw [Finset.Icc_self, Finset.sum_singleton]
      have hnorm : ‖Complex.exp (2 * π * I * f ((N + 1 : ℕ) : ℝ))‖ = 1 := by
        rw [show (2 : ℂ) * π * I * (f ((N + 1 : ℕ) : ℝ) : ℂ) =
          ((2 * π * f ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) * I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hnorm]
      have h1 : (0 : ℝ) ≤ (1 : ℕ) / V := by positivity
      have h2 : (0 : ℝ) ≤ Real.sqrt (W / π) := Real.sqrt_nonneg _
      nlinarith
    · have hL2 : 2 ≤ L := by omega
      let a₀ : ℝ := ((N + 1 : ℕ) : ℝ)
      let b₀ : ℝ := ((N + L : ℕ) : ℝ)
      let J : Set ℝ := Set.Icc a₀ b₀
      have ha₀b₀ : a₀ < b₀ := by dsimp [a₀, b₀]; exact_mod_cast (by omega : N + 1 < N + L)
      have hU : UniqueDiffOn ℝ J := uniqueDiffOn_Icc ha₀b₀
      let f'' : ℝ → ℝ := iteratedDerivWithin 2 f J
      have hf''_cont : ContinuousOn f'' J :=
        hf.continuousOn_iteratedDerivWithin (by norm_num) hU
      have ha₀_mem : a₀ ∈ J := ⟨le_rfl, ha₀b₀.le⟩
      have hW_inv_pos : 0 < W⁻¹ := inv_pos.mpr (by linarith)
      have hne0 : f'' a₀ ≠ 0 := by
        intro h0
        have h1 := (hbd a₀ ha₀_mem).1
        change W⁻¹ ≤ |f'' a₀| at h1
        rw [h0, abs_zero] at h1
        linarith
      rcases lt_or_gt_of_ne hne0 with hneg | hpos
      · have hall_neg : ∀ x ∈ J, f'' x < 0 := by
          intro x hx
          by_contra hx0
          push Not at hx0
          have hsub : Set.Icc a₀ x ⊆ J := Set.Icc_subset_Icc le_rfl hx.2
          have hiv := intermediate_value_Icc hx.1 (hf''_cont.mono hsub) ⟨hneg.le, hx0⟩
          rcases hiv with ⟨c, hc_mem, hfc⟩
          have hc_lo := (hbd c (hsub hc_mem)).1
          change W⁻¹ ≤ |f'' c| at hc_lo
          rw [hfc, abs_zero] at hc_lo
          linarith
        let g : ℝ → ℝ := -f
        have hg : ContDiffOn ℝ 2 g J := hf.neg
        have hnorm_g : ‖∑ n ∈ Finset.Icc (N + 1) (N + L), Complex.exp (2 * π * I * g n)‖ =
            ‖∑ n ∈ Finset.Icc (N + 1) (N + L), Complex.exp (2 * π * I * f n)‖ := by
          simpa [g] using norm_sum_exp_neg (Finset.Icc (N + 1) (N + L)) (fun n => f (n : ℝ))
        rw [← hnorm_g]
        refine cheng_graham_lemma_3_pos g N L hL2 V W hV hW hg ?_
        intro x hx
        have hx_neg := hall_neg x hx
        have hbx := hbd x hx
        change W⁻¹ ≤ |f'' x| ∧ |f'' x| ≤ V⁻¹ at hbx
        rw [abs_of_neg hx_neg] at hbx
        simpa [g, f'', J, a₀, b₀, iteratedDerivWithin_neg] using hbx
      · have hall_pos : ∀ x ∈ J, 0 < f'' x := by
          intro x hx
          by_contra hx0
          push Not at hx0
          have hsub : Set.Icc a₀ x ⊆ J := Set.Icc_subset_Icc le_rfl hx.2
          have hiv := intermediate_value_Icc' hx.1 (hf''_cont.mono hsub) ⟨hx0, hpos.le⟩
          rcases hiv with ⟨c, hc_mem, hfc⟩
          have hc_lo := (hbd c (hsub hc_mem)).1
          change W⁻¹ ≤ |f'' c| at hc_lo
          rw [hfc, abs_zero] at hc_lo
          linarith
        refine cheng_graham_lemma_3_pos f N L hL2 V W hV hW hf ?_
        intro x hx
        have hx_pos := hall_pos x hx
        have hbx := hbd x hx
        change W⁻¹ ≤ |f'' x| ∧ |f'' x| ≤ V⁻¹ at hbx
        rwa [abs_of_pos hx_pos] at hbx

end Hiary
