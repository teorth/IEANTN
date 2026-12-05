/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenzhuo Zhao
-/
import Patel.ZetaRange2Core
import Patel.ZetaRange1

/-!
# Range 2 bound for `‖ζ(1 + it)‖` (`t ≥ 47`)

Proves `Patel.zeta_bound_range2` (`‖ζ(1 + it)‖ ≤ (1 / 2) log t + 1.93` for `t ≥ 47`) and the
reusable tail export `Patel.zeta_tail_large_t` for Range 3, building on
`Patel.zeta_direct_lemma2_tail_bound`.
-/

namespace Patel

open Complex Real Patel2020.v1
open scoped BigOperators

/-! ### Medium Range 2 (`t ∈ [81, 3600]`, i.e., `√t ∈ [9, 60]`) -/

private lemma quad_convex_le {s_lo s_hi s s₀ C_const C_inv : ℝ}
    (hs_lo_pos : 0 < s_lo) (hs_hi_pos : 0 < s_hi) (hs_lo_hi : s_lo < s_hi)
    (hs₀_pos : 0 < s₀) (hs_pos : 0 < s) (hs_lo_s : s_lo ≤ s) (hs_hi_s : s ≤ s_hi)
    (hmax_lo : C_const + s_lo / s₀ + C_inv / s_lo ≤ 1.93)
    (hmax_hi : C_const + s_hi / s₀ + C_inv / s_hi ≤ 1.93) :
    C_const + s / s₀ + C_inv / s ≤ 1.93 := by
  have hq_lo : s_lo ^ 2 / s₀ + C_inv ≤ (1.93 - C_const) * s_lo := by
    have hmul := mul_le_mul_of_nonneg_right hmax_lo hs_lo_pos.le
    have heq : (C_const + s_lo / s₀ + C_inv / s_lo) * s_lo =
        C_const * s_lo + s_lo ^ 2 / s₀ + C_inv := by field_simp [hs_lo_pos.ne']
    linarith only [hmul, heq]
  have hq_hi : s_hi ^ 2 / s₀ + C_inv ≤ (1.93 - C_const) * s_hi := by
    have hmul := mul_le_mul_of_nonneg_right hmax_hi hs_hi_pos.le
    have heq : (C_const + s_hi / s₀ + C_inv / s_hi) * s_hi =
        C_const * s_hi + s_hi ^ 2 / s₀ + C_inv := by field_simp [hs_hi_pos.ne']
    linarith only [hmul, heq]
  have hid :
      (s_hi - s_lo) * (s ^ 2 / s₀ + C_inv - (1.93 - C_const) * s) =
        (s_hi - s) * (s_lo ^ 2 / s₀ + C_inv - (1.93 - C_const) * s_lo) +
        (s - s_lo) * (s_hi ^ 2 / s₀ + C_inv - (1.93 - C_const) * s_hi) -
        (s_hi - s_lo) * ((s - s_lo) * (s_hi - s)) / s₀ := by
    field_simp [hs₀_pos.ne']; ring
  have hrhs_nonpos :
      (s_hi - s) * (s_lo ^ 2 / s₀ + C_inv - (1.93 - C_const) * s_lo) +
      (s - s_lo) * (s_hi ^ 2 / s₀ + C_inv - (1.93 - C_const) * s_hi) -
      (s_hi - s_lo) * ((s - s_lo) * (s_hi - s)) / s₀ ≤ 0 := by
    have ha : (s_hi - s) * (s_lo ^ 2 / s₀ + C_inv - (1.93 - C_const) * s_lo) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith only [hs_hi_s]) (by linarith only [hq_lo])
    have hb : (s - s_lo) * (s_hi ^ 2 / s₀ + C_inv - (1.93 - C_const) * s_hi) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith only [hs_lo_s]) (by linarith only [hq_hi])
    have hc : 0 ≤ (s_hi - s_lo) * ((s - s_lo) * (s_hi - s)) / s₀ := by
      have hmul : 0 ≤ (s - s_lo) * (s_hi - s) :=
        mul_nonneg (by linarith only [hs_lo_s]) (by linarith only [hs_hi_s])
      exact div_nonneg (mul_nonneg (by linarith only [hs_lo_hi]) hmul) hs₀_pos.le
    linarith only [ha, hb, hc]
  have hlhs_nonpos : s ^ 2 / s₀ + C_inv - (1.93 - C_const) * s ≤ 0 := by
    have hmul : (s_hi - s_lo) * (s ^ 2 / s₀ + C_inv - (1.93 - C_const) * s) ≤ 0 := by
      linarith only [hid, hrhs_nonpos]
    exact nonpos_of_mul_nonpos_right hmul (by linarith only [hs_lo_hi])
  have hdiv : (s ^ 2 / s₀ + C_inv) / s ≤ (1.93 - C_const) := by
    rw [div_le_iff₀ hs_pos]
    linarith only [hlhs_nonpos]
  have heq : (s ^ 2 / s₀ + C_inv) / s = s / s₀ + C_inv / s := by
    field_simp [hs_pos.ne']
  linarith only [hdiv, heq]

private lemma zeta_bound_range2_fixed_M_interval
    {s_lo s_hi : ℝ} {M : ℕ} {hm1 c2_lo C_const C_inv : ℝ}
    (hs_lo : 9 ≤ s_lo) (hs_lo_hi : s_lo < s_hi) (hM : 1 ≤ M)
    (h_hm1 : ∑ m ∈ Finset.Icc 1 (M - 1), ((m : ℝ)⁻¹) = hm1)
    (hc2_pos : 0 < c2_lo) (hc2_bd : c2_lo ≤ 1 / (2 * 3.1416 * 0.25) - 1 / s_lo ^ 2)
    (hδM : (1.5 / s_lo) * (M : ℝ) < 1 / 2)
    (hN1_bd : 3 ≤ s_lo ^ 2 / (2 * 3.1416 * (M : ℝ) * (1 + 1.5 / s_lo)))
    (h_gap_N2 : 3 ≤ (1 / (2 * 3.1416 * 0.25) - 1 / (2 * 3.1415 * (1 - 1.5 / s_lo))) * s_lo ^ 2)
    (hC_const : ((s_lo + s_hi) / 2) / (3 * 3.1415 * (M : ℝ) * (1 + 1.5 / s_hi)) - 1 +
      3.1416 * (M : ℝ) * (1 + 1.5 / s_lo) / s_lo ^ 2 + 1.001 ^ 3 / (360 * c2_lo ^ 3) ≤ C_const)
    (hC_inv : (M : ℝ) * (3 / (1 - (1.5 / s_lo) ^ 2)) +
      3.1416 * (1 + 1.5 / s_lo) * (M : ℝ) * ((M : ℝ) + 1) / s_lo +
      (4 * (1 - 1.5 / s_hi) / 1.5) * ((M : ℝ) + hm1) +
      (1 / (2 * c2_lo) + 1 + 1.001 / (12 * c2_lo ^ 2)) / s_lo ≤ C_inv)
    (hmax_lo : C_const + s_lo / ((s_lo + s_hi) / 2) + C_inv / s_lo ≤ 1.93)
    (hmax_hi : C_const + s_hi / ((s_lo + s_hi) / 2) + C_inv / s_hi ≤ 1.93)
    {t : ℝ} (ht1 : s_lo ^ 2 ≤ t) (ht2 : t ≤ s_hi ^ 2) :
    ‖riemannZeta (1 + t * I)‖ ≤ Real.log t / 2 + 1.93 := by
  have ht81 : 81 ≤ t := by nlinarith only [hs_lo, ht1]
  have ht_pos : 0 < t := by linarith only [ht81]
  let s : ℝ := Real.sqrt t
  have hs_lo_s : s_lo ≤ s := Real.le_sqrt_of_sq_le ht1
  have hs_hi_s : s ≤ s_hi := (Real.sqrt_le_iff.mpr ⟨by linarith only [hs_lo, hs_lo_hi], ht2⟩)
  have hs_pos : 0 < s := by linarith only [hs_lo, hs_lo_s]
  have ht_eq : t = s ^ 2 := (Real.sq_sqrt ht_pos.le).symm
  have hpi_lo : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi_hi : π < 3.1416 := Real.pi_lt_d4
  let δ : ℝ := 1.5 / s
  let d_lo : ℝ := 1.5 / s_hi
  let d_hi : ℝ := 1.5 / s_lo
  have hs_lo_pos : 0 < s_lo := by linarith only [hs_lo]
  have hs_hi_pos : 0 < s_hi := by linarith only [hs_lo, hs_lo_hi]
  have hd_lo_pos : 0 < d_lo := by dsimp [d_lo]; positivity
  have hd_lo_le : d_lo ≤ δ := div_le_div_of_nonneg_left (by norm_num) hs_pos hs_hi_s
  have hd_le_hi : δ ≤ d_hi := div_le_div_of_nonneg_left (by norm_num) hs_lo_pos hs_lo_s
  have hδ_pos : 0 < δ := by positivity
  have hd_hi_lt_half : d_hi < 1 / 2 := by
    have h1 : d_hi * 1 ≤ d_hi * (M : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hM) (by positivity)
    dsimp [d_hi] at h1 ⊢
    linarith only [h1, hδM]
  have hδM' : δ * (M : ℝ) < 1 / 2 := by
    have : δ * (M : ℝ) ≤ d_hi * (M : ℝ) := mul_le_mul_of_nonneg_right hd_le_hi (by positivity)
    dsimp [d_hi] at this
    linarith only [this, hδM]
  have hδη : δ ≤ 0.25 := by
    have hd_hi_le : d_hi ≤ 1.5 / 9 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs_lo
    linarith only [hd_le_hi, hd_hi_le]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let N₁ : ℕ := ⌊t / (2 * π * (M : ℝ) * (1 + δ))⌋₊
  let N₂ : ℕ := ⌊t / (2 * π * 0.25)⌋₊
  have haM_ge_3 : 3 ≤ t / (2 * π * (M : ℝ) * (1 + δ)) := by
    have h1 : s_lo ^ 2 / (2 * 3.1416 * (M : ℝ) * (1 + d_hi)) ≤
        t / (2 * π * (M : ℝ) * (1 + δ)) := by
      refine div_le_div₀ (by positivity) ht1 (by positivity) ?_
      have h_mul1 : π * (M : ℝ) * (1 + δ) ≤ 3.1416 * (M : ℝ) * (1 + d_hi) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hpi_hi.le (by positivity))
          (by linarith) (by positivity) (by positivity)
      linarith
    dsimp [d_hi] at h1
    linarith
  have hN₁_ge_2 : 2 ≤ N₁ := by
    have hlt : t / (2 * π * (M : ℝ) * (1 + δ)) < (N₁ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hgt : (2 : ℝ) < (N₁ : ℝ) := by linarith only [haM_ge_3, hlt]
    exact_mod_cast hgt.le
  have hN₂_lb : c2_lo * t < (N₂ : ℝ) := by
    have hlt : t / (2 * π * 0.25) < (N₂ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : t / (2 * 3.1416 * 0.25) < t / (2 * π * 0.25) :=
      div_lt_div_of_pos_left ht_pos (by positivity) (by linarith)
    have h2 : c2_lo * t ≤ t / (2 * 3.1416 * 0.25) - 1 := by
      have hinv : 1 / t ≤ 1 / s_lo ^ 2 := one_div_le_one_div_of_le (by positivity) ht1
      have hc : c2_lo ≤ 1 / (2 * 3.1416 * 0.25) - 1 / t := by linarith
      calc c2_lo * t ≤ (1 / (2 * 3.1416 * 0.25) - 1 / t) * t :=
            mul_le_mul_of_nonneg_right hc ht_pos.le
        _ = t / (2 * 3.1416 * 0.25) - 1 := by field_simp [ht_pos.ne']
    linarith
  have hb1_lt_N2m2 : t / (2 * π * (1 - δ)) < (N₂ : ℝ) - 2 := by
    have hlt : t / (2 * π * 0.25) < (N₂ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : t / (2 * 3.1416 * 0.25) < t / (2 * π * 0.25) :=
      div_lt_div_of_pos_left ht_pos (by positivity) (by linarith)
    have h2 : t / (2 * π * (1 - δ)) ≤ t / (2 * 3.1415 * (1 - d_hi)) := by
      refine div_le_div_of_nonneg_left ht_pos.le (by
        have : 0 < 1 - d_hi := by linarith
        positivity) ?_
      have hmul : 3.1415 * (1 - d_hi) ≤ π * (1 - δ) :=
        mul_le_mul hpi_lo.le (by linarith) (by linarith) (by linarith)
      linarith
    have hgap : 3 ≤ t / (2 * 3.1416 * 0.25) - t / (2 * 3.1415 * (1 - d_hi)) := by
      have heq : t / (2 * 3.1416 * 0.25) - t / (2 * 3.1415 * (1 - d_hi)) =
          (1 / (2 * 3.1416 * 0.25) - 1 / (2 * 3.1415 * (1 - d_hi))) * t := by ring
      have hpos : 0 ≤ 1 / (2 * 3.1416 * 0.25) - 1 / (2 * 3.1415 * (1 - d_hi)) := by
        have hpos_mul :
            0 < (1 / (2 * 3.1416 * 0.25) - 1 / (2 * 3.1415 * (1 - d_hi))) * s_lo ^ 2 := by
          dsimp [d_hi]; linarith
        exact nonneg_of_mul_nonneg_left hpos_mul.le (by positivity)
      rw [heq]
      have h_gap_N2' : 3 ≤ (1 / (2 * 3.1416 * 0.25) - 1 / (2 * 3.1415 * (1 - d_hi))) * s_lo ^ 2 :=
        h_gap_N2
      exact h_gap_N2'.trans (mul_le_mul_of_nonneg_left ht1 hpos)
    linarith only [hlt, h1, h2, hgap]
  have hN₁₂ : N₁ + 1 < N₂ := by
    have hN1_le : (N₁ : ℝ) ≤ t / (2 * π * (M : ℝ) * (1 + δ)) := Nat.floor_le (by positivity)
    have h_a_le_b : t / (2 * π * (M : ℝ) * (1 + δ)) ≤ t / (2 * π * (1 - δ)) := by
      refine div_le_div_of_nonneg_left ht_pos.le (by
        have : 0 < 1 - δ := by linarith only [hδη]
        positivity) ?_
      have h1 : 1 - δ ≤ (M : ℝ) * (1 + δ) := by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        calc 1 - δ ≤ 1 + δ := by linarith only [hδ_pos]
          _ = 1 * (1 + δ) := (one_mul _).symm
          _ ≤ (M : ℝ) * (1 + δ) := mul_le_mul_of_nonneg_right hM1 (by positivity)
      rw [mul_assoc (2 * π)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hlt_R : (N₁ : ℝ) + 1 < (N₂ : ℝ) := by linarith only [hN1_le, h_a_le_b, hb1_lt_N2m2]
    exact_mod_cast hlt_R
  have hN₂_pos : 1 ≤ N₂ := by omega
  have hb1 : t / (2 * π * (1 - δ)) ≤ ((N₂ - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hN₂_pos, Nat.cast_one]
    linarith only [hb1_lt_N2m2]
  have h_tail := zeta_direct_lemma2_tail_bound (t := t) (α := 1.5) (η₀ := 0.25) (M := M)
    ht_pos hM (by norm_num) (by norm_num) hδM' hδη hN₁_ge_2 hN₁₂ hb1
  have hN₁_le_dlo : (N₁ : ℝ) ≤ t / (2 * π * (M : ℝ) * (1 + d_lo)) := by
    refine (Nat.floor_le (by positivity)).trans ?_
    refine div_le_div_of_nonneg_left ht_pos.le (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (by linarith only [hd_lo_le]) (by positivity)
  have h_head :=
    harmonic_head_bound (by omega : 1 ≤ N₁) rfl hN₁_le_dlo hM_pos (by positivity) hs_pos
  let s₀ : ℝ := (s_lo + s_hi) / 2
  have hs₀_pos : 0 < s₀ := by positivity
  have h_log_head :
      1 + Real.log (s / (3 * π * (M : ℝ) * (1 + d_lo))) ≤
        (s₀ / (3 * 3.1415 * (M : ℝ) * (1 + d_lo)) - 1) + s / s₀ := by
    have h1 := log_le_linear_at (x := s / (3 * π * (M : ℝ) * (1 + d_lo)))
      (c := s₀ / (3 * π * (M : ℝ) * (1 + d_lo))) (by positivity) (by positivity)
    have hquot : (s / (3 * π * (M : ℝ) * (1 + d_lo))) /
        (s₀ / (3 * π * (M : ℝ) * (1 + d_lo))) = s / s₀ := by
      have hden : 1 + d_lo ≠ 0 := by positivity
      field_simp [hs₀_pos.ne', hM_pos.ne', Real.pi_ne_zero, hden]
    have hlog_c : Real.log (s₀ / (3 * π * (M : ℝ) * (1 + d_lo))) ≤
        s₀ / (3 * 3.1415 * (M : ℝ) * (1 + d_lo)) - 1 := by
      have hlog_le := Real.log_le_sub_one_of_pos
        (by positivity : 0 < s₀ / (3 * π * (M : ℝ) * (1 + d_lo)))
      have hdiv : s₀ / (3 * π * (M : ℝ) * (1 + d_lo)) ≤
          s₀ / (3 * 3.1415 * (M : ℝ) * (1 + d_lo)) := by
        refine div_le_div_of_nonneg_left hs₀_pos.le (by positivity) ?_
        have hM1d : 0 < (M : ℝ) * (1 + d_lo) := by positivity
        nlinarith only [hpi_lo, hM1d]
      linarith only [hlog_le, hdiv]
    rw [hquot] at h1
    linarith only [h1, hlog_c]
  have h_harm_extra : π * (M : ℝ) * (1 + d_lo) / t ≤
      3.1416 * (M : ℝ) * (1 + d_hi) / s_lo ^ 2 := by
    refine div_le_div₀ (by positivity) ?_ (by positivity) ht1
    refine mul_le_mul (mul_le_mul_of_nonneg_right hpi_hi.le (by positivity))
      (by linarith only [hd_lo_le, hd_le_hi]) (by positivity) (by positivity)
  have h_B3 := B3_terms_le_of_c2 ht81 hc2_pos hN₂_lb.le
  have h_B3_t : (1 / (2 * c2_lo) + 1 + 1.001 / (12 * c2_lo ^ 2)) / t ≤
      ((1 / (2 * c2_lo) + 1 + 1.001 / (12 * c2_lo ^ 2)) / s_lo) / s := by
    rw [ht_eq]
    have heq : ((1 / (2 * c2_lo) + 1 + 1.001 / (12 * c2_lo ^ 2)) / s_lo) / s =
        (1 / (2 * c2_lo) + 1 + 1.001 / (12 * c2_lo ^ 2)) / (s_lo * s) := by ring
    rw [heq]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right hs_lo_s hs_pos.le
  have h_t1 : (M : ℝ) * (2 * δ / (1 - δ ^ 2)) ≤ ((M : ℝ) * (3 / (1 - d_hi ^ 2))) / s := by
    have hsq_le : δ ^ 2 ≤ d_hi ^ 2 :=
      sq_le_sq' (by linarith only [hδ_pos, hd_le_hi, hd_hi_lt_half]) hd_le_hi
    have h1 : 1 - d_hi ^ 2 ≤ 1 - δ ^ 2 := by linarith only [hsq_le]
    have hden : 0 < 1 - d_hi ^ 2 := by
      have hsq : d_hi ^ 2 < 1 / 4 := by nlinarith only [hd_hi_lt_half, hd_le_hi, hδ_pos]
      linarith only [hsq]
    have h2 : 2 * δ / (1 - δ ^ 2) ≤ (3 / (1 - d_hi ^ 2)) / s := by
      have heq : 2 * δ / (1 - δ ^ 2) = (3 / (1 - δ ^ 2)) / s := by
        dsimp [δ]; ring
      rw [heq]
      exact div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) hden h1) hs_pos.le
    calc (M : ℝ) * (2 * δ / (1 - δ ^ 2))
        ≤ (M : ℝ) * ((3 / (1 - d_hi ^ 2)) / s) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((M : ℝ) * (3 / (1 - d_hi ^ 2))) / s := by ring
  have h_t2 : π * (1 + δ) * (M : ℝ) * ((M : ℝ) + 1) / t ≤
      (3.1416 * (1 + d_hi) * (M : ℝ) * ((M : ℝ) + 1) / s_lo) / s := by
    rw [ht_eq]
    have heq : (3.1416 * (1 + d_hi) * (M : ℝ) * ((M : ℝ) + 1) / s_lo) / s =
        3.1416 * (1 + d_hi) * (M : ℝ) * ((M : ℝ) + 1) / (s_lo * s) := by ring
    rw [heq]
    refine div_le_div₀ (by positivity) ?_ (by positivity) (by
      rw [sq]; exact mul_le_mul_of_nonneg_right hs_lo_s hs_pos.le)
    have h1 : π * (1 + δ) ≤ 3.1416 * (1 + d_hi) :=
      mul_le_mul hpi_hi.le (by linarith only [hd_le_hi]) (by positivity) (by norm_num)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
  have h_t3 : (4 * (1 - δ) / (δ * t)) * ((M : ℝ) + ∑ m ∈ Finset.Icc 1 (M - 1), ((m : ℝ)⁻¹)) ≤
      ((4 * (1 - d_lo) / 1.5) * ((M : ℝ) + hm1)) / s := by
    rw [h_hm1, ht_eq]
    have heq : 4 * (1 - δ) / (δ * s ^ 2) = (4 * (1 - δ) / 1.5) / s := by
      dsimp [δ]; field_simp [hs_pos.ne']
    rw [heq, div_mul_eq_mul_div]
    have h1 : 4 * (1 - δ) / 1.5 ≤ 4 * (1 - d_lo) / 1.5 :=
      div_le_div_of_nonneg_right (by linarith only [hd_lo_le]) (by norm_num)
    have hMhm_nn : 0 ≤ (M : ℝ) + hm1 := by
      have hsum_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 (M - 1), ((m : ℝ)⁻¹) :=
        Finset.sum_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
      linarith only [h_hm1, hsum_nn, Nat.cast_nonneg (α := ℝ) M]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hMhm_nn) hs_pos.le
  have h_conv : C_const + s / s₀ + C_inv / s ≤ 1.93 :=
    quad_convex_le hs_lo_pos hs_hi_pos hs_lo_hi hs₀_pos hs_pos hs_lo_s hs_hi_s
      (by dsimp only [s₀]; exact hmax_lo) (by dsimp only [s₀]; exact hmax_hi)
  have htri : ‖riemannZeta (1 + t * I)‖ ≤
      ‖riemannZeta (1 + t * I) - ∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-(1 + t * I))‖ +
      ‖∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-(1 + t * I))‖ := by
    simpa using norm_add_le
      (riemannZeta (1 + t * I) - ∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-(1 + t * I)))
      (∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-(1 + t * I)))
  have hC_const' :
      (s₀ / (3 * 3.1415 * (M : ℝ) * (1 + d_lo)) - 1) +
        3.1416 * (M : ℝ) * (1 + d_hi) / s_lo ^ 2 + 1.001 ^ 3 / (360 * c2_lo ^ 3) ≤ C_const := by
    dsimp only [s₀, d_lo, d_hi]
    linarith only [hC_const]
  have hC_inv' :
      (M : ℝ) * (3 / (1 - d_hi ^ 2)) +
        3.1416 * (1 + d_hi) * (M : ℝ) * ((M : ℝ) + 1) / s_lo +
        (4 * (1 - d_lo) / 1.5) * ((M : ℝ) + hm1) +
        (1 / (2 * c2_lo) + 1 + 1.001 / (12 * c2_lo ^ 2)) / s_lo ≤ C_inv := by
    dsimp only [d_lo, d_hi]
    exact hC_inv
  have h_inv_s :
      ((M : ℝ) * (3 / (1 - d_hi ^ 2))) / s +
        (3.1416 * (1 + d_hi) * (M : ℝ) * ((M : ℝ) + 1) / s_lo) / s +
        ((4 * (1 - d_lo) / 1.5) * ((M : ℝ) + hm1)) / s +
        ((1 / (2 * c2_lo) + 1 + 1.001 / (12 * c2_lo ^ 2)) / s_lo) / s ≤ C_inv / s := by
    have hdiv := div_le_div_of_nonneg_right hC_inv' hs_pos.le
    have heq :
        ((M : ℝ) * (3 / (1 - d_hi ^ 2)) +
          3.1416 * (1 + d_hi) * (M : ℝ) * ((M : ℝ) + 1) / s_lo +
          (4 * (1 - d_lo) / 1.5) * ((M : ℝ) + hm1) +
          (1 / (2 * c2_lo) + 1 + 1.001 / (12 * c2_lo ^ 2)) / s_lo) / s =
        ((M : ℝ) * (3 / (1 - d_hi ^ 2))) / s +
          (3.1416 * (1 + d_hi) * (M : ℝ) * ((M : ℝ) + 1) / s_lo) / s +
          ((4 * (1 - d_lo) / 1.5) * ((M : ℝ) + hm1)) / s +
          ((1 / (2 * c2_lo) + 1 + 1.001 / (12 * c2_lo ^ 2)) / s_lo) / s := by ring
    linarith only [hdiv, heq]
  have h_tail' :
      ‖riemannZeta (1 + t * I) - ∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-(1 + t * I))‖ ≤
        (M : ℝ) * (2 * δ / (1 - δ ^ 2)) + π * (1 + δ) * (M : ℝ) * ((M : ℝ) + 1) / t +
        (4 * (1 - δ) / (δ * t)) * ((M : ℝ) + ∑ m ∈ Finset.Icc 1 (M - 1), ((m : ℝ)⁻¹)) +
        1 / (2 * (N₂ : ℝ)) + 1 / t + Real.sqrt (1 + t ^ 2) / (12 * (N₂ : ℝ) ^ 2) +
        Real.sqrt (1 + t ^ 2) * Real.sqrt (4 + t ^ 2) * Real.sqrt (9 + t ^ 2) /
          (360 * (N₂ : ℝ) ^ 3) := h_tail
  linarith only [htri, h_tail', h_head, h_log_head, h_harm_extra, h_B3, h_B3_t,
    h_t1, h_t2, h_t3, hC_const', h_inv_s, h_conv]

private lemma zeta_bound_range2_fixed_M {t : ℝ} (h1 : 81 ≤ t) (h2 : t ≤ 3600) :
    ‖riemannZeta (1 + t * I)‖ ≤ Real.log t / 2 + 1.93 := by
  by_cases ht196 : t ≤ 196
  · exact zeta_bound_range2_fixed_M_interval (s_lo := 9) (s_hi := 14) (M := 1)
      (hm1 := 0) (c2_lo := 0.624) (C_const := 0.159) (C_inv := 6.506)
      (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by linarith only [h1]) (by linarith only [ht196])
  · by_cases ht400 : t ≤ 400
    · exact zeta_bound_range2_fixed_M_interval (s_lo := 14) (s_hi := 20) (M := 2)
        (hm1 := 1) (c2_lo := 0.631) (C_const := -0.113) (C_inv := 15.104)
        (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by linarith only [ht196]) (by linarith only [ht400])
    · by_cases ht784 : t ≤ 784
      · exact zeta_bound_range2_fixed_M_interval (s_lo := 20) (s_hi := 28) (M := 3)
          (hm1 := 3 / 2) (c2_lo := 0.634) (C_const := -0.157) (C_inv := 22.535)
          (by norm_num) (by norm_num) (by omega)
          (by norm_num [Finset.sum_Icc_succ_top]) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by linarith only [ht400]) (by linarith only [ht784])
      · by_cases ht1600 : t ≤ 1600
        · exact zeta_bound_range2_fixed_M_interval (s_lo := 28) (s_hi := 40) (M := 5)
            (hm1 := 25 / 12) (c2_lo := 0.635) (C_const := -0.271) (C_inv := 36.842)
            (by norm_num) (by norm_num) (by omega)
            (by norm_num [Finset.sum_Icc_succ_top]) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by linarith only [ht784]) (by linarith only [ht1600])
        · exact zeta_bound_range2_fixed_M_interval (s_lo := 40) (s_hi := 60) (M := 7)
            (hm1 := 49 / 20) (c2_lo := 0.635) (C_const := -0.234) (C_inv := 50.213)
            (by norm_num) (by norm_num) (by omega)
            (by norm_num [Finset.sum_Icc_succ_top]) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by linarith only [ht1600]) (by linarith only [h2])

/-! ### Asymptotic Range 2 (`t ≥ 3600`, `s ≥ 60`) and Range 3 tail export (`t ≥ 10^{12}`) -/

private lemma zeta_tail_asym_core {s₀ M_slope d_hi log_div_s_ub : ℝ}
    (hs₀ : 60 ≤ s₀) (hM_slope : 0.15 + 1 / s₀ ≤ M_slope)
    (hd_hi : 1.5 / s₀ ≤ d_hi) (hd_hi_lt : d_hi < 1 / 2)
    (hlog_bd : ∀ s : ℝ, s₀ ≤ s →
      (1 - 0.40546 + Real.log (s / 6)) / s ≤ log_div_s_ub)
    {t : ℝ} (ht : s₀ ^ 2 ≤ t) :
    let M : ℕ := ⌈0.15 * Real.sqrt t⌉₊
    let N₁ : ℕ := ⌊t / (2 * π * (M : ℝ) * (1 + 1.5 / Real.sqrt t))⌋₊
    1 ≤ N₁ ∧ (N₁ : ℝ) ≤ 1.07 * Real.sqrt t ∧
      ‖riemannZeta (1 + t * I) - ∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-(1 + t * I))‖ ≤
        3 * M_slope / (1 - d_hi ^ 2) + 3.1416 * (1 + d_hi) * M_slope * (M_slope + 1 / s₀) +
        (4 / 1.5) * (M_slope + log_div_s_ub) +
        (1 / (2 * 0.795) + 1 + 1.001 / (12 * 0.795 ^ 2)) / s₀ ^ 2 +
        1.001 ^ 3 / (360 * 0.795 ^ 3) := by
  intro M N₁
  have ht3600 : 3600 ≤ t := by nlinarith only [hs₀, ht]
  have ht_pos : 0 < t := by linarith only [ht3600]
  let s : ℝ := Real.sqrt t
  have hs_ge : s₀ ≤ s := Real.le_sqrt_of_sq_le ht
  have hs60 : 60 ≤ s := hs₀.trans hs_ge
  have hs_pos : 0 < s := by linarith only [hs60]
  have ht_eq : t = s ^ 2 := (Real.sq_sqrt ht_pos.le).symm
  have hpi_lo : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi_hi : π < 3.1416 := Real.pi_lt_d4
  have hM_lo : 0.15 * s ≤ (M : ℝ) := Nat.le_ceil _
  have hM_lt : (M : ℝ) < 0.15 * s + 1 := Nat.ceil_lt_add_one (by positivity)
  have hM_hi : (M : ℝ) ≤ M_slope * s := by
    have h1 : 1 ≤ s / s₀ := (one_le_div (by linarith only [hs₀])).2 hs_ge
    have h2 : 0.15 * s + 1 ≤ (0.15 + 1 / s₀) * s := by
      have : (0.15 + 1 / s₀) * s = 0.15 * s + s / s₀ := by ring
      linarith only [this, h1]
    exact hM_lt.le.trans (h2.trans (mul_le_mul_of_nonneg_right hM_slope hs_pos.le))
  have hM_ge_9 : 9 ≤ M := by
    exact_mod_cast (by linarith only [hs60, hM_lo] : (9 : ℝ) ≤ (M : ℝ))
  have hM_ge_1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_le_s6 : (M : ℝ) ≤ s / 6 := by
    have h1 : (0.15 : ℝ) * s + 1 ≤ (0.15 + 1 / 60) * s := by linarith only [hs60]
    linarith only [hM_lt, h1]
  let δ : ℝ := 1.5 / s
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_025 : δ ≤ 0.025 := by
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs60).trans (by norm_num)
  have hδ_le_dhi : δ ≤ d_hi :=
    (div_le_div_of_nonneg_left (by norm_num) (by linarith only [hs₀]) hs_ge).trans hd_hi
  have hδM : δ * (M : ℝ) < 1 / 2 := by
    have h1 : δ * (M : ℝ) ≤ (1.5 / s) * (s / 6) := mul_le_mul_of_nonneg_left hM_le_s6 hδ_pos.le
    have h2 : (1.5 / s) * (s / 6) = 0.25 := by field_simp [hs_pos.ne']; ring
    linarith only [h1, h2]
  have hδη : δ ≤ 0.20 := by linarith only [hδ_le_025]
  have haM_ge : 50 ≤ t / (2 * π * (M : ℝ) * (1 + δ)) := by
    have h1 : 2 * π * (M : ℝ) * (1 + δ) ≤ 2 * 3.1416 * (s / 6) * 1.025 := by
      have ha : 2 * π * (M : ℝ) ≤ 2 * 3.1416 * (s / 6) :=
        mul_le_mul (by linarith only [hpi_hi]) hM_le_s6 (by positivity) (by positivity)
      exact mul_le_mul ha (by linarith only [hδ_le_025]) (by positivity) (by positivity)
    rw [le_div_iff₀ (by positivity)]
    rw [ht_eq]
    nlinarith only [h1, hs60]
  have hN₁_ge_2 : 2 ≤ N₁ := by
    have hlt : t / (2 * π * (M : ℝ) * (1 + δ)) < (N₁ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hgt : (49 : ℝ) < (N₁ : ℝ) := by linarith only [haM_ge, hlt]
    exact_mod_cast (by linarith only [hgt] : (2 : ℝ) ≤ (N₁ : ℝ))
  let N₂ : ℕ := ⌊t / (2 * π * 0.20)⌋₊
  have hN₂_lb : 0.795 * t < (N₂ : ℝ) := by
    have hlt : t / (2 * π * 0.20) < (N₂ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : t / (2 * 3.1416 * 0.20) < t / (2 * π * 0.20) :=
      div_lt_div_of_pos_left ht_pos (by positivity) (by linarith only [hpi_hi])
    have h2 : 0.795 * t ≤ t / (2 * 3.1416 * 0.20) - 1 := by
      have hnum : (0.795 : ℝ) ≤ 1 / (2 * 3.1416 * 0.20) - 1 / 3600 := by norm_num
      have hinv : 1 / t ≤ 1 / 3600 := one_div_le_one_div_of_le (by norm_num) ht3600
      have hmul : (1 / (2 * 3.1416 * 0.20) - 1 / t) * t = t / (2 * 3.1416 * 0.20) - 1 := by
        field_simp [ht_pos.ne']
      nlinarith only [hnum, hinv, hmul, ht_pos]
    linarith only [hlt, h1, h2]
  have hb1_lt_N2m2 : t / (2 * π * (1 - δ)) < (N₂ : ℝ) - 2 := by
    have h1 : t / (2 * π * (1 - δ)) ≤ t / (2 * 3.1415 * 0.975) := by
      refine div_le_div_of_nonneg_left ht_pos.le (by norm_num) ?_
      have : 3.1415 * 0.975 ≤ π * (1 - δ) :=
        mul_le_mul hpi_lo.le (by linarith only [hδ_le_025])
          (by norm_num) (by linarith only [hpi_lo])
      linarith only [this]
    have h2 : t / (2 * 3.1415 * 0.975) ≤ 0.795 * t - 2 := by
      rw [div_le_iff₀ (by norm_num)]
      linarith only [ht3600]
    linarith only [h1, h2, hN₂_lb]
  have hN₁₂ : N₁ + 1 < N₂ := by
    have hN1_le : (N₁ : ℝ) ≤ t / (2 * π * (M : ℝ) * (1 + δ)) := Nat.floor_le (by positivity)
    have ha_le_b : t / (2 * π * (M : ℝ) * (1 + δ)) ≤ t / (2 * π * (1 - δ)) := by
      refine div_le_div_of_nonneg_left ht_pos.le (by
        have : 0 < 1 - δ := by linarith only [hδ_le_025]
        positivity) ?_
      have hM1_le : 1 - δ ≤ (M : ℝ) * (1 + δ) := by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge_1
        calc 1 - δ ≤ 1 + δ := by linarith only [hδ_pos]
          _ = 1 * (1 + δ) := (one_mul _).symm
          _ ≤ (M : ℝ) * (1 + δ) := mul_le_mul_of_nonneg_right hM1 (by positivity)
      rw [mul_assoc (2 * π)]
      exact mul_le_mul_of_nonneg_left hM1_le (by positivity)
    have hlt_R : (N₁ : ℝ) + 1 < (N₂ : ℝ) := by linarith only [hN1_le, ha_le_b, hb1_lt_N2m2]
    exact_mod_cast hlt_R
  have hN₂_pos : 1 ≤ N₂ := by omega
  have hb1 : t / (2 * π * (1 - δ)) ≤ ((N₂ - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hN₂_pos, Nat.cast_one]
    linarith only [hb1_lt_N2m2]
  refine ⟨by omega, ?_, ?_⟩
  · refine (Nat.floor_le (by positivity)).trans ?_
    have h1 : 2 * 3.1415 * (0.15 * s) ≤ 2 * π * (M : ℝ) * (1 + δ) := by
      have ha : 2 * 3.1415 * (0.15 * s) ≤ 2 * π * (M : ℝ) :=
        mul_le_mul (by linarith) hM_lo (by positivity) (by positivity)
      calc 2 * 3.1415 * (0.15 * s)
          = (2 * 3.1415 * (0.15 * s)) * 1 := by ring
        _ ≤ (2 * π * (M : ℝ)) * (1 + δ) :=
            mul_le_mul ha (by linarith) (by norm_num) (by positivity)
    have h2 : t / (2 * π * (M : ℝ) * (1 + δ)) ≤ t / (2 * 3.1415 * (0.15 * s)) :=
      div_le_div_of_nonneg_left ht_pos.le (by positivity) h1
    refine h2.trans ?_
    change t / (2 * 3.1415 * (0.15 * s)) ≤ 1.07 * s
    rw [ht_eq]
    have heq : s ^ 2 / (2 * 3.1415 * (0.15 * s)) = (1 / (0.3 * 3.1415)) * s := by
      field_simp [hs_pos.ne']; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (by norm_num) hs_pos.le
  · have h_tail := zeta_direct_lemma2_tail_bound (t := t) (α := 1.5) (η₀ := 0.20) (M := M)
      ht_pos hM_ge_1 (by norm_num) (by norm_num) hδM hδη hN₁_ge_2 hN₁₂ hb1
    have hd_hi_nonneg : 0 ≤ d_hi := le_trans (by positivity) hd_hi
    have hM_nonneg : 0 ≤ M_slope := by
      have : 0 < 1 / s₀ := by positivity
      linarith only [hM_slope, this]
    have h_t1 : (M : ℝ) * (2 * δ / (1 - δ ^ 2)) ≤ 3 * M_slope / (1 - d_hi ^ 2) := by
      have hsq_le : δ ^ 2 ≤ d_hi ^ 2 :=
        sq_le_sq' (by linarith only [hδ_pos, hδ_le_dhi, hd_hi_lt]) hδ_le_dhi
      have h1 : 1 - d_hi ^ 2 ≤ 1 - δ ^ 2 := by linarith only [hsq_le]
      have hden : 0 < 1 - d_hi ^ 2 := by
        have hsq_lt : d_hi ^ 2 < 1 / 4 := by nlinarith only [hd_hi_lt, hδ_pos, hδ_le_dhi]
        linarith only [hsq_lt]
      have h2 : (M : ℝ) * (2 * δ) ≤ 3 * M_slope := by
        have heq : 2 * δ = 3 / s := by dsimp [δ]; ring
        rw [heq]
        calc (M : ℝ) * (3 / s) ≤ (M_slope * s) * (3 / s) :=
              mul_le_mul_of_nonneg_right hM_hi (by positivity)
          _ = 3 * M_slope := by field_simp [hs_pos.ne']
      calc (M : ℝ) * (2 * δ / (1 - δ ^ 2))
          = ((M : ℝ) * (2 * δ)) / (1 - δ ^ 2) := by ring
        _ ≤ (3 * M_slope) / (1 - d_hi ^ 2) :=
            div_le_div₀ (by positivity) h2 hden h1
    have h_t2 : π * (1 + δ) * (M : ℝ) * ((M : ℝ) + 1) / t ≤
        3.1416 * (1 + d_hi) * M_slope * (M_slope + 1 / s₀) := by
      rw [ht_eq]
      have hM1 : (M : ℝ) + 1 ≤ (M_slope + 1 / s₀) * s := by
        have h1 : 1 ≤ s / s₀ := (one_le_div (by linarith only [hs₀])).2 hs_ge
        have heq_m : (M_slope + 1 / s₀) * s = M_slope * s + s / s₀ := by ring
        linarith only [hM_hi, h1, heq_m]
      have hnum : π * (1 + δ) * (M : ℝ) * ((M : ℝ) + 1) ≤
          (3.1416 * (1 + d_hi) * M_slope * (M_slope + 1 / s₀)) * s ^ 2 := by
        have hpi1 : π * (1 + δ) ≤ 3.1416 * (1 + d_hi) :=
          mul_le_mul hpi_hi.le (by linarith only [hδ_le_dhi]) (by positivity) (by norm_num)
        have hm12 : (M : ℝ) * ((M : ℝ) + 1) ≤ (M_slope * (M_slope + 1 / s₀)) * s ^ 2 := by
          calc (M : ℝ) * ((M : ℝ) + 1)
              ≤ (M_slope * s) * ((M_slope + 1 / s₀) * s) :=
                mul_le_mul hM_hi hM1 (by positivity) (mul_nonneg hM_nonneg hs_pos.le)
            _ = (M_slope * (M_slope + 1 / s₀)) * s ^ 2 := by ring
        calc π * (1 + δ) * (M : ℝ) * ((M : ℝ) + 1)
            = (π * (1 + δ)) * ((M : ℝ) * ((M : ℝ) + 1)) := by ring
          _ ≤ (3.1416 * (1 + d_hi)) * ((M_slope * (M_slope + 1 / s₀)) * s ^ 2) :=
              mul_le_mul hpi1 hm12 (by positivity) (by positivity)
          _ = (3.1416 * (1 + d_hi) * M_slope * (M_slope + 1 / s₀)) * s ^ 2 := by ring
      rw [div_le_iff₀ (by positivity)]
      exact hnum
    have h_t3 :
        (4 * (1 - δ) / (δ * t)) * ((M : ℝ) + ∑ m ∈ Finset.Icc 1 (M - 1), ((m : ℝ)⁻¹)) ≤
          (4 / 1.5) * (M_slope + log_div_s_ub) := by
      have h_harm : ∑ m ∈ Finset.Icc 1 (M - 1), ((m : ℝ)⁻¹) ≤
          1 - 0.40546 + Real.log (s / 6) := by
        have h1 := harmonic_le_log_add_half (N := M - 1) (by omega)
        have h2 : ((M - 1 : ℕ) : ℝ) + 1 / 2 ≤ s / 6 := by
          rw [Nat.cast_sub hM_ge_1, Nat.cast_one]; linarith only [hM_le_s6]
        have hlog : Real.log (((M - 1 : ℕ) : ℝ) + 1 / 2) ≤ Real.log (s / 6) :=
          Real.log_le_log (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by norm_num)) h2
        linarith only [h1, hlog, log_three_div_two_gt]
      have h_pre : 4 * (1 - δ) / (δ * t) ≤ (4 / 1.5) / s := by
        rw [ht_eq]
        have heq : 4 * (1 - δ) / (δ * s ^ 2) = (4 * (1 - δ) / 1.5) / s := by
          dsimp [δ]; field_simp [hs_pos.ne']
        rw [heq]
        exact div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith only [hδ_pos]) (by norm_num)) hs_pos.le
      have h_div_s : ((M : ℝ) + ∑ m ∈ Finset.Icc 1 (M - 1), ((m : ℝ)⁻¹)) / s ≤
          M_slope + log_div_s_ub := by
        have h1 : (M : ℝ) / s ≤ M_slope := (div_le_iff₀ hs_pos).2 hM_hi
        have h2 : (∑ m ∈ Finset.Icc 1 (M - 1), ((m : ℝ)⁻¹)) / s ≤ log_div_s_ub :=
          (div_le_div_of_nonneg_right h_harm hs_pos.le).trans (hlog_bd s hs_ge)
        rw [add_div]; linarith only [h1, h2]
      calc (4 * (1 - δ) / (δ * t)) * ((M : ℝ) + ∑ m ∈ Finset.Icc 1 (M - 1), ((m : ℝ)⁻¹))
          ≤ ((4 / 1.5) / s) * ((M : ℝ) + ∑ m ∈ Finset.Icc 1 (M - 1), ((m : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_right h_pre
              (add_nonneg (Nat.cast_nonneg _)
                (Finset.sum_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)))
        _ = (4 / 1.5) * (((M : ℝ) + ∑ m ∈ Finset.Icc 1 (M - 1), ((m : ℝ)⁻¹)) / s) := by ring
        _ ≤ (4 / 1.5) * (M_slope + log_div_s_ub) :=
            mul_le_mul_of_nonneg_left h_div_s (by norm_num)
    have h_B3 := B3_terms_le_of_c2 (by linarith only [ht3600] : 81 ≤ t)
      (by norm_num : (0 : ℝ) < 0.795) hN₂_lb.le
    have h_B3_s : (1 / (2 * 0.795) + 1 + 1.001 / (12 * 0.795 ^ 2)) / t ≤
        (1 / (2 * 0.795) + 1 + 1.001 / (12 * 0.795 ^ 2)) / s₀ ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) ht
    have h_tail' :
        ‖riemannZeta (1 + t * I) - ∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-(1 + t * I))‖ ≤
          (M : ℝ) * (2 * δ / (1 - δ ^ 2)) + π * (1 + δ) * (M : ℝ) * ((M : ℝ) + 1) / t +
          (4 * (1 - δ) / (δ * t)) * ((M : ℝ) + ∑ m ∈ Finset.Icc 1 (M - 1), ((m : ℝ)⁻¹)) +
          1 / (2 * (N₂ : ℝ)) + 1 / t + Real.sqrt (1 + t ^ 2) / (12 * (N₂ : ℝ) ^ 2) +
          Real.sqrt (1 + t ^ 2) * Real.sqrt (4 + t ^ 2) * Real.sqrt (9 + t ^ 2) /
            (360 * (N₂ : ℝ) ^ 3) := h_tail
    linarith only [h_tail', h_t1, h_t2, h_t3, h_B3, h_B3_s]

private lemma log_div_six_div_s_le_60 {s : ℝ} (hs : 60 ≤ s) :
    (1 - 0.40546 + Real.log (s / 6)) / s ≤ 0.0567 := by
  let u : ℝ := Real.sqrt (s / 60)
  have hu_ge : 1 ≤ u := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs_eq : s = 60 * u ^ 2 := by
    have : u ^ 2 = s / 60 := Real.sq_sqrt (by linarith)
    linarith
  have hlog_div : Real.log (s / 6) = Real.log 10 + 2 * Real.log u := by
    have hs6 : s / 6 = 10 * (s / 60) := by ring
    have hs60 : s / 60 = u ^ 2 := (Real.sq_sqrt (by linarith)).symm
    rw [hs6, Real.log_mul (by norm_num) (by linarith), hs60, Real.log_pow]
    push_cast; ring
  have hlog10 : Real.log 10 ≤ 2.3026 := by
    have h10 : (10 : ℝ) = 2 * 5 := by norm_num
    rw [h10, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hu_quad : 2 * (u - 1) ≤ s / 120 := by
    have hsq : 0 ≤ (u - 2) ^ 2 := sq_nonneg _
    linarith [hs_eq]
  have hnum : 1 - 0.40546 + Real.log (s / 6) ≤ 2.8972 + s / 120 := by linarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

private lemma zeta_bound_range2_asym {t : ℝ} (ht : 3600 ≤ t) :
    ‖riemannZeta (1 + t * I)‖ ≤ Real.log t / 2 + 1.93 := by
  have ht_pos : 0 < t := by linarith
  let s : ℝ := Real.sqrt t
  have hs60 : 60 ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  have hs_pos : 0 < s := by linarith
  let M : ℕ := ⌈0.15 * s⌉₊
  let N₁ : ℕ := ⌊t / (2 * π * (M : ℝ) * (1 + 1.5 / s))⌋₊
  have hcore := zeta_tail_asym_core (s₀ := 60) (M_slope := 1 / 6) (d_hi := 0.025)
    (log_div_s_ub := 0.0567) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun s' hs' => log_div_six_div_s_le_60 hs') (by linarith : (60 : ℝ) ^ 2 ≤ t)
  obtain ⟨hN₁_ge, _, h_tail⟩ := hcore
  have hN₁_le : (N₁ : ℝ) ≤ t / (2 * π * (0.15 * s) * (1 + 0)) := by
    refine (Nat.floor_le (by positivity)).trans ?_
    refine div_le_div_of_nonneg_left ht_pos.le (by positivity) ?_
    have hM_lo : 0.15 * s ≤ (M : ℝ) := Nat.le_ceil _
    have ha : π * (0.15 * s) ≤ π * (M : ℝ) :=
      mul_le_mul_of_nonneg_left hM_lo Real.pi_pos.le
    calc 2 * π * (0.15 * s) * (1 + 0)
        = (2 * π * (0.15 * s)) * 1 := by ring
      _ ≤ (2 * π * (M : ℝ)) * (1 + 1.5 / s) :=
          mul_le_mul (by linarith) (by linarith [show (0 : ℝ) ≤ 1.5 / s by positivity])
            (by norm_num) (by positivity)
  have h_head := harmonic_head_bound hN₁_ge (t := t) (M_real := 0.15 * s) (d_lo := 0) (s := s)
    rfl hN₁_le (by positivity) le_rfl hs_pos
  have hpi_lo : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi_hi : π < 3.1416 := Real.pi_lt_d4
  have hlog_head : 1 + Real.log (s / (3 * π * (0.15 * s) * (1 + 0))) ≤ 0.708 := by
    have hpos : 0 < s / (3 * π * (0.15 * s) * (1 + 0)) := by positivity
    have h1 := Real.log_le_sub_one_of_pos hpos
    have h2 : s / (3 * π * (0.15 * s) * (1 + 0)) ≤ 1 / (0.45 * 3.1415) := by
      have heq : s / (3 * π * (0.15 * s) * (1 + 0)) = 1 / (0.45 * π) := by
        field_simp [hs_pos.ne', Real.pi_ne_zero]; ring
      rw [heq]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith [show (1 : ℝ) / (0.45 * 3.1415) ≤ 0.708 by norm_num]
  have h_harm_extra : π * (0.15 * s) * (1 + 0) / t ≤ 0.009 := by
    have ht_eq : t = s ^ 2 := (Real.sq_sqrt ht_pos.le).symm
    rw [ht_eq]
    have heq : π * (0.15 * s) * (1 + 0) / s ^ 2 = (0.15 * π) / s := by
      field_simp [hs_pos.ne']; ring
    rw [heq]
    have h1 : (0.15 * π) / s ≤ (0.15 * 3.1416) / 60 :=
      div_le_div₀ (by positivity) (by linarith) (by norm_num) hs60
    exact h1.trans (by norm_num)
  have htri : ‖riemannZeta (1 + t * I)‖ ≤
      ‖riemannZeta (1 + t * I) - ∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-(1 + t * I))‖ +
      ‖∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-(1 + t * I))‖ := by
    simpa using norm_add_le
      (riemannZeta (1 + t * I) - ∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-(1 + t * I)))
      (∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-(1 + t * I)))
  have hnum : (3 * (1 / 6 : ℝ) / (1 - 0.025 ^ 2) +
      3.1416 * (1 + 0.025) * (1 / 6) * (1 / 6 + 1 / 60) +
      (4 / 1.5) * (1 / 6 + 0.0567) +
      (1 / (2 * 0.795) + 1 + 1.001 / (12 * 0.795 ^ 2)) / 60 ^ 2 +
      1.001 ^ 3 / (360 * 0.795 ^ 3)) + 0.708 + 0.009 ≤ 1.93 := by norm_num
  change ‖riemannZeta (1 + t * I) - ∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-(1 + t * I))‖ ≤ _ at h_tail
  change ‖∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-(1 + t * I))‖ ≤ _ at h_head
  linarith only [htri, h_tail, h_head, hlog_head, h_harm_extra, hnum]

/-- Reusable Range 3 tail export (`t ≥ 10^{12}`): `∃ N₁ ∈ [1, 1.07 √t]` with tail `≤ 1.05`. -/
theorem zeta_tail_large_t {t : ℝ} (ht : 10 ^ 12 ≤ t) :
    ∃ N₁ : ℕ, 1 ≤ N₁ ∧ (N₁ : ℝ) ≤ 1.07 * Real.sqrt t ∧
      ‖riemannZeta (1 + t * I) - ∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-(1 + t * I))‖ ≤ 1.05 := by
  have hlog_bd : ∀ s : ℝ, (10 ^ 6 : ℝ) ≤ s →
      (1 - 0.40546 + Real.log (s / 6)) / s ≤ 0.0004 := by
    intro s hs
    let u : ℝ := Real.sqrt (s / 60)
    have hs60 : 60 ≤ s := by linarith
    have hu_ge : 100 ≤ u := by
      have : (100 : ℝ) ^ 2 ≤ s / 60 := by linarith
      exact Real.le_sqrt_of_sq_le this
    have hs_eq : s = 60 * u ^ 2 := by
      have : u ^ 2 = s / 60 := Real.sq_sqrt (by linarith)
      linarith
    have hlog_div : Real.log (s / 6) = Real.log 10 + 2 * Real.log u := by
      have hs6 : s / 6 = 10 * (s / 60) := by ring
      have hs60' : s / 60 = u ^ 2 := (Real.sq_sqrt (by linarith)).symm
      rw [hs6, Real.log_mul (by norm_num) (by linarith), hs60', Real.log_pow]
      push_cast; ring
    have hlog10 : Real.log 10 ≤ 2.3026 := by
      have h10 : (10 : ℝ) = 2 * 5 := by norm_num
      rw [h10, Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
    have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hu_div : 2 * u / s ≤ 0.00035 := by
      rw [div_le_iff₀ (by linarith), hs_eq]
      nlinarith
    have h1 : (1 - 0.40546 + Real.log 10) / s ≤ 3 / (10 ^ 6 : ℝ) := by
      refine div_le_div₀ (by positivity) (by linarith) (by positivity) hs
    have h2 : (2 * Real.log u) / s ≤ 2 * u / s :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hsplit : (1 - 0.40546 + Real.log (s / 6)) / s =
        (1 - 0.40546 + Real.log 10) / s + (2 * Real.log u) / s := by
      rw [hlog_div]; ring
    linarith
  have hcore := zeta_tail_asym_core (s₀ := 10 ^ 6) (M_slope := 0.150001) (d_hi := 1.5e-6)
    (log_div_s_ub := 0.0004) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlog_bd
    (by linarith : ((10 ^ 6 : ℝ) ^ 2) ≤ t)
  obtain ⟨hN₁, hN₁_le, htail⟩ := hcore
  refine ⟨_, hN₁, hN₁_le, htail.trans (by norm_num)⟩

/-- Range 2 bound: `‖ζ(1 + it)‖ ≤ (1 / 2) log t + 1.93` for all `t ≥ 47`. -/
theorem zeta_bound_range2 {t : ℝ} (ht : 47 ≤ t) :
    ‖riemannZeta (1 + t * I)‖ ≤ Real.log t / 2 + 1.93 := by
  by_cases ht81 : t ≤ 81
  · exact zeta_bound_B3_47_to_81 ht ht81
  · by_cases ht3600 : t ≤ 3600
    · exact zeta_bound_range2_fixed_M (by linarith) ht3600
    · exact zeta_bound_range2_asym (by linarith)

end Patel
