/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Solution.Formula
import Solution.Bounds

/-! # Pointwise bounds on the cancellation kernel -/

noncomputable section
namespace ButheKernel

private theorem cell_data {s : ℝ} (hs : 0 < s) (ht : s ≤ 1) :
    let n : ℝ := ⌊1/s⌋₊
    1 ≤ n ∧ 0 ≤ 1/s - n ∧ 1/s - n ≤ 1 := by
  dsimp only
  refine ⟨?_, sub_nonneg.mpr (Nat.floor_le (by positivity)), ?_⟩
  · have h : 1 ≤ ⌊1/s⌋₊ := Nat.le_floor (by rw [le_div_iff₀ hs]; simpa)
    exact_mod_cast h
  · linarith [Nat.lt_floor_add_one (1 / s)]

theorem P_nonneg (s : ℝ) : 0 ≤ P s := by
  rcases le_or_gt s 0 with h | h
  · rw [P_of_nonpos h]
  rcases le_or_gt 1 s with h' | h'
  · rw [P_eq_zero h']
  let n : ℝ := ⌊1/s⌋₊
  let r := 1 / s - n
  obtain ⟨hn, hr, hr'⟩ := cell_data h h'.le
  have hh : 0 ≤ n-1+9*r^2-6*r^3 := by
    have h1 : 0 ≤ n - 1 := sub_nonneg.mpr hn
    have h2 : 0 ≤ 9 - 6*r := by change r ≤ 1 at hr'; linarith
    linarith only [h1, mul_nonneg h2 (sq_nonneg r)]
  rw [P_formula h]
  exact div_nonneg (mul_nonneg (by positivity) hh) (by norm_num)

theorem P_le (s : ℝ) : P s ≤ 0.18 := by
  rcases le_or_gt s 0 with h | h
  · rw [P_of_nonpos h]; norm_num
  rcases le_or_gt 1 s with h' | h'
  · rw [P_eq_zero h']; norm_num
  obtain ⟨hn, hr, hr'⟩ := cell_data h h'.le
  have hp := poly_upper hn hr hr'
  rw [add_sub_cancel] at hp
  rw [P_formula h]
  have he : s^3 * (1/s)^3 = 1 := by field_simp
  linarith only [he, mul_le_mul_of_nonneg_left hp (pow_nonneg h.le 3)]

theorem P_lower {s : ℝ} (hs : 0 < s) (ht : s ≤ 1 / 6) : 0.14 ≤ P s := by
  obtain ⟨_, hr, hr'⟩ := cell_data hs (by linarith)
  have hf : 6 ≤ ⌊1/s⌋₊ := Nat.le_floor (by rw [le_div_iff₀ hs]; norm_num; linarith)
  have hn : (6 : ℝ) ≤ ⌊1/s⌋₊ := by exact_mod_cast hf
  have hp := poly_lower hn hr hr'
  rw [add_sub_cancel] at hp
  rw [P_formula hs]
  have he : s^3 * (1/s)^3 = 1 := by field_simp
  linarith only [he, mul_le_mul_of_nonneg_left hp (pow_nonneg hs.le 3)]

theorem K_nonneg (s : ℝ) : 0 ≤ K s := by
  unfold K
  linarith [P_nonneg s, P_nonneg (4*s)]

theorem K_le (s : ℝ) : K s ≤ 0.72 := by
  unfold K
  linarith [P_le s, P_le (4*s)]

theorem K_eq_zero {s : ℝ} (hs : 1 ≤ s) : K s = 0 := by
  rw [K, P_eq_zero hs, P_eq_zero (show 1 ≤ 4 * s by linarith)]
  ring

private theorem last_cell {s : ℝ} (h : 1 / 2 ≤ s) (h' : s ≤ 1) : P s = cubic 1 s := by
  simpa using P_cell 1 (s := s) le_rfl (by norm_num; linarith) (by simpa)

theorem sK_le (s : ℝ) : s * K s ≤ 0.105 := by
  rcases le_or_gt s (1/8) with h | h
  · have hc := mul_le_mul_of_nonneg_right h (K_nonneg s)
    linarith [K_le s]
  rcases le_or_gt s (1/4) with h' | h'
  · rw [K, last_cell (s := 4 * s) (by linarith) (by linarith)]
    exact (mul_le_mul_of_nonneg_left (add_le_add_left (P_le s) _) (by linarith : 0 ≤ s)).trans
      (sk_mid h.le h')
  rw [K, P_eq_zero (show 1 ≤ 4*s by linarith), mul_zero, add_zero]
  rcases le_or_gt s (1/2) with h'' | h''
  · have hc := mul_le_mul_of_nonneg_right h'' (P_nonneg s)
    linarith [P_le s]
  rcases le_or_gt s 1 with h''' | h'''
  · rw [last_cell h''.le h''']
    exact sk_high h''.le h'''
  · rw [P_eq_zero h'''.le]; norm_num

end ButheKernel
