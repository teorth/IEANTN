/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Solution.Interface

/-! # Polynomial identities from the sums over multiples

Instead of invoking separate power sums, check the difference of each closed
form at consecutive integer indices. This also handles the closed cell edges.
-/

noncomputable section
namespace ButheKernel

private theorem partial_P (n : ℕ) (s : ℝ) (h : (n : ℝ) * s ≤ 1) :
    ∑ i ∈ Finset.range n, ((i + 1 : ℝ) * dw ((i + 1 : ℝ) * s)) = cubic n s := by
  induction n with
  | zero => simp [cubic]
  | succ n ih =>
    rw [Nat.cast_succ] at h
    have h' : (n : ℝ) * s ≤ 1 := by
      rcases le_total s 0 with hs | hs
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs).trans zero_le_one
      · linarith
    rw [Finset.sum_range_succ, ih h', dw, ite_eq_left h, Nat.cast_succ]
    unfold cubic
    ring

theorem P_floor {s : ℝ} (hs : 0 < s) : P s = cubic ⌊1/s⌋₊ s := by
  exact partial_P _ _ ((le_div_iff₀ hs).mp (Nat.floor_le (by positivity)))

theorem P_formula {s : ℝ} (hs : 0 < s) :
    let n : ℝ := ⌊1 / s⌋₊
    let r := 1 / s - n
    P s = s^3 * n * (n+1) * (n-1+9*r^2-6*r^3) / 6 := by
  dsimp only
  rw [P_floor hs, cubic]
  field_simp
  ring

theorem P_cell (n : ℕ) {s : ℝ} (hn : 1 ≤ n) (ha : 1 / ((n : ℝ)+1) ≤ s)
    (hb : s ≤ 1 / (n : ℝ)) : P s = cubic n s := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < s := lt_of_lt_of_le (by positivity) ha
  have h : (n : ℝ) * s ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hn').mp hb
  have hlo := (le_div_iff₀ hs).mpr h
  have hhi : 1 / s ≤ (n : ℝ)+1 := by
    rw [div_le_iff₀ hs, mul_comm]; exact (div_le_iff₀ (by positivity)).mp ha
  rcases hhi.eq_or_lt with he | hl
  · have he' : 1 / s = ((n+1 : ℕ) : ℝ) := by simpa using he
    have hd : ((n : ℝ) + 1) * s = 1 := by rw [← he]; field_simp
    unfold P
    rw [he', Nat.floor_natCast, Finset.sum_range_succ, partial_P _ _ h, hd]
    norm_num [dw]
  · rw [P_floor hs, (Nat.floor_eq_iff (by positivity)).mpr ⟨hlo, hl⟩]

theorem P_of_nonpos {s : ℝ} (hs : s ≤ 0) : P s = 0 := by
  have h : 1 / s ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one hs
  rw [P, Nat.floor_of_nonpos h]; simp

theorem P_eq_zero {s : ℝ} (hs : 1 ≤ s) : P s = 0 := by
  rcases hs.eq_or_lt with h | h
  · subst s; norm_num [P, dw]
  have hs' : 0 < s := by linarith
  have hf : ⌊1 / s⌋₊ = 0 := by
    rw [Nat.floor_eq_iff (by positivity), Nat.cast_zero, zero_add]
    exact ⟨by positivity, (div_lt_iff₀ hs').mpr (by simpa)⟩
  rw [P, hf]; simp

private def quartic (n s : ℝ) : ℝ := (n - 4*n*(n+1)*s + 3*n*(n+1)*(2*n+1)*s^2
    - 4*n^2*(n+1)^2*s^3 + n*(n+1)*(2*n+1)*(3*n^2+3*n-1)*s^4/6) / 4

private theorem partial_W (n : ℕ) (s : ℝ) (hs : 0 < s) (h : (n : ℝ) * s ≤ 1) :
    ∑ i ∈ Finset.range n, w ((i + 1 : ℝ) * s) = quartic n s := by
  induction n with
  | zero => simp [quartic]
  | succ n ih =>
    rw [Nat.cast_succ] at h
    rw [Finset.sum_range_succ, ih (by linarith), w, ite_eq_left h, Nat.cast_succ]
    unfold quartic
    ring

theorem W_recip (n : ℕ) (hn : 1 ≤ n) :
    W (1 / (n : ℝ)) = -1/8 + 1/(6*(n : ℝ)) - 1/(24*(n : ℝ)^3) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h : 1 / (1 / (n : ℝ)) = n := by simp
  rw [W, h, Nat.floor_natCast, partial_W _ _ (by positivity) (by field_simp; exact le_rfl)]
  unfold quartic
  field_simp
  ring

end ButheKernel
