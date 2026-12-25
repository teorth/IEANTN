/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Solution.Arithmetic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace Arithmetic

private theorem div_round (x d : ℕ) (hd : 0 < d) :
    ((x / d : ℕ) : ℝ) ≤ (x : ℝ) / d ∧
    (x : ℝ) / d ≤ ((x / d : ℕ) : ℝ) + 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ hd', div_le_iff₀ hd']
  constructor
  · exact_mod_cast Nat.div_mul_le_self x d
  · rw [mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ x hd).le

-- Multiplication by a contraction preserves the old error, and its floor adds one unit.
private theorem mul_round (c d x : ℕ) (hd : 0 < d) (r y e : ℝ)
    (hr : (c : ℝ) / d = r) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (he : 0 ≤ e)
    (hx : (x : ℝ) ≤ y ∧ y ≤ (x : ℝ) + e) :
    ((c * x / d : ℕ) : ℝ) ≤ r * y ∧ r * y ≤ ((c * x / d : ℕ) : ℝ) + 1 + e := by
  have h := div_round (c * x) d hd
  rw [Nat.cast_mul, mul_div_right_comm, hr] at h
  refine ⟨h.1.trans (mul_le_mul_of_nonneg_left hx.1 hr₀), ?_⟩
  calc
    r * y ≤ r * ((x : ℝ) + e) := mul_le_mul_of_nonneg_left hx.2 hr₀
    _ = r * x + r * e := mul_add _ _ _
    _ ≤ _ := add_le_add h.2 (mul_le_of_le_one_left he hr₁)

private noncomputable def realHorner (s z : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => s / ((17 - 2*j : ℕ) : ℝ) + z^2 * realHorner s z j

private theorem horner_round (a b : ℕ) (hb : 0 < b) (hz : (a : ℝ) / b ≤ 1/3)
    (j : ℕ) (hj : j ≤ 9) :
    (horner (a*a) (b*b) j : ℝ) ≤ realHorner scale ((a : ℝ) / b) j ∧
    realHorner scale ((a : ℝ) / b) j ≤ (horner (a*a) (b*b) j : ℝ) + 2*j := by
  induction j with
  | zero => simp [horner, realHorner]
  | succ j ih =>
    have h₁ := div_round scale (17 - 2*j) (by omega)
    have hz₀ : 0 ≤ (a : ℝ) / b := by positivity
    have h₂ := mul_round (a*a) (b*b) (horner (a*a) (b*b) j) (Nat.mul_pos hb hb)
      (((a : ℝ) / b)^2) (realHorner scale ((a : ℝ) / b) j) (2*j)
      (by rw [div_pow, sq, sq, Nat.cast_mul, Nat.cast_mul]) (sq_nonneg _)
      (by nlinarith) (by positivity) (ih (by omega))
    rw [horner, realHorner, Nat.cast_add, Nat.cast_succ]
    refine ⟨add_le_add h₁.1 h₂.1, (add_le_add h₁.2 h₂.2).trans ?_⟩
    exact le_of_eq (by ring)

private theorem realHorner_nine (s z : ℝ) :
    2 * z * realHorner s z 9 =
      (2 * ∑ i ∈ Finset.range 9, z^(2*i+1) / (2*(i:ℝ)+1)) * s := by
  norm_num [realHorner, Finset.sum_range_succ]
  ring

theorem ilog_round (a b : ℕ) (hb : 0 < b) (hz : (a:ℝ) / b ≤ 1/3) :
    let z := (a:ℝ) / b
    let p := 2 * ∑ i ∈ Finset.range 9, z^(2*i+1) / (2*(i:ℝ)+1)
    let q : ℝ := ((2*a*horner (a*a) (b*b) 9 / b : ℕ) : ℝ) / scale
    q ≤ p ∧ p ≤ q + 20 / (scale:ℝ) := by
  intro z p q
  have h := mul_round (2*a) b (horner (a*a) (b*b) 9) hb (2*z)
    (realHorner scale z 9) (2*(9:ℕ)) (by simp [z, mul_div_assoc])
    (by unfold z; positivity) (by unfold z; linarith) (by positivity)
    (horner_round a b hb hz 9 le_rfl)
  rw [realHorner_nine] at h
  have hs : (0 : ℝ) < scale := by unfold scale; positivity
  unfold q
  rw [div_le_iff₀ hs, ← add_div, le_div_iff₀ hs]
  exact ⟨h.1, h.2.trans (by rw [add_assoc]; norm_num)⟩

end Arithmetic
