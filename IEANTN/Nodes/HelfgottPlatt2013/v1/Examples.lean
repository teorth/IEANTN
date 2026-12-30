/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.List.ChainOfFn
import IEANTN.Nodes.HelfgottPlatt2013.v1.Conclusions
import IEANTN.Nodes.Johnston.v1.Conclusions
import IEANTN.Nodes.PrimeInterval.v1.Conclusions

/-!
# Examples for `HelfgottPlatt2013.v1`

Johnston's upper cutoff `1.101·10²⁶` covers six complete ranges of width `2⁵⁴·10⁹`,
but not a seventh. We can fill those six ladders analytically: `proth_ladders`
requires prime rungs, not certificates of Proth form.
-/

namespace HelfgottPlatt2013.v1.Examples

open Real

private lemma theta_error (hθ : Johnston.v1.corollary_3_3_theta)
    {x : ℝ} (hx : 600 ≤ x) (hx' : x ≤ 1.101e26) :
    |Chebyshev.theta x - x| ≤ 1e17 := by
  have hs : √x ≤ 1.1e13 := sqrt_le_iff.mpr ⟨by norm_num, hx'.trans (by norm_num)⟩
  have hl : log x ≤ 61 := by
    apply (log_le_iff_le_exp (by linarith : 0 < x)).mpr
    calc
      x ≤ 2.7 ^ (61 : ℕ) := hx'.trans (by norm_num)
      _ ≤ exp 1 ^ (61 : ℕ) := by gcongr; linarith [exp_one_gt_d9]
      _ = exp 61 := by rw [← exp_nat_mul]; norm_num
  have hl₀ : 0 ≤ log x := log_nonneg (by linarith)
  refine (hθ x (by linarith) hx').le.trans ?_
  rw [div_le_iff₀ (by positivity : 0 < 8 * π)]
  calc
    √x * log x ^ 2 ≤ 1.1e13 * 61 ^ 2 := by gcongr
    _ ≤ 1e17 * (8 * π) := by linarith [pi_gt_three]

private lemma prime_in_cell (hθ : Johnston.v1.corollary_3_3_theta)
    (hI : PrimeInterval.v1.theta_characterisation) {a b : ℕ}
    (hlen : max 600 a + 10 ^ 17 * 2 < b) (hb : (b : ℝ) ≤ 1.101e26) :
    ∃ p : ℕ, Nat.Prime p ∧ max 600 a < p ∧ p ≤ b := by
  let x : ℕ := max 600 a
  have hx : (600 : ℝ) ≤ x := by exact_mod_cast le_max_left 600 a
  have hgap : (x : ℝ) + 1e17 * 2 < b := by norm_num; exact_mod_cast hlen
  have hleft := (abs_le.mp (theta_error hθ hx (by linarith))).2
  have hright := (abs_le.mp (theta_error hθ (by linarith) hb)).1
  have hsub : (x : ℝ) + (b - (x : ℝ)) = b := by ring
  obtain ⟨p, hp, hxp, hpb⟩ := (hI x (b - (x : ℝ))).mpr (by rw [hsub]; linarith)
  rw [hsub] at hpb
  exact ⟨p, hp, by exact_mod_cast hxp, by exact_mod_cast hpb⟩

/-- The list condition in `proth_ladders` for a single range. -/
private def Ladder (i : ℕ) (l : List ℕ) : Prop :=
  ∃ h t, l = h :: t ∧ 3 ≤ h ∧ (∀ p ∈ h :: t, Nat.Prime p) ∧
    (h :: t).IsChain (fun a b => a < b ∧ b ≤ a + (4 * 10 ^ 18 - 2)) ∧
    h ≤ i * (2 ^ 54 * 10 ^ 9) + 2 * 10 ^ 18 ∧
    (i + 1) * (2 ^ 54 * 10 ^ 9) < t.getLastD h + 2 * 10 ^ 18

private lemma step {a d u v : ℕ} (hd : d ≤ 10 ^ 18)
    (hu : max 600 a < u ∧ u ≤ a + d)
    (hv : max 600 (a + d) < v ∧ v ≤ a + d + d) :
    u < v ∧ v ≤ u + (4 * 10 ^ 18 - 2) := by
  omega

/-- Adjacent cells share a boundary, excluded on the left and included on the right.
Thus consecutive rungs are strictly ordered and at most two cell widths apart. -/
private lemma assemble {i n d : ℕ} (hn : 0 < n) (hd : d ≤ 10 ^ 18)
    (hwidth : n * d = 2 ^ 54 * 10 ^ 9) (p : Fin n → ℕ)
    (hp : ∀ j, Nat.Prime (p j) ∧ max 600 (i * (2 ^ 54 * 10 ^ 9) + j.val * d) < p j ∧
      p j ≤ i * (2 ^ 54 * 10 ^ 9) + (j.val + 1) * d) :
    Ladder i (List.ofFn p) := by
  have hne : List.ofFn p ≠ [] := mt List.ofFn_eq_nil_iff.mp hn.ne'
  obtain ⟨h, t, heq⟩ := List.exists_cons_of_ne_nil hne
  have hhead := List.head_ofFn hne
  simp only [heq, List.head_cons] at hhead
  have hfirst := hp ⟨0, hn⟩
  simp only [zero_mul, add_zero, zero_add, one_mul, ← hhead] at hfirst
  refine ⟨h, t, heq, by omega, ?_, ?_, by omega, ?_⟩
  · rw [← heq]
    intro q hq
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
    exact (hp j).1
  · rw [← heq, List.isChain_ofFn]
    intro j hj
    have ha := (hp ⟨j, by omega⟩).2
    have hb := (hp ⟨j + 1, hj⟩).2
    apply step (a := i * (2 ^ 54 * 10 ^ 9) + j * d) hd
    · simpa only [Nat.succ_mul, ← add_assoc] using ha
    · simpa only [Nat.succ_mul, ← add_assoc] using hb
  · have hlast := List.getLast_ofFn hne
    simp only [heq] at hlast
    rw [← List.getLastD_cons (a := h), Nat.succ_mul]
    change _ < (h :: t).getLast (by simp) + _
    rw [hlast]
    have hlo := (hp ⟨n - 1, by omega⟩).2.1
    change max 600 (i * (2 ^ 54 * 10 ^ 9) + (n - 1) * d) < _ at hlo
    have hw : (n - 1) * d + d = 2 ^ 54 * 10 ^ 9 := by
      rw [← Nat.succ_mul, show (n - 1).succ = n by omega, hwidth]
    omega

/-- The first six instances of `proth_ladders`, with exactly `2²⁵` rungs each.
Use cells of width `2²⁹·10⁹` and raise the left endpoint of the very first cell
to `600` to stay inside Johnston's range. -/
example (hθ : Johnston.v1.corollary_3_3_theta)
    (hI : PrimeInterval.v1.theta_characterisation) :
    ∃ L : ℕ → List ℕ, ∀ i < 6, (L i).length = 2 ^ 25 ∧ Ladder i (L i) := by
  let d : ℕ := 2 ^ 29 * 10 ^ 9
  have cells (i : Fin 6) (j : Fin (2 ^ 25)) :
      ∃ p : ℕ, Nat.Prime p ∧ max 600 (i.val * (2 ^ 54 * 10 ^ 9) + j.val * d) < p ∧
        p ≤ i.val * (2 ^ 54 * 10 ^ 9) + (j.val + 1) * d := by
    apply prime_in_cell hθ hI
    · rw [Nat.succ_mul, ← add_assoc]
      have : 600 + 10 ^ 17 * 2 < d := by norm_num [d]
      omega
    · refine le_trans (b := (6 : ℝ) * (2 ^ 54 * 10 ^ 9)) ?_ (by norm_num)
      exact_mod_cast (show i.val * (2 ^ 54 * 10 ^ 9) + (j.val + 1) * d ≤
        6 * (2 ^ 54 * 10 ^ 9) by unfold d; omega)
  choose p hp using cells
  refine ⟨fun i => if hi : i < 6 then List.ofFn (p ⟨i, hi⟩) else [], ?_⟩
  intro i hi
  simp only [dite_eq_left hi]
  refine ⟨List.length_ofFn, assemble (d := d) (by norm_num) ?_ ?_ _ (hp ⟨i, hi⟩)⟩ <;>
    norm_num [d]

end HelfgottPlatt2013.v1.Examples
