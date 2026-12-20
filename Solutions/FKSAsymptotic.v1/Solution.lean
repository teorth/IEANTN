/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.FKSAsymptotic.v1.Conclusions
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Monotonicity and refinement of the FKS sum

In (3.33) the factor `C₁,ₖ` still depends on `L = log t₀`. To compare its values at `L ≤ M`,
write the difference of two powers at a single `w` as a product of nonnegative increasing
functions of `w`. This makes the difference of the normalized densities increasing too.
-/

noncomputable section
namespace FKSAsymptotic.v1
open Real Finset

private def shape (q w : ℝ) : ℝ := exp (16 * w / (3 * 5.5666305)) * w ^ q

private lemma shape_nonneg (q : ℝ) {w : ℝ} (hw : 1 ≤ w) : 0 ≤ shape q w := by
  unfold shape
  positivity

private lemma shape_mono {q u v : ℝ} (hq : 0 ≤ q) (hu : 1 ≤ u) (huv : u ≤ v) :
    shape q u ≤ shape q v := by
  unfold shape
  have hu' : 0 ≤ u := by linarith
  exact mul_le_mul (exp_le_exp.mpr (by gcongr)) (rpow_le_rpow hu' huv hq)
    (by positivity) (by positivity)

private lemma density_mono {L u v : ℝ} (hL : 0 < L) (hu : 1 ≤ u) (huv : u ≤ v) :
    density L u ≤ density L v := by
  have hu' : 0 ≤ u := by linarith
  unfold density
  exact add_le_add (mul_le_mul_of_nonneg_left (shape_mono (by positivity) hu huv)
    (by positivity)) (by gcongr)

private lemma scale_le {L M : ℝ} (hL : exp 1 ≤ L) (h : L ≤ M) :
    L ^ (4 / (5.5666305 * L)) ≥ M ^ (4 / (5.5666305 * M)) := by
  have hL' := (exp_pos 1).trans_le hL
  have hM := hL'.trans_le h
  rw [rpow_def_of_pos hL', rpow_def_of_pos hM, ge_iff_le, exp_le_exp]
  have hlog : log M / M ≤ log L / L := log_div_self_antitoneOn hL (hL.trans h) h
  calc
    _ = 4 / 5.5666305 * (log M / M) := by ring
    _ ≤ 4 / 5.5666305 * (log L / L) := by gcongr
    _ = _ := by ring

private lemma shape_gap {p q u v : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hu : 1 ≤ u) (huv : u ≤ v) :
    shape q u - shape p u ≤ shape q v - shape p v := by
  have heq (w : ℝ) (hw : 1 ≤ w) :
      shape q w - shape p w = shape p w * (w ^ (q - p) - 1) := by
    have hw' : 0 < w := by linarith
    unfold shape
    rw [rpow_sub hw', mul_sub, mul_one, mul_assoc, mul_div_cancel₀ _ (by positivity)]
  rw [heq u hu, heq v (hu.trans huv)]
  exact mul_le_mul (shape_mono hp hu huv)
    (sub_le_sub (rpow_le_rpow (by linarith) huv (sub_nonneg.mpr hpq)) le_rfl)
    (sub_nonneg.mpr (one_le_rpow hu (sub_nonneg.mpr hpq))) (shape_nonneg _ (hu.trans huv))

private lemma density_gap {L M u v : ℝ} (hL : exp 1 ≤ L) (h : L ≤ M)
    (hu : 1 ≤ u) (huv : u ≤ v) :
    density L u - density M u ≤ density L v - density M v := by
  have hL' := (exp_pos 1).trans_le hL
  have hM := hL'.trans_le h
  have hu' : 0 ≤ u := by linarith
  let a := 17.4194 * L ^ (4 / (5.5666305 * L))
  let b := 17.4194 * M ^ (4 / (5.5666305 * M))
  let p := 3 + 4 / (5.5666305 * M)
  let q := 3 + 4 / (5.5666305 * L)
  have hab : b ≤ a := mul_le_mul_of_nonneg_left (scale_le hL h) (by norm_num)
  have hp : 0 ≤ p := by unfold p; positivity
  have hpq : p ≤ q := by unfold p q; gcongr
  have ht : 0 ≤ 2.9089 / L - 2.9089 / M := sub_nonneg.mpr (by gcongr)
  have decomp (w : ℝ) : density L w - density M w =
      (a - b) * shape p w + a * (shape q w - shape p w) + (2.9089 / L - 2.9089 / M) * w ^ 2 := by
    unfold density a b p q shape
    ring
  rw [decomp u, decomp v]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (shape_mono hp hu huv) (sub_nonneg.mpr hab))
    (mul_le_mul_of_nonneg_left (shape_gap hp hpq hu huv) (by unfold a; positivity)))
    (mul_le_mul_of_nonneg_left (by gcongr) ht)

private lemma density_first {L M w : ℝ} (hL : exp 1 ≤ L) (h : L ≤ M) (hw : 1 ≤ w) :
    density M w ≤ density L w := by
  have hL' := (exp_pos 1).trans_le hL
  have hM := hL'.trans_le h
  have hw' : 0 < w := by linarith
  have hscale := scale_le hL h
  unfold density
  gcongr

private lemma grid_one (K i : ℕ) : 1 ≤ grid K i := by
  unfold grid
  exact le_add_of_nonneg_right (by positivity)

private lemma grid_mono (K i : ℕ) : grid K i ≤ grid K (i + 1) := by
  unfold grid
  gcongr
  exact Nat.le_succ _

private def term (K : ℕ) (L : ℝ) (i : ℕ) : ℝ :=
  weight L (grid K i) * (density L (grid K (i + 1)) - (if i = 0 then 0 else density L (grid K i)))

theorem challenge_coefficient_antitone : coefficient_antitone := by
  intro K _ L hL M _ h
  change exp 1 ≤ L at hL
  have hM := ((exp_pos 1).trans_le hL).trans_le h
  unfold coefficient
  gcongr 2 * (∑ i ∈ _, ?_) + _ + _ + _
  have hi := grid_one K i
  have hi' := grid_one K (i+1)
  have hw : weight M (grid K i) ≤ weight L (grid K i) := by
    unfold weight
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left h
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by linarith))
  refine mul_le_mul hw ?_ ?_ (exp_pos _).le
  · split
    · simpa using density_first hL h hi'
    · linarith only [density_gap hL h hi (grid_mono K i)]
  · split
    · rw [sub_zero]; unfold density; have : 0 < grid K (i + 1) := by linarith
      positivity
    · exact sub_nonneg.mpr (density_mono hM hi (grid_mono K i))

private lemma weight_le {u v L : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) (hL : 0 < L) :
    weight L v ≤ weight L u := by
  have hu' : 0 < u := by linarith
  have hv' := hu'.trans_le huv
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ hL.le
  rw [div_le_div_iff₀ hv' hu']
  have hp : 0 ≤ (v - u) * (u * v - 1) := by
    exact mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hu
      (hu.trans huv)))
  linarith only [hp]

private lemma grid_even (K i : ℕ) : grid (2*K) (2*i) = grid K i := by
  unfold grid
  push_cast
  ring

private lemma split_term (K i : ℕ) {L : ℝ} (hL : 0 < L) :
    term (2*K) L (2*i) + term (2*K) L (2*i+1) ≤ term K L i := by
  have hleft := grid_mono (2*K) (2*i)
  have hright := grid_mono (2*K) (2*i+1)
  rw [grid_even] at hleft
  rw [show 2*i+1+1 = 2*(i+1) by omega, grid_even] at hright
  have hw := weight_le (grid_one K i) hleft hL
  have hd := density_mono hL (grid_one (2*K) (2*i+1)) hright
  have hprod := mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hd)
  unfold term
  rw [show 2*i+1+1 = 2*(i+1) by omega, grid_even, grid_even,
    ite_eq_right (show 2*i+1 ≠ 0 by omega)]
  simp only [show (2*i = 0) = (i = 0) by simp]
  linarith only [hprod]

private lemma split_sum (K n : ℕ) {L : ℝ} (hL : 0 < L) :
    ∑ i ∈ range (2*n), term (2*K) L i ≤ ∑ i ∈ range n, term K L i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n+1) = 2*n+1+1 by omega, sum_range_succ, sum_range_succ,
      sum_range_succ, add_assoc]
    exact add_le_add ih (split_term K n hL)

theorem challenge_coefficient_doubling : coefficient_doubling := by
  intro K _ L hL
  unfold coefficient
  exact add_le_add_left (add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (split_sum K K hL) (by norm_num)) _) _) _

end FKSAsymptotic.v1
