/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Solution.Zeros
import Solution.Low
import IEANTN.Nodes.FKSInputs.v1.Conclusions
import Solution.Cloud

/-!
# Charge each weight layer to a rectangle of zeros

Write `R = 5.5666305`, `L = √(log x / R)`, `u = RL(1 - β)`, `y = log γ / L`.
After removing `exp (-2L)` the weight is `exp (score L z)` with score `L(2 - u - y)`.
The zero-free region gives `uy ≥ 1`. Thus `u + y ≥ 2`, and if `u + y < w + 1 / w`
for `w ≥ 1` then both `u` and `y` are strictly below `w`. This is `region` below.
The strict inequalities are exactly what the open count `zetaN'` requires.
-/

noncomputable section
namespace FKSTransfer.v1.Saddle
open Real Finset IEANTN FKSInputs.v1
set_option maxHeartbeats 900000

def score (L : ℝ) (z : ℂ) := Cloud.score L z.re (log z.im)

def σ (L w : ℝ) := Cloud.edge L w

lemma region {L w : ℝ} {z : ℂ} (hl : 0 < L) (hw : 1 ≤ w) (hi : 1 < z.im)
    (hf : z.re ≤ 1 - 1 / (5.5666305 * log z.im)) :
    score L z ≤ 0 ∧ (-(w - 1) ^ 2 / w * L < score L z → σ L w < z.re ∧ z.im < exp (w * L)) := by
  obtain ⟨h, h'⟩ := Cloud.localize hl hw (log_pos hi) hf
  exact ⟨h, fun he ↦ ⟨(h' he).1, (log_lt_iff_lt_exp (by linarith)).mp (h' he).2⟩⟩

/-- A uniform bound for the rectangle from `region`, with the scalar estimates for
`exp (0.48 w² + 0.015 w)` and the resulting count coefficient supplied separately. -/
lemma rectangle {L w E D : ℝ} (hl : 180 ≤ L) (hw : 1 ≤ w) (hu : w ≤ 2)
    (hd : density_bound) (he : exp (0.48 * w ^ 2 + 0.015 * w) ≤ E)
    (hD : 17.4194 * E * w ^ 3 + 0.017 * w ^ 2 ≤ D) :
    zetaN' (σ L w) (exp (w * L)) ≤ D * L ^ 3 := by
  have hp : 0 < L := by linarith
  have wp : 0 < w := by linarith
  have hs : 0.99 ≤ σ L w := by unfold σ Cloud.edge; field_simp; linarith
  have hs' : σ L w < 1 := sub_lt_self _ (by positivity)
  apply (hd _ _ hs hs' (by nlinarith)).trans
  have eq : 5 - 2 * σ L w = 3 + 2 * w / (5.5666305 * L) := by unfold σ Cloud.edge; ring
  rw [eq, Real.rpow_add (by positivity), show (w * L) ^ (3 : ℝ) = (w * L) ^ 3 by norm_cast,
      Real.rpow_def_of_pos (by positivity)]
  have hlog := (log_le_log (by positivity : 0 < w * L)
    (by nlinarith : w * L ≤ 2 * L)).trans (Cloud.logSmall hl)
  have h1 : exp (8 / 3 * (1 - σ L w) * (w * L))
    * exp (log (w * L) * (2 * w / (5.5666305 * L))) ≤ E := by
    rw [← exp_add]
    apply le_trans (exp_le_exp.mpr _) he
    unfold σ Cloud.edge
    field_simp
    linarith only [hlog, mul_nonneg wp.le hp.le, hp]
  have h2 : 2.9089 * (w * L) ^ 2 ≤ 0.017 * w ^ 2 * L ^ 3 := by
    nlinarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ w ^ 2 * L ^ 2 by positivity),
      show 0 ≤ w ^ 2 * L ^ 2 by positivity]
  linarith only [h2, mul_le_mul_of_nonneg_right h1 (show 0 ≤ (w * L) ^ 3 by positivity),
    mul_le_mul_of_nonneg_right hD (show 0 ≤ L ^ 3 by positivity)]

/-- Sum of normalized weights capped at `r`, with multiplicity. -/
def mass (L r : ℝ) (S : Finset ℂ) := ∑ z ∈ S, min (exp (score L z)) r * (zetaOrder z : ℝ)

/-- Lowering the cap from `a` to `b` changes each weight by at most `a - b`, and
only at zeros whose weight strictly exceeds `b`. Thus only one count is needed. -/
lemma layer {L w E D a b : ℝ} {S : Finset ℂ} (hl : 180 ≤ L)
    (hs : ZetaZeroes.v1.zeroes_off_axis_in_strip)
    (hd : density_bound)
    (hS : ∀ z ∈ S, z ∈ zeros Set.univ (exp (4 * L)) ∧ 1 < z.im ∧ z.re < 1 ∧
       z.re ≤ 1 - 1 / (5.5666305 * log z.im))
    (hw : 1 ≤ w) (hu : w ≤ 2) (he : exp (0.48 * w ^ 2 + 0.015 * w) ≤ E)
    (hD : 17.4194 * E * w ^ 3 + 0.017 * w ^ 2 ≤ D) (hab : b ≤ a)
    (hb : exp (-(w - 1) ^ 2 / w * L) ≤ b) :
    mass L a S ≤ mass L b S + (a - b) * D * L ^ 3 := by
  classical
  let P := fun z : ℂ ↦ b < exp (score L z)
  have hcount : (∑ z ∈ S with P z, (zetaOrder z : ℝ)) ≤ D * L ^ 3 := by
    apply le_trans _ (rectangle hl hw hu hd he hD)
    apply count hs
    intro z hz
    obtain ⟨hz, he'⟩ := mem_filter.mp hz
    obtain ⟨hm, hi, hre, hf⟩ := hS z hz
    obtain ⟨hσ, ht⟩ := (region (by linarith : 0 < L) hw hi hf).2 (exp_lt_exp.mp (hb.trans_lt he'))
    exact ⟨⟨hσ, hre⟩, ⟨hm.2.1.1, ht⟩, hm.2.2⟩
  rw [mul_assoc (a - b)]
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left hcount (sub_nonneg.mpr hab)) _)
  unfold mass
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z hz ↦ ?_
  have ho := order_nonneg (hS z hz).1.2.1.1
  by_cases q : P z
  · rw [ite_eq_left q, min_eq_right (le_of_lt (show b < exp (score L z) from q))]
    linarith only [mul_le_mul_of_nonneg_right (min_le_right (exp (score L z)) a) ho]
  · have q' : exp (score L z) ≤ b := le_of_not_gt q
    rw [ite_eq_right q, min_eq_left q', min_eq_left (q'.trans hab), mul_zero, add_zero]

lemma weight {w b : ℝ} {L : ℝ} (hl : 180 ≤ L) (hw : 1 ≤ w)
    (hb : exp (-(w - 1) ^ 2 / w * 180) ≤ b) : exp (-(w - 1) ^ 2 / w * L) ≤ b := by
  apply le_trans _ hb
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left hl (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (by linarith))

/-- The last cap is `exp (-L / 2)`. Use the whole strip at `0.99` to bound what remains. -/
lemma tail {L : ℝ} {S : Finset ℂ} (hl : 180 ≤ L)
    (hs : ZetaZeroes.v1.zeroes_off_axis_in_strip) (hd : density_bound)
    (hS : ∀ z ∈ S, z ∈ zeros (Set.Ioo 0.99 1) (exp (4 * L))) :
    mass L (exp (-(2 - 1) ^ 2 / 2 * L)) S ≤ 1 := by
  have hc : (∑ z ∈ S, (zetaOrder z : ℝ)) ≤ zetaN' 0.99 (exp (4 * L)) := count hs hS
  apply le_trans (b := exp (-(2 - 1) ^ 2 / 2 * L) * ∑ z ∈ S, (zetaOrder z : ℝ))
  · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_right
      (min_le_right _ _) (order_nonneg (hS z hz).2.1.1)
  apply le_trans (mul_le_mul_of_nonneg_left
    (hc.trans (hd _ _ le_rfl (by norm_num) (by linarith))) (exp_pos _).le)
  exact Cloud.tail_bound hl

end FKSTransfer.v1.Saddle
