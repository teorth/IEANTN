/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.PlattTrudgian2015.v1.Conclusions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-! # Platt and Trudgian, Corollary 2 -/

namespace PT

open Complex Filter Topology
open scoped ComplexConjugate

private lemma shift_lower :
    1.46055295 < 0.732 * (4.678 : ℝ) ^ ((1 : ℝ) / 6) * Real.log 4.678 := by
  have hr : 1.2932327759 < (4.678 : ℝ) ^ ((1 : ℝ) / 6) := by
    apply (pow_lt_pow_iff_left₀ (by norm_num) (by positivity) (show 6 ≠ (0 : ℕ) by decide)).mp
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have hl : 1.5428706679 < Real.log 4.678 := by
    -- Expand log(4.678/5) about 1.
    have e := (abs_le.mp (Real.abs_log_sub_add_sum_range_le
      (x := 0.0644) (by norm_num) 9)).1
    rw [show (4.678 : ℝ) = 5 * (1 - 0.0644) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    norm_num [Finset.sum_range_succ] at e ⊢
    linarith only [e, Real.log_five_gt_d9]
  calc
    _ < (0.732 : ℝ) * 1.2932327759 * 1.5428706679 := by norm_num
    _ ≤ _ := by gcongr

private lemma shift_strictMono : StrictMonoOn
    (fun x : ℝ => 0.732 * x ^ ((1 : ℝ) / 6) * Real.log x) (Set.Ici 1) := by
  intro x hx y _ hxy
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hy' := hx'.trans hxy
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx'.le hxy.le (by norm_num)) (by norm_num))
    (Real.log_lt_log hx' hxy) (Real.log_nonneg hx) (by positivity)

private lemma shift_zero
    (small : ∀ t : ℝ, 0 < t → t ≤ 2 → ‖riemannZeta (1 / 2 + t * I)‖ ≤ 1.4605) :
    ‖riemannZeta (1 / 2 + ((0 : ℝ) : ℂ) * I)‖ ≤ 1.4605 := by
  have hc : ContinuousAt (fun t : ℝ => ‖riemannZeta (1 / 2 + t * I)‖) 0 := by
    have h : ContinuousAt (fun t : ℝ => (1 / 2 : ℂ) + t * I) 0 := by fun_prop
    exact ((differentiableAt_riemannZeta (by norm_num)).continuousAt.comp h).norm
  apply le_of_tendsto (hc.continuousWithinAt (s := Set.Ioi 0))
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num)] with t ht
  exact small t ht.1 ht.2

theorem shift (h : PlattTrudgian2015.v1.theorem_1)
    (small : ∀ t : ℝ, 0 < t → t ≤ 2 → ‖riemannZeta (1 / 2 + t * I)‖ ≤ 1.4605) :
    PlattTrudgian2015.v1.corollary_q := by
  intro t Q hQ
  have he : ‖riemannZeta (1 / 2 + t * I)‖ = ‖riemannZeta (1 / 2 + |t| * I)‖ := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    rw [abs_of_nonpos ht, show (1 / 2 : ℂ) + ↑(-t) * I = conj (1 / 2 + t * I) by simp [map_ofNat],
      riemannZeta_conj, norm_conj]
  rw [he]
  have hQ' : 4.678 ≤ ‖(Q : ℂ) + t * I‖ :=
    hQ.trans (by simpa using re_le_norm ((Q : ℂ) + t * I))
  have h1 : ‖(Q : ℂ) + t * I‖ ∈ Set.Ici (1 : ℝ) := le_trans (by norm_num) hQ'
  rcases le_or_gt 2 |t| with ht | ht
  · have ht' : |t| < ‖(Q : ℂ) + t * I‖ := by
      simpa using (abs_im_lt_norm (z := (Q : ℂ) + t * I)).2 (by simp; linarith)
    exact lt_of_le_of_lt (h _ ht) (shift_strictMono (le_trans (by norm_num) ht) h1 ht')
  · have hs : ‖riemannZeta (1 / 2 + |t| * I)‖ ≤ 1.4605 := by
      rcases (abs_nonneg t).eq_or_lt with hz | hz
      · rw [← hz]; exact shift_zero small
      exact small _ hz ht.le
    exact lt_of_lt_of_le ((hs.trans_lt (by norm_num : (1.4605 : ℝ) < 1.46055295)).trans
      shift_lower) (shift_strictMono.monotoneOn (by norm_num) h1 hQ')

end PT
