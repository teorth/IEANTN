/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.MTY.v1.Conclusions
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The finite range of MTY's Theorem Main

Write `L = log t`. Switch from the classical region to the intermediate one as soon as
it is available, at `L = 1000`. This avoids a tight classical comparison at `8928`.
The classical region is an input here, not a proof of its disputed constant (issue #487).
-/

namespace MTY.v1.FiniteSplice

open Real

private noncomputable def D (L : ℝ) : ℝ :=
  55.241 * L ^ ((2 : ℝ) / 3) * (log L) ^ ((1 : ℝ) / 3)

/-- Compare widths multiplied by `L`, cubing to remove both fractional powers. -/
private lemma width_lt {L w : ℝ} (hL : 1 < L) (hw : 0 < w)
    (h : L / log L < (55.241 * w) ^ 3) : 1 / D L < w / L := by
  have hlog := log_pos hL
  have hp : 0 < L := by linarith
  have hd : 0 < D L := by unfold D; positivity
  rw [div_lt_div_iff₀ hd hp, one_mul]
  apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
  have h₂ : (L ^ ((2 : ℝ) / 3)) ^ 3 = L ^ 2 := by
    rw [← rpow_mul_natCast hp.le]; norm_num
  have h₁ : (log L ^ ((1 : ℝ) / 3)) ^ 3 = log L := by
    rw [← rpow_mul_natCast hlog.le]; norm_num
  calc
    L ^ 3 = L * L ^ 2 := by ring
    _ < ((55.241 * w) ^ 3 * log L) * L ^ 2 :=
      mul_lt_mul_of_pos_right ((div_lt_iff₀ hlog).mp h) (by positivity)
    _ = (w * D L) ^ 3 := by unfold D; simp only [mul_pow, h₂, h₁]; ring

/-- The tangent bound on `log (b / L)` gives monotonicity beyond `e`. -/
private lemma ratio_le {L b : ℝ} (hL : 0 < L) (hl : 1 ≤ log L) (hb : L ≤ b) :
    L / log L ≤ b / log b := by
  have hp : 0 < log L := by linarith
  have hb' := hL.trans_le hb
  rw [div_le_div_iff₀ hp (hp.trans_le (log_le_log hL hb))]
  have h := log_le_sub_one_of_pos (div_pos hb' hL)
  rw [log_div hb'.ne' hL.ne', le_sub_iff_add_le, le_div_iff₀ hL] at h
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hl)]

private lemma classical_width {L : ℝ} (hL : log 3 ≤ L) (hu : L ≤ 1000) :
    1 / D L < 1 / (5.558691 * L) := by
  have h₀ : 1.09 < L := by linarith [log_three_gt_d9]
  have hp : 1 < L := by linarith
  rw [← div_div]
  apply width_lt hp (by norm_num)
  by_cases h : 3 ≤ L
  · have hl : 1 ≤ log L := by linarith [log_le_log (by norm_num) h, log_three_gt_d9]
    refine (ratio_le (by linarith) hl hu).trans_lt ?_
    have hl' : 2 ≤ log 1000 := by
      have h10 := log_le_log (by norm_num : (0 : ℝ) < 10) (by norm_num : (10 : ℝ) ≤ 1000)
      rw [log_ten_eq] at h10
      linarith [log_two_gt_d9, log_five_gt_d9]
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl').trans_lt (by norm_num)
  · have hl : 0.05 ≤ log L := by
      have ht := log_le_sub_one_of_pos (inv_pos.mpr (show 0 < L by linarith))
      rw [log_inv, ← one_div] at ht
      have hi : 1 / L ≤ 0.95 := (div_le_iff₀ (by linarith : 0 < L)).mpr (by linarith)
      linarith
    refine (div_le_div_of_nonneg_left (by linarith : 0 ≤ L) (by norm_num) hl).trans_lt ?_
    exact (div_le_div_of_nonneg_right (not_le.mp h).le
      (by norm_num : (0 : ℝ) ≤ 0.05)).trans_lt (by norm_num)

/-- Certify lower bounds on the three endpoint logarithms by expanding `exp (11 - c)`
to third order. The final interval needs `c = 10.863`. -/
private lemma log_lower {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ 11 - c)
    (h : 2.718281829 ^ 11 ≤ b * (1 + (11 - c) + (11 - c) ^ 2 / 2 + (11 - c) ^ 3 / 6)) :
    c ≤ log b := by
  have h₁ : exp 11 ≤ 2.718281829 ^ 11 := by
    have he := pow_le_pow_left₀ (exp_pos 1).le
      (show exp 1 ≤ 2.718281829 by linarith [exp_one_lt_d9]) 11
    rw [← exp_nat_mul] at he
    norm_num at he ⊢
    exact he
  have h₂ := sum_le_exp_of_nonneg hc 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h₂
  apply (le_log_iff_exp_le hb).mpr
  rw [show exp c = exp 11 / exp (11 - c) by rw [← exp_sub]; ring_nf, div_le_iff₀ (exp_pos _)]
  exact h₁.trans (h.trans (mul_le_mul_of_nonneg_left h₂ hb.le))

private noncomputable def H (L : ℝ) : ℝ := 27 / 164 * L + 7.096

private noncomputable def W (L : ℝ) : ℝ := L / H L * (0.05035 - 0.0349 / H L)

/-- Both factors in the scaled intermediate width are increasing and positive. -/
private lemma width_le {a L : ℝ} (ha : 0 < a) (hl : a ≤ L) : W a ≤ W L := by
  have hL := ha.trans_le hl
  have hp : 0 < H a := by unfold H; positivity
  have hq : 0 < H L := by unfold H; positivity
  have hr : a / H a ≤ L / H L := by
    rw [div_le_div_iff₀ hp hq]; unfold H; nlinarith
  have hs : 0.0349 / H L ≤ 0.0349 / H a :=
    div_le_div_of_nonneg_left (by norm_num) hp (by unfold H; linarith)
  have ht : 0.0349 / H a ≤ 0.05035 := by
    rw [div_le_iff₀ hp]; unfold H; linarith
  exact mul_le_mul hr (sub_le_sub_left hs _) (sub_nonneg.mpr ht) (by positivity)

/-- Bound the two scaled widths at opposite ends of `[a,b]`. The rational `w`
separates them; strictness matters because the intermediate region is open. -/
private lemma interval {L a b c w : ℝ} (hL : 1000 ≤ L) (ha : 0 < a) (hl : a ≤ L)
    (hu : L ≤ b) (hc : 0 < c) (hlog : c ≤ log b) (hw : 0 < w)
    (hkv : b / c < (55.241 * w) ^ 3) (hint : w ≤ W a) :
    1 / D L < W L / L := by
  have hp : 0 < L := ha.trans_le hl
  have h₁ : 1 ≤ log L := by
    apply (le_log_iff_exp_le hp).mpr
    linarith [exp_one_lt_three]
  refine lt_of_lt_of_le (width_lt (by linarith) hw ?_)
    (div_le_div_of_nonneg_right (hint.trans (width_le ha hl)) hp.le)
  exact (ratio_le hp h₁ hu).trans_lt
    ((div_le_div_of_nonneg_left (hp.trans_le hu).le hc hlog).trans_lt hkv)

private lemma intermediate_width {L : ℝ} (hL : 1000 ≤ L) (hu : L ≤ 52238) :
    1 / D L < W L / L := by
  rcases le_total L 40000 with h | h
  · exact interval (a := 1000) (c := 10.5) (w := 0.29) hL (by norm_num) hL h
      (by norm_num) (log_lower (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num [W, H])
  rcases le_total L 52000 with h' | h'
  · exact interval (c := 10.85) (w := 0.3054) hL (by norm_num) h h'
      (by norm_num) (log_lower (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num [W, H])
  · exact interval (c := 10.863) (w := 0.3055515) hL (by norm_num) h' hu
      (by norm_num) (log_lower (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num [W, H])

/-- The finite part of Theorem Main, including both boundary heights. -/
theorem finite_range (hclass : classical_zero_free_region) (hint : intermediate_zero_free_region)
    (σ t : ℝ) (ht : 3 ≤ t) (hu : log t ≤ 52238)
    (hσ : 1 - 1 / (55.241 * (log t) ^ ((2 : ℝ) / 3) * (log (log t)) ^ ((1 : ℝ) / 3)) ≤ σ) :
    riemannZeta (σ + t * Complex.I) ≠ 0 := by
  change 1 - 1 / D (log t) ≤ σ at hσ
  rcases lt_or_ge (log t) 1000 with hl | hl
  · exact hclass σ t (by linarith)
      ((sub_le_sub_left (classical_width (log_le_log (by norm_num) ht) hl.le).le 1).trans hσ)
  · refine hint σ t ((le_log_iff_exp_le (by linarith : 0 < t)).mp hl) ?_
    have hp : 0 < log t := by linarith
    have hW : W (log t) / log t = 0.05035 / intermediateHeight t -
        0.0349 / intermediateHeight t ^ 2 := by
      change _ = 0.05035 / H (log t) - 0.0349 / H (log t) ^ 2
      have hh : 0 < H (log t) := by unfold H; positivity
      unfold W
      field_simp
    have h := intermediate_width hl hu
    rw [hW] at h
    linarith

end MTY.v1.FiniteSplice
