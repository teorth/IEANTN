/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Solution.Layers
import Solution.Transfer
import IEANTN.Nodes.FKSTransfer.v1.Conclusions

/-!
# Assemble the two strips and the truncation error

For `β > 0.99` restore the factor `exp (-2L)` and remove the cap at one using
`region`. The other strip (doubled) and the truncation error together cost
at most `3 exp (-2L)`, absorbed by rounding `2 · 39.999` up to `80`.
-/

noncomputable section
namespace FKSTransfer.v1.Saddle
open Real Finset IEANTN FKSInputs.v1

lemma near {L : ℝ} (hl : 180 ≤ L)
    (hs : ZetaZeroes.v1.zeroes_off_axis_in_strip) (hd : density_bound) :
    NearEstimate L 39.999 := by
  intro S hS hr
  apply le_trans _ (mul_le_mul_of_nonneg_left (total hl hs hd hS hr) (exp_pos _).le)
  unfold mass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz ↦ le_of_eq ?_
  have hi := (hS z hz).2.1
  have hs' := (region (by linarith : 0 < L) (by norm_num : (1 : ℝ) ≤ 1) hi (hS z hz).2.2.2).1
  rw [min_eq_left (exp_le_one_iff.mpr hs')]
  exact restore L (hS z hz).1.2.1.1

theorem transfer (hp : perron) (hd : density_bound)
    (hm : MT.v1.zero_free_region_sharpened)
    (hs : ZetaZeroes.v1.zeroes_off_axis_in_strip) (h0 : LowZeroes.v1.no_zeroes_below_first_ordinate)
    (hn : ZeroCountOpen.v1.rvm_error_bound_open) :
    HasClassicalBound Eψ 80 (3 / 2) 2 5.5666305 (exp 200000) := by
  intro x hx
  have h := (le_log_iff_exp_le ((exp_pos _).trans_le hx)).mpr hx
  have hsqrt : √(200000 / 5.5666305) ≤ √(log x / 5.5666305) := by gcongr
  have hL : 180 ≤ √(log x / 5.5666305) :=
    le_trans (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) hsqrt
  apply transfer_of_near hp hm hs h0 hn hx rfl hL (near hL hs hd)
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 180) hL 3]

/-- The cited row: weaken `80` to `121.0360`. -/
theorem row (hp : perron) (hd : density_bound)
    (hm : MT.v1.zero_free_region_sharpened)
    (hs : ZetaZeroes.v1.zeroes_off_axis_in_strip) (h0 : LowZeroes.v1.no_zeroes_below_first_ordinate)
    (hn : ZeroCountOpen.v1.rvm_error_bound_open) :
    FKSTransfer.v1.psi_classical_above_e200000 := by
  intro x hx
  have hl : 0 ≤ log x := log_nonneg ((one_le_exp (by norm_num : (0 : ℝ) ≤ 200000)).trans hx)
  simp only [margin, pow_zero, one_mul]
  apply (transfer hp hd hm hs h0 hn x hx).trans
  unfold admissibleBound
  gcongr
  norm_num

end FKSTransfer.v1.Saddle
