/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.RosserSchoenfeld1962MertensLimit.v1.Conclusions

/-!
# Examples for `RosserSchoenfeld1962MertensLimit.v1`
-/

namespace RosserSchoenfeld1962MertensLimit.v1.Examples

open Filter Real
open scoped Topology
open RosserSchoenfeld1962Theorem5.v1 (primeReciprocalSum)
open RosserSchoenfeld1962MertensConstant.v1

/-- Strictness at `653/2500` lets the same constant survive passage from the limit
back to a lower bound on the prime sum, without an epsilon loss. -/
example (hp : reciprocal_limit) (hb : series_constant_gt) :
    ∀ᶠ x : ℝ in atTop, log (log x) + 0.2612 < primeReciprocalSum x := by
  have h : 0.2612 < seriesConstant := by unfold series_constant_gt at hb; linarith
  unfold reciprocal_limit at hp
  filter_upwards [hp.eventually_const_lt h] with x hx
  linarith

/-- Mertens' product theorem: subtracting the prime-reciprocal asymptotic from the
partial correction series cancels `B` and leaves `-γ` in the logarithm. -/
example (hp : reciprocal_limit) (hs : correction_summable) :
    Tendsto (fun x : ℝ => primeProduct ⌊x⌋₊ * log x) atTop
      (𝓝 (exp (-eulerMascheroniConstant))) := by
  unfold correction_summable at hs
  have hc : Tendsto (fun x : ℝ => ∑ n ∈ Finset.Iic ⌊x⌋₊, primeCorrection n) atTop
      (𝓝 (∑' n : ℕ, primeCorrection n)) :=
    hs.hasSum.comp (tendsto_finset_Iic_atTop_atTop.comp tendsto_nat_floor_atTop)
  have h := hc.sub hp
  rw [seriesConstant, sub_add_cancel_right] at h
  refine h.rexp.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hpos : ∀ p ∈ Finset.filter Nat.Prime (Finset.Iic ⌊x⌋₊), 0 < 1 - 1 / (p : ℝ) := by
    intro p hmem
    rw [sub_pos, one_div]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Finset.mem_filter.mp hmem).2.one_lt)
  have hsum : ∑ n ∈ Finset.Iic ⌊x⌋₊, primeCorrection n =
      log (primeProduct ⌊x⌋₊) + primeReciprocalSum x := by
    rw [primeProduct, log_prod (fun p hp => (hpos p hp).ne'), primeReciprocalSum,
      ← Finset.sum_add_distrib, Finset.sum_filter]
    rfl
  rw [hsum, sub_sub_eq_add_sub, add_right_comm, add_sub_cancel_right, exp_add,
    exp_log (log_pos hx), exp_log (show 0 < primeProduct ⌊x⌋₊ from Finset.prod_pos hpos)]

end RosserSchoenfeld1962MertensLimit.v1.Examples
