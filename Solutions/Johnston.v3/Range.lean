/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Johnston.v3.Conclusions
import Stieltjes
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Johnston.v3

open IEANTN Real Set

/-- The weak range passes to all intermediate points in the summation integral. -/
lemma weak_range {K T x t : ℝ} (hk : 0 ≤ K) (hw : Johnston.v1.withinWeakRange K T x)
    (ht : 10 ^ (19 : ℕ) ≤ t) (htx : t ≤ x) : Johnston.v1.withinWeakRange K T t := by
  have hl (u : ℝ) (hu : t ≤ u) : 3 ≤ log u := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 5) (show 2 ^ 5 ≤ u by linarith)
    rw [log_pow] at h
    norm_num at h
    linarith [log_two_gt_d9]
  have hd (u : ℝ) (hu : t ≤ u) := (hasDerivAt_id' u).div
    ((hasDerivAt_log (show u ≠ 0 by linarith)).pow 3) (by simp only [Pi.pow_apply]; have := hl u hu; positivity)
  have hm : MonotoneOn (fun u : ℝ ↦ u / log u ^ 3) (Ici t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici t)
    · exact fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt
    · exact fun u hu ↦ (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt
    intro u hu
    have hut : t ≤ u := interior_subset hu
    change 0 ≤ deriv ((fun z : ℝ ↦ z) / log ^ 3) u
    rw [(hd u hut).deriv]
    simp only [Pi.pow_apply]
    apply div_nonneg _ (sq_nonneg _)
    have hu0 : 0 < u := by linarith
    have h := mul_nonneg (sub_nonneg.mpr (hl u hut)) (sq_nonneg (log u))
    norm_num
    field_simp
    linarith
  exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (hm (Set.self_mem_Ici) htx htx)) hk).trans hw

end Johnston.v3
