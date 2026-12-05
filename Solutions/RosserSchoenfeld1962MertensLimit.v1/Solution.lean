/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import PNTMertens
import PrimePower
import IEANTN.Nodes.RosserSchoenfeld1962MertensLimit.v1.Conclusions
import IEANTN.Nodes.RosserSchoenfeld1962Theorem5Finite.v1.Conclusions

open Real Finset Filter
open scoped Topology
open RosserSchoenfeld1962MertensConstant.v1
open RosserSchoenfeld1962MertensLimit.v1
open RosserSchoenfeld1962Theorem5.v1 (primeReciprocalSum)

namespace RS1962Limit

lemma mangoldt_split (x : ℝ) :
    mangoldtReciprocalSum x = primeReciprocalSum x +
      ∑ n ∈ range (⌊x⌋₊ + 1), higherPowerTerm n := by
  have heq : mangoldtReciprocalSum x = ∑ n ∈ Iic ⌊x⌋₊,
      ArithmeticFunction.vonMangoldt n / ((n : ℝ) * log n) := by
    apply sum_subset (by intro n hn; exact mem_Iic.mpr (mem_Ioc.mp hn).2)
    intro n hn hnot
    have hn0 : n = 0 := by simp only [mem_Iic, mem_Ioc, not_and] at *; omega
    subst n
    simp
  rw [heq, primeReciprocalSum, sum_filter, Nat.range_succ_eq_Iic, ← sum_add_distrib]
  apply sum_congr rfl
  intro n hn
  by_cases hp : n.Prime
  · simp only [hp, ite_true, higherPowerTerm, add_zero,
      ArithmeticFunction.vonMangoldt_apply_prime hp]
    field_simp [hp.log_ne_zero]
  · simp [higherPowerTerm, hp]

lemma mangoldt_limit : von_mangoldt_limit := by
  have herr : Tendsto TernaryGoldbach.PNTMertens.E₂Λ atTop (𝓝 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp TernaryGoldbach.PNTMertens.E₂Λ.bound'
  have heq : (fun x : ℝ => mangoldtReciprocalSum x - log (log x)) =
      (fun x => eulerMascheroniConstant + TernaryGoldbach.PNTMertens.E₂Λ x) := by
    funext x
    rw [mangoldtReciprocalSum, TernaryGoldbach.PNTMertens.sum_mangoldt_div_log_eq]
    ring
  unfold von_mangoldt_limit
  rw [heq]
  simpa using tendsto_const_nhds.add herr

lemma reciprocal_limit_series : reciprocal_limit := by
  have htail := higherPowerTerm_summable.hasSum.tendsto_sum_nat.comp
    ((tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop (α := ℝ)))
  rw [higherPowerTerm_tsum] at htail
  have h := mangoldt_limit.sub htail
  unfold reciprocal_limit
  convert! h using 1
  · funext x
    simp only [Function.comp_apply, mangoldt_split]
    ring
  · simp [seriesConstant, sub_neg_eq_add]

end RS1962Limit

namespace RosserSchoenfeld1962MertensLimit.v1

theorem challenge_von_mangoldt_limit : von_mangoldt_limit := RS1962Limit.mangoldt_limit

theorem challenge_reciprocal_limit : reciprocal_limit := RS1962Limit.reciprocal_limit_series

theorem challenge_constant_identification : constant_identification := by
  intro B hB
  exact tendsto_nhds_unique hB RS1962Limit.reciprocal_limit_series

theorem challenge_finite_upper_for_limit_constant
    (rosserschoenfeld1962mertensconstant_v1_series_constant_gt :
      RosserSchoenfeld1962MertensConstant.v1.series_constant_gt)
    (rosserschoenfeld1962theorem5finite_v1_upper_bound_from_constant_lower :
      RosserSchoenfeld1962Theorem5Finite.v1.upper_bound_from_constant_lower) :
    finite_upper_for_limit_constant := by
  intro B hB
  have hgt : (653 : ℝ) / 2500 < B := by
    rw [challenge_constant_identification B hB]
    exact rosserschoenfeld1962mertensconstant_v1_series_constant_gt
  exact rosserschoenfeld1962theorem5finite_v1_upper_bound_from_constant_lower B hgt.le

end RosserSchoenfeld1962MertensLimit.v1
