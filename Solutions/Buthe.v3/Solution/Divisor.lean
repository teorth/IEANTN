/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Solution.Weight

open Finset
open scoped ArithmeticFunction

namespace Cancel

private theorem W_eq_sum_multiples {z : ℝ} (hz : 0 < z) {d : ℕ} (hd : 0 < d) :
    W (d / z) = ∑ n ∈ (Icc 1 ⌊z⌋₊).filter (d ∣ ·), w (n / z) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [W, ite_eq_right (div_pos hd' hz).ne', one_div, inv_div]
  have hbound (k : ℕ) : k ≤ ⌊z / d⌋₊ ↔ k * d ≤ ⌊z⌋₊ := by
    rw [Nat.le_floor_iff (div_pos hz hd').le, le_div_iff₀ hd', Nat.le_floor_iff hz.le,
      Nat.cast_mul]
  refine sum_bij (fun k _ => k * d) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk, hkz⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hk hd, (hbound k).mp hkz⟩, dvd_mul_left d k⟩
  · intro k _ l _ h
    exact Nat.mul_right_cancel hd h
  · intro n hn
    obtain ⟨hn, hdn⟩ := mem_filter.mp hn
    obtain ⟨hn, hnz⟩ := mem_Icc.mp hn
    refine ⟨n / d, mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn hdn) hd, ?_⟩,
      Nat.div_mul_cancel hdn⟩
    rwa [hbound, Nat.div_mul_cancel hdn]
  · intro k _
    simp only [Nat.cast_mul, mul_div_assoc]

theorem divisor_sum {z : ℝ} (hz : 1 ≤ z) :
    (∑ d ∈ Finset.Icc 1 ⌊z⌋₊, Λ d * W (d / z)) =
      ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, w (n / z) * Real.log n := by
  calc
    _ = ∑ d ∈ Icc 1 ⌊z⌋₊, ∑ n ∈ Icc 1 ⌊z⌋₊, if d ∣ n then w (n / z) * Λ d else 0 := by
      refine sum_congr rfl fun d hd => ?_
      rw [W_eq_sum_multiples (lt_of_lt_of_le zero_lt_one hz) (mem_Icc.mp hd).1,
        mul_comm, sum_mul, sum_filter]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨hn, hnz⟩ := mem_Icc.mp hn
      have hdiv : (Icc 1 ⌊z⌋₊).filter (· ∣ n) = n.divisors := by
        ext d
        refine ⟨fun h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2, Nat.ne_of_gt hn⟩, ?_⟩
        intro h
        have hd := Nat.dvd_of_mem_divisors h
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,
          (Nat.le_of_dvd hn hd).trans hnz⟩, hd⟩
      rw [← sum_filter, hdiv, ← mul_sum, ArithmeticFunction.vonMangoldt_sum]

end Cancel
