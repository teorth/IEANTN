/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bassem Abi-Farah
-/
import Partial

/-!
# Certified bounds on `∑_{n ≤ 2000} log² n / n²`

Reuses `Partial.facData` (the checked factorisation of every `n ≤ 2000`) and the prime-log
brackets: for each `n`, `loNum/10¹⁰ ≤ log n ≤ hiNum/10¹⁰` with `0 ≤ loNum`, so
`log² n` lies between the squares. The kernel checks `0 ≤ loNum` for every entry and compares the
two rational sums with the numerals printed by `scripts/gen_partial2.py`.
-/

namespace ZetaLogDerivValues.v1.Partial2

open ZetaLogDerivValues.v1.LogTable ZetaLogDerivValues.v1.Partial

set_option maxRecDepth 100000

/-- Lower rational term `loNum² / (10^20 n²)`. -/
def lo2Q (e : Nat × List (Nat × Nat)) : ℚ := (loNum e.2 : ℚ) ^ 2 / (10 ^ 20 * (e.1 : ℚ) ^ 2)

/-- Upper rational term `hiNum² / (10^20 n²)`. -/
def hi2Q (e : Nat × List (Nat × Nat)) : ℚ := (hiNum e.2 : ℚ) ^ 2 / (10 ^ 20 * (e.1 : ℚ) ^ 2)

lemma facData_lo_nonneg : facData.all (fun e => decide (0 ≤ loNum e.2)) = true := by
  decide +kernel

/-- A checked entry with `0 ≤ loNum` brackets `log² n / n²`. -/
lemma term_bounds2 (e : Nat × List (Nat × Nat)) (h : okEntry e = true) (h0 : 0 ≤ loNum e.2) :
    ((lo2Q e : ℚ) : ℝ) ≤ Real.log e.1 ^ 2 / (e.1 : ℝ) ^ 2 ∧
    Real.log e.1 ^ 2 / (e.1 : ℝ) ^ 2 ≤ ((hi2Q e : ℚ) : ℝ) := by
  simp only [okEntry, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true,
    List.isEmpty_iff, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨hn, hall⟩ := h
  have hall' : ∀ pk ∈ e.2, (List.lookup pk.1 tableLo).isSome = true ∧ pk.1 ≠ 0 ∧ pk.1 ≤ 2000 :=
    fun pk hpk => by have := hall pk hpk; tauto
  have hb := log_prod_bounds e.2 hall'
  have hsq : (0 : ℝ) ≤ (e.1 : ℝ) ^ 2 := by positivity
  rcases hn with ⟨h0', hnil⟩ | hprod
  · simp [lo2Q, hi2Q, h0', hnil, loNum, hiNum]
  · rw [hprod] at hb
    have hl0 : (0 : ℝ) ≤ (loNum e.2 : ℝ) / 10000000000 := by
      have : (0 : ℝ) ≤ (loNum e.2 : ℝ) := by exact_mod_cast h0
      positivity
    have s1 : ((loNum e.2 : ℝ) / 10000000000) ^ 2 ≤ Real.log e.1 ^ 2 :=
      pow_le_pow_left₀ hl0 hb.1 2
    have s2 : Real.log e.1 ^ 2 ≤ ((hiNum e.2 : ℝ) / 10000000000) ^ 2 :=
      pow_le_pow_left₀ (hl0.trans hb.1) hb.2 2
    simp only [lo2Q, hi2Q]
    push_cast
    constructor
    · rw [show (loNum e.2 : ℝ) ^ 2 / (10 ^ 20 * (e.1 : ℝ) ^ 2) =
          ((loNum e.2 : ℝ) / 10000000000) ^ 2 / (e.1 : ℝ) ^ 2 by ring]
      exact div_le_div_of_nonneg_right s1 hsq
    · rw [show (hiNum e.2 : ℝ) ^ 2 / (10 ^ 20 * (e.1 : ℝ) ^ 2) =
          ((hiNum e.2 : ℝ) / 10000000000) ^ 2 / (e.1 : ℝ) ^ 2 by ring]
      exact div_le_div_of_nonneg_right s2 hsq

lemma lo2Sum_ge : (1951799692897 : ℚ) / 10 ^ 12 ≤ (facData.map lo2Q).sum := by decide +kernel

lemma hi2Sum_le : (facData.map hi2Q).sum ≤ (1951799693859 : ℚ) / 10 ^ 12 := by decide +kernel

lemma sum_eq_list2 :
    ∑ n ∈ Finset.range 2001, Real.log n ^ 2 / (n : ℝ) ^ 2 =
      (facData.map (fun e => Real.log e.1 ^ 2 / (e.1 : ℝ) ^ 2)).sum := by
  rw [show (fun e : Nat × List (Nat × Nat) => Real.log e.1 ^ 2 / (e.1 : ℝ) ^ 2) =
      (fun n : ℕ => Real.log n ^ 2 / (n : ℝ) ^ 2) ∘ Prod.fst from rfl, ← List.map_map, facData_fst]
  rfl

/-- The certified bracket of the partial sum. -/
theorem partial2_bounds :
    (1951799692897 : ℝ) / 10 ^ 12 ≤ ∑ n ∈ Finset.range 2001, Real.log n ^ 2 / (n : ℝ) ^ 2 ∧
    ∑ n ∈ Finset.range 2001, Real.log n ^ 2 / (n : ℝ) ^ 2 ≤ (1951799693859 : ℝ) / 10 ^ 12 := by
  have hall := List.all_eq_true.mp facData_ok
  have hnn := List.all_eq_true.mp facData_lo_nonneg
  have tb : ∀ e ∈ facData, _ := fun e he =>
    term_bounds2 e (hall e he) (by simpa using hnn e he)
  rw [sum_eq_list2]
  constructor
  · calc (1951799692897 : ℝ) / 10 ^ 12 = ((1951799692897 : ℚ) / 10 ^ 12 : ℚ) := by
          push_cast; ring
      _ ≤ ((facData.map lo2Q).sum : ℚ) := by exact_mod_cast lo2Sum_ge
      _ = (facData.map (fun e => ((lo2Q e : ℚ) : ℝ))).sum := by
          rw [Rat.cast_list_sum, List.map_map]; rfl
      _ ≤ _ := List.sum_le_sum (fun e he => (tb e he).1)
  · calc _ ≤ (facData.map (fun e => ((hi2Q e : ℚ) : ℝ))).sum :=
          List.sum_le_sum (fun e he => (tb e he).2)
      _ = ((facData.map hi2Q).sum : ℚ) := by rw [Rat.cast_list_sum, List.map_map]; rfl
      _ ≤ (((1951799693859 : ℚ) / 10 ^ 12 : ℚ)) := by exact_mod_cast hi2Sum_le
      _ = (1951799693859 : ℝ) / 10 ^ 12 := by push_cast; ring

end ZetaLogDerivValues.v1.Partial2
