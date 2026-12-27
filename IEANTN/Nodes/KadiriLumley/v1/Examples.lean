/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.KadiriLumley.v1.Conclusions
import IEANTN.Vocabulary.PrimeGaps

/-!
# Examples for `KadiriLumley.v1`
-/

namespace KadiriLumley.v1.Examples

open IEANTN

/-- The `log x₀ = 59` and `60` rows of `table_2` are exactly the two conclusions stated alone. -/
example (h : table_2) : prime_in_interval_above_exp_59 ∧ prime_in_interval_above_exp_60 :=
  ⟨h.2 59 1946282821 (List.getElem_mem (l := table2ExpRows) (n := 16) (by decide)),
    h.2 60 1966196911 (List.getElem_mem (l := table2ExpRows) (n := 17) (by decide))⟩

/-- The opening row at its threshold puts a prime less than `110 855 840 903` below `4 · 10^18`. -/
example (h : table_2) :
    ∃ p : ℕ, p.Prime ∧ 3999999889144159097 < p ∧ p < 4 * 10 ^ 18 := by
  obtain ⟨p, hp, hl, hr⟩ := h.1 (4 * 10 ^ 18) le_rfl
  refine ⟨p, hp, ?_, ?_⟩
  · have : (3999999889144159097 : ℝ) < p := lt_of_le_of_lt (by norm_num) hl
    exact_mod_cast this
  · exact_mod_cast hr

/-- The last row, read forwards: every `x ≥ exp 150` has a prime in `(x, x + x/2442159713]`. -/
example (h : table_2) (x : ℝ) (hx : Real.exp 150 ≤ x) :
    HasPrimeInInterval x (x / 2442159713) := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  obtain ⟨p, hp, hl, hr⟩ := h.2 150 2442159714
    (List.getElem_mem (l := table2ExpRows) (n := 18) (by decide))
    (x * (2442159714 / 2442159713)) (by push_cast; nlinarith)
  refine ⟨p, hp, ?_, ?_⟩
  · have : x * (2442159714 / 2442159713) * (1 - 1 / ((2442159714 : ℕ) : ℝ)) = x := by
      push_cast; ring
    linarith
  · have : x * (2442159714 / 2442159713) = x + x / 2442159713 := by ring
    linarith

end KadiriLumley.v1.Examples
