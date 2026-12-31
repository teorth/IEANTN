/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.KadiriLumley.v3.Conclusions

/-! # Two endpoint cases of Table 2 -/

namespace KadiriLumley.v3.Examples
open Real

/-- Equality at the first threshold still gives a prime strictly below it. -/
example (h : table_2) : ∃ p : ℕ, Nat.Prime p ∧
    (4 * 10 ^ 18 : ℝ) * (1 - 1 / 36082898) < p ∧ (p : ℝ) < 4 * 10 ^ 18 :=
  h.1 _ le_rfl

/-- The last printed row also includes its threshold. -/
example (h : table_2) : ∃ p : ℕ, Nat.Prime p ∧
    exp 150 * (1 - 1 / 2442159714) < p ∧ (p : ℝ) < exp 150 := by
  simpa using h.2 150 2442159714 (by
    unfold v1.table2ExpRows v1.Table2Row
    decide) _ le_rfl

end KadiriLumley.v3.Examples
