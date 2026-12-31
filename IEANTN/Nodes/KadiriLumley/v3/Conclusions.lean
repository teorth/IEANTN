/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.KadiriLumley.v1.Conclusions

/-!
# Kadiri and Lumley, Theorem 1.1 for all of Table 2

This pipeline uses the four inputs of `KadiriLumley.v2` for the entire table.
The exponential rows are the data of `KadiriLumley.v1`, not a fresh transcription.
-/

namespace KadiriLumley.v3
open Real KadiriLumley.v1

/-- The closed thresholds from the Table 2 caption, with both ends of the prime
interval open. The first row has threshold `4 · 10^18`, the other nineteen `exp n`. -/
def table_2 : Prop :=
  (∀ x : ℝ, 4 * 10 ^ 18 ≤ x →
    ∃ p : ℕ, Nat.Prime p ∧ x * (1 - 1 / 36082898) < p ∧ (p : ℝ) < x) ∧
  ∀ n Δ, (n, Δ) ∈ table2ExpRows → ∀ x : ℝ, exp (n : ℝ) ≤ x →
    ∃ p : ℕ, Nat.Prime p ∧ x * (1 - 1 / (Δ : ℕ)) < p ∧ (p : ℝ) < x

end KadiriLumley.v3
