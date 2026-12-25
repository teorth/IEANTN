/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.Erdos392.v1.Conclusions

/-!
# Examples for `Erdos392.v1`
-/

namespace Erdos392.v1.Examples

open Filter Nat

/-- Both estimates hold for a single choice of factors once `n` is large enough. -/
example (upper : factors_le_n_sq) (lower : factors_le_n_sq_lower) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (t : ℕ) (a : Fin t → ℕ),
      (∏ i, a i = n !) ∧ (∀ i, a i ≤ n ^ 2) ∧
        (t : ℝ) ∈ Set.Icc ((n : ℝ) / 2 - n / (2 * Real.log n))
          (n / 2 - n / (2 * Real.log n) + ε * n / Real.log n) := by
  filter_upwards [upper ε hε, eventually_ge_atTop (2 : ℕ)] with n hn hn₂
  obtain ⟨t, a, hprod, ha, ht⟩ := hn
  exact ⟨t, a, hprod, ha, lower n hn₂ t a hprod ha, ht⟩

end Erdos392.v1.Examples
