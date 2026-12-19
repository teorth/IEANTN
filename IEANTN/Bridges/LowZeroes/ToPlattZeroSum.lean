/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Nodes.LowZeroes.v1.Conclusions
import IEANTN.Nodes.PlattZeroSum.v1.Conclusions

/-!
# Bridge: `LowZeroes.v1` → `PlattZeroSum.v1`

`LowZeroes.v1.sum_inv_ordinates_below_2e4` brackets
`2 ∑_{0 < Im ρ ≤ 2 · 10⁴} m(ρ) / Im ρ` in `[10.319317, 10.319318]` (with `margin 0 = 1`), while
`PlattZeroSum.v1.inv_ordinate_sum_le` states the upper bound `≤ 10.3194` for the same sum.
Because `2 · 10⁴ = 20000` and `10.319318 ≤ 10.3194`, the tighter bracket implies the rounded
upper bound directly.

Recorded as a spare (non-designated) `bridged` justification on `PlattZeroSum.v1` so that
`PlattZeroSum.v1`'s literature justification stays designated while the connection to the tighter
`LowZeroes.v1` bracket is checked on every core build.
-/

namespace IEANTN.Bridges.LowZeroes

open IEANTN

/-- The tighter upper bound `10.319318` from `LowZeroes.v1` implies `PlattZeroSum.v1`'s
`10.3194` bound for `2 ∑_{0 < Im ρ ≤ 20000} m(ρ) / Im ρ`. -/
theorem bridge_lowzeroes_to_plattzerosum (h : LowZeroes.v1.sum_inv_ordinates_below_2e4) :
    PlattZeroSum.v1.inv_ordinate_sum_le := by
  have hup := h.2
  have h2e4 : (2 : ℝ) * 10 ^ (4 : ℕ) = 20000 := by norm_num
  have hval : margin 0 * (10.319318 : ℝ) ≤ (10.3194 : ℝ) := by
    simp only [margin, pow_zero, one_mul]
    norm_num
  unfold PlattZeroSum.v1.inv_ordinate_sum_le
  rw [← h2e4]
  exact hup.trans hval

end IEANTN.Bridges.LowZeroes
