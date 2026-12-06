/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenzhuo Zhao
-/
import IEANTN.Nodes.Hiary2016.v1.Conclusions
import Hiary.ZetaRange1
import Hiary.ZetaRange2
import Hiary.ZetaRange3

/-!
# Solution: `Hiary2016.v1`

Proves `Hiary2016.v1.zeta_half_line_bound`:
`∀ t : ℝ, 3 ≤ t → ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤ 0.77 * t ^ ((1 : ℝ) / 6) * Real.log t`

by combining:
- `Hiary.zeta_bound_range1` on `3 ≤ t ≤ 115` (order-6 Euler–Maclaurin and Gaussian max-modulus),
- `Hiary.zeta_bound_range2` on `115 ≤ t ≤ 10^9` (smooth-cutoff approximate functional equation),
- `Hiary.zeta_bound_range3` on `t ≥ 10^9` (AFE with Weyl A-process and Cheng–Graham bounds).
-/

theorem Hiary2016.v1.challenge_zeta_half_line_bound : Hiary2016.v1.zeta_half_line_bound := by
  intro t ht
  rcases le_total t 115 with h1 | h1
  · exact Hiary.zeta_bound_range1 ht h1
  · rcases le_total t ((10 : ℝ) ^ 9) with h2 | h2
    · exact Hiary.zeta_bound_range2 h1 h2
    · exact Hiary.zeta_bound_range3 h2
