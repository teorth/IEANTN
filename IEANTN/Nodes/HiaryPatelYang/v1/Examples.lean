/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import IEANTN.Nodes.HiaryPatelYang.v1.Conclusions

/-!
# Examples for `HiaryPatelYang.v1`
-/

namespace HiaryPatelYang.v1.Examples

open Real

/-- On both segments `3 ≤ |t| ≤ e⁶`, the bound peaks at `0.618 · 6e < 10.08`.
Even Hiary’s original `0.63` would give `0.63 · 6e > 10.27` at the endpoint. -/
example (h : zeta_half_line_bound) (t : ℝ) (hlo : 3 ≤ |t|) (hhi : |t| ≤ exp 6) :
    ‖riemannZeta (1 / 2 + t * Complex.I)‖ < 10.08 := by
  have hsym : ‖riemannZeta (1 / 2 + t * Complex.I)‖ =
      ‖riemannZeta (1 / 2 + |t| * Complex.I)‖ := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, ← Complex.norm_conj, ← riemannZeta_conj]
      simp [map_ofNat]
  have hlog : 0 ≤ log |t| := log_nonneg (by linarith)
  calc
    _ = _ := hsym
    _ ≤ _ := h |t| hlo
    _ ≤ 0.618 * (exp 6) ^ ((1 : ℝ) / 6) * log (exp 6) := by gcongr
    _ < 10.08 := by
      rw [← exp_mul, log_exp, show (6 : ℝ) * (1 / 6) = 1 by norm_num]
      linarith [exp_one_lt_d9]

end HiaryPatelYang.v1.Examples
