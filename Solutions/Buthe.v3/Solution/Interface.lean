/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Mathlib

/-! # Cancellation kernel for Büthe's Lemma 3

The convention at zero is `W 0 = 0`, **not** the right limit. -/

noncomputable section
namespace ButheKernel

/-- Single compactly right-supported weight. -/
def w (t : ℝ) : ℝ := if t ≤ 1 then (1 - t)^3 * (1 - 5*t) / 4 else 0

def dw (t : ℝ) : ℝ := if t ≤ 1 then -2 + 9*t - 12*t^2 + 5*t^3 else 0

def W (s : ℝ) : ℝ := ∑ i ∈ Finset.range ⌊1 / s⌋₊, w ((i + 1 : ℝ) * s)

def P (s : ℝ) : ℝ := ∑ i ∈ Finset.range ⌊1 / s⌋₊,
  (i + 1 : ℝ) * dw ((i + 1 : ℝ) * s)

def K (s : ℝ) : ℝ := P s + 3 * P (4 * s)

/-- Cubic on the cell `[1/(n+1), 1/n]`. -/
def cubic (n s : ℝ) : ℝ := s^3 * n * (n+1) * (n-1) / 6 +
  n * (n+1) * ((3/2) * s * (1-n*s)^2 - (1-n*s)^3)

end ButheKernel

/-!
### Public API (import `Solution.Kernel`)

All statements in `ButheKernel`, real arguments except `n : ℕ`.

* `P_cell n (hn : 1 ≤ n) (ha : 1 / ((n : ℝ) + 1) ≤ s) (hb : s ≤ 1 / (n : ℝ)) :
    P s = cubic n s`
* `P_formula (hs : 0 < s)` gives the `n + r = 1/s` form with
    `n = ⌊1/s⌋₊`, `r = 1/s - n`.
* `P_nonneg s : 0 ≤ P s`, `P_le s : P s ≤ 0.18`,
  `P_lower (hs : 0 < s) (ht : s ≤ 1/6) : 0.14 ≤ P s`,
  `P_eq_zero (hs : 1 ≤ s) : P s = 0`.
* `K_nonneg s : 0 ≤ K s`, `K_le s : K s ≤ 0.72`, `sK_le s : s * K s ≤ 0.105`.
* `hasDerivAt_W (hs : 0 < s) : HasDerivAt W (P s) s`,
  `continuousAt_P (hs : 0 < s) : ContinuousAt P s`.
* `P_integrable : IntervalIntegrable P MeasureTheory.volume 0 1`, likewise `K_integrable`.
* `integral_P : (∫ s in (0 : ℝ)..1, P s) = 1/8`,
  `integral_K : (∫ s in (0 : ℝ)..1, K s) = 7/32`.
* `sqrt_moment : 0.073 ≤ ∫ s in (0 : ℝ)..1, P s * Real.sqrt s`,
  `K_sqrt_moment : 0.100375 ≤ ∫ s in (0 : ℝ)..1, K s * Real.sqrt s`.
* `K_moment_le (hp : 0 ≤ p) :
    (∫ s in (0 : ℝ)..1, K s * s ^ p) ≤ (1/8) * (1 + (3/4) / 4^p)`.
-/

/-!
`Solution.Kernel` also exports `integral_P_tail_eq (ha : 0 < a) (ha' : a ≤ 1)`
giving `∫ s in a..1, P s = -W a`, `tendsto_W_right` giving `W(0+) = -1/8`,
and `integral_K_mul` for arbitrary test functions with integrable products.

-/
