/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Solution.Interface

/-! # Polynomial estimates for the cancellation kernel

For the upper bound, expand the gap in powers of `n - 1` and complete squares in
each cubic coefficient. For the lower bound, first use `r³ ≤ r²` and then `n ≥ 6`.
-/

namespace ButheKernel

theorem poly_upper {n r : ℝ} (hn : 1 ≤ n) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    n * (n + 1) * (n - 1 + 9 * r^2 - 6 * r^3) ≤ 6 * 0.18 * (n + r)^3 := by
  have hn' := sub_nonneg.mpr hn
  have hr₁ := sub_nonneg.mpr hr'
  rw [← sub_nonneg]
  calc
    0 ≤ (2 * (n - 1)^3 +
        (n - 1)^2 * (21 + 27 * (1 - r) + 75 * r * (4 * r - 3)^2) / 8 +
        (n - 1) * (263 + 405 * (1 - r) + (18 + 225 * r) * (10 * r - 7)^2) / 50 +
        (1242 + 1080 * (1 - r) + (117 + 1635 * r) * (5 * r - 3)^2) / 125) / 25 := by
      positivity
    _ = _ := by ring

theorem poly_lower {n r : ℝ} (hn : 6 ≤ n) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    6 * 0.14 * (n + r)^3 ≤ n * (n + 1) * (n - 1 + 9 * r^2 - 6 * r^3) := by
  have hn' := sub_nonneg.mpr hn
  have hn₀ : 0 ≤ n := by linarith
  have hr₁ := sub_nonneg.mpr hr'
  rw [← sub_nonneg]
  calc
    0 ≤ (n * ((4 * n + 8) * (n - 6) + 23) +
        n^2 * ((8 * r - 4)^2 + r + 11 * r^2) +
        r^2 * (12 * (n - 6) + 51 + (150 * n * (n + 1) + 21) * (1 - r))) / 25 := by
      positivity
    _ = _ := by ring

-- For both quartics, subtract a multiple of `t * (1 + 15 * (1 - t)) * (3 * t - 2)^2`
-- with `t = 4 * s` or `t = s`, then complete the square in the remaining quadratic.
theorem sk_mid {s : ℝ} (h : 1 / 8 ≤ s) (h' : s ≤ 1 / 4) :
    s * (0.18 + 3 * cubic 1 (4 * s)) ≤ 0.105 := by
  have hs : 0 ≤ s := by linarith
  have hs' : 0 ≤ 1 - 4 * s := by linarith
  rw [← sub_nonneg]
  calc
    0 ≤ (2639 + (3600 * s - 581)^2 +
        90000 * (4 * s) * (1 + 15 * (1 - 4 * s)) * (12 * s - 2)^2) / 3240000 := by
      positivity
    _ = _ := by unfold cubic; ring

theorem sk_high {s : ℝ} (h : 1 / 2 ≤ s) (h' : s ≤ 1) :
    s * cubic 1 s ≤ 0.105 := by
  have hs : 0 ≤ s := by linarith
  have hs' := sub_nonneg.mpr h'
  rw [← sub_nonneg]
  calc
    0 ≤ (103 + 200 * (9 * s - 5)^2 +
        1800 * s * (1 + 15 * (1 - s)) * (3 * s - 2)^2) / 48600 := by
      positivity
    _ = _ := by unfold cubic; ring

end ButheKernel
