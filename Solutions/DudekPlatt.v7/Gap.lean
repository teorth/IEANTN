/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant (AI-assisted)
-/
import Remainder

/-!
# Polynomial certificates for the gap

Write `L = log x`. After dividing by `x²`, the worst case for each side
is obtained by taking opposite signs in the two eighth coefficients.
Clear `L^16 * (L - 1)^8` and the top terms cancel: the coefficients at
orders 6, 7 and 8 are exactly 1, 14 and 145. The remaining polynomial
has degree 15. To certify a polynomial `P`, write `P = (L - 3157) * Q + R`
with `Q` and `R` coefficientwise nonnegative. Starting at `q₋₁ = 0`, use
`qᵢ = max(0, ⌈(qᵢ₋₁ - pᵢ)/3157⌉)` in increasing degree order.
The two identities below are checked exactly by `ring`.
-/

namespace Ramanujan

noncomputable def model (L C : ℝ) := (L ^ 3 + 14 * L ^ 2 + 145 * L + C) / L ^ 9

set_option maxHeartbeats 1500000 in
theorem lowerGap {L : ℝ} (h : 3157.9 ≤ L) :
    model L (-31631600000) ≤
      series (L - 1) (-10566617000) / L - series L (10515485000) ^ 2 := by
  have hl : 0 < L := by linarith
  have hm : 0 < L - 1 := by linarith
  have ht : 0 < L - 3157 := by linarith
  rw [← sub_nonneg]
  apply nonneg_of_mul_nonneg_left _ (show 0 < L ^ 16 * (L - 1) ^ 8 by positivity)
  calc
    _ = (L - 3157) *
          (33524244 * L ^ 14 + 307948308 * L ^ 12 + 4062384995 * L ^ 10 +
           11095641794771 * L ^ 9 + 35025452390399703 * L ^ 8 +
           980713081289160660 * L ^ 6 + 2451783007206003029 * L ^ 4 +
           980713264292565638 * L ^ 2 + 35025475066590118) +
        495208 * L ^ 15 + 757 * L ^ 14 + 422695564638 * L ^ 13 + 725 * L ^ 12 +
        1242725031269 * L ^ 11 + 2639 * L ^ 10 + 2586 * L ^ 9 + 1790 * L ^ 8 +
        883622373279783739260 * L ^ 7 + 1844 * L ^ 6 + 6189771073167261746251 * L ^ 5 +
        793 * L ^ 4 + 6191242670408944128762 * L ^ 3 + 766 * L ^ 2 +
        884568357664435009882 * L + 2526 := by
          unfold model series
          field_simp
          ring
    _ ≥ 0 := by positivity

set_option maxHeartbeats 1500000 in
theorem upperGap {L : ℝ} (h : 3157.9 ≤ L) :
    series (L - 1) (10566617000) / L - series L (-10515485000) ^ 2 ≤
      model L (31631600000) := by
  have hl : 0 < L := by linarith
  have hm : 0 < L - 1 := by linarith
  have ht : 0 < L - 3157 := by linarith
  rw [← sub_nonneg]
  apply nonneg_of_mul_nonneg_left _ (show 0 < L ^ 16 * (L - 1) ^ 8 by positivity)
  calc
    _ = (L - 3157) *
          (33524227 * L ^ 14 + 307948265 * L ^ 12 + 548119346 * L ^ 10 +
           1105086548 * L ^ 9 + 280203899335624239 * L ^ 7 +
           1961426898882097368 * L ^ 5 + 1961426731793465713 * L ^ 3 +
           280203805329141084 * L) +
        482321 * L ^ 15 + 2190 * L ^ 14 + 422695458789 * L ^ 13 + 236 * L ^ 12 +
        1246239224390 * L ^ 11 + 579 * L ^ 10 + 1794 * L ^ 9 +
        110295292474637676342 * L ^ 8 + 2603 * L ^ 7 + 3094151163443893444408 * L ^ 6 +
        1496 * L ^ 5 + 7738319089450381336047 * L ^ 4 + 1541 * L ^ 3 +
        3095831808795642177316 * L ^ 2 + 2188 * L + 110575424785225000000 := by
          unfold model series
          field_simp
          ring
    _ ≥ 0 := by positivity

end Ramanujan
