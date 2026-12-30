/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import IEANTN.Nodes.RosserSchoenfeld1962MertensConstant.v1.Conclusions

/-!
# Examples for `RosserSchoenfeld1962MertensConstant.v1`
-/

namespace RosserSchoenfeld1962MertensConstant.v1.Examples

open Real
open RosserSchoenfeld1962Theorem5.v1 (primeReciprocalSum)

/-- At the first allowed cutoff `2M = 4`, the primes `2, 3` contribute `log 3 - 5/6`
to `γ - B`. The remaining terms have the same sign and total at most `1/12`. -/
example (hs : correction_summable) (ht : series_truncation_lower) :
    0.26527 < eulerMascheroniConstant - seriesConstant ∧
      eulerMascheroniConstant - seriesConstant < 0.34862 := by
  have hp : Finset.filter Nat.Prime (Finset.Iic 4) = {2, 3} := by decide
  have hprod : primeProduct 4 = 1 / 3 := by
    rw [primeProduct, hp, Finset.prod_pair (by decide)]
    norm_num
  have hsum : primeReciprocalSum 4 = 5 / 6 := by
    rw [primeReciprocalSum, Nat.floor_ofNat, hp, Finset.sum_pair (by decide)]
    norm_num
  have hlog : log (1 / 3) = -log 3 := by rw [one_div, log_inv]
  constructor
  · unfold correction_summable at hs
    have htail : ∀ n ∉ ({2, 3} : Finset ℕ), 0 ≤ -primeCorrection n := by
      intro n _
      unfold primeCorrection
      split_ifs with hn
      · have hpos : 0 < 1 - 1 / (n : ℝ) := by
          rw [sub_pos, one_div]
          exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hn.one_lt)
        linarith [log_le_sub_one_of_pos hpos]
      · simp
    have h := hs.neg.sum_le_tsum _ htail
    rw [tsum_neg, Finset.sum_pair (by decide)] at h
    have h23 : primeCorrection 2 + primeCorrection 3 = -log 3 + 5 / 6 := by
      norm_num [primeCorrection, Nat.prime_two, Nat.prime_three]
      have hmul : log (1 / 2) + log (2 / 3) = -log 3 := by
        rw [← log_mul (by norm_num) (by norm_num), ← hlog]; norm_num
      linarith
    unfold seriesConstant
    linarith [log_three_gt_d9]
  · have h := ht 2 le_rfl
    norm_num [hprod, hsum, hlog] at h
    linarith [log_three_lt_d9]

end RosserSchoenfeld1962MertensConstant.v1.Examples
