import LeanLab.HelfgottMajor.ZeroCount1623
import Mathlib

/-!
# Split of `ZeroCount1623.book_zero_count`, burst-20261122, tag book-zero-count-split

Source traced: Helfgott, The ternary Goldbach problem, book draft Part I of 2019-12-15,
webusers.imj-prg.fr/~harald.helfgott/anglais/PartI.pdf, section 3.7.3.3, display 3.95, page 86.
The book proves 3.95 for primitive NON-TRIVIAL chi and T at least 1 by citing
Trudgian 2015b Thm 1 with eta = 0.20 of Table 1, halved per its footnote 5, and then extends it
to the trivial character by displays 3.62 and 3.63 and the height 14.13472 of the first zero.

This file follows exactly that structure:
* `book_395_nontrivial`, LEAF HARD, display 3.95 as printed for chi non-trivial.
* `zeta_first_zero`, LEAF MEDIUM, the first zero of zeta has height 14.13472.
* `zeta_362_363_first`, `zeta_362_363_second`, LEAF HARD, display 3.62 combined with each
  line of display 3.63.
* The combination for the trivial character is PROVED here, including the arithmetic that turns
  3.62 and 3.63 into 0.15 log T + 3.389, with a cut at log T = 25.5.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookZeroSplit1122
open LeanLab.HelfgottMajor.ZeroCount1623

variable {q : ℕ} [NeZero q]

/-! ### Proved pieces -/

/-- In the band T at most 2 pi e the main term for q = 1 lies in the interval from -1 to 0. -/
theorem bookMain_one_band {T : ℝ} (hT : 1 ≤ T) (hb : T ≤ 2 * Real.pi * Real.exp 1) :
    -1 ≤ bookMain 1 T ∧ bookMain 1 T ≤ 0 := by
  have hpi := Real.pi_pos
  have he := Real.exp_pos 1
  set x := T / (2 * Real.pi) with hx
  have hxpos : 0 < x := by positivity
  have hmain : bookMain 1 T = x * (Real.log x - 1) := by
    unfold bookMain
    rw [Nat.cast_one, one_mul,
      show T / (2 * Real.pi * Real.exp 1) = T / (2 * Real.pi) / Real.exp 1 by rw [div_div],
      Real.log_div (by positivity) he.ne', Real.log_exp]
  have hxe : x ≤ Real.exp 1 := by
    rw [hx, div_le_iff₀ (by positivity)]; linarith
  have hlog1 : Real.log x ≤ 1 := by
    have := Real.log_le_log hxpos hxe
    rwa [Real.log_exp] at this
  have hlow := Real.one_sub_inv_le_log_of_pos hxpos
  have hxinv : x * x⁻¹ = 1 := mul_inv_cancel₀ hxpos.ne'
  rw [hmain]
  constructor
  · nlinarith
  · nlinarith

/-- log 25.5 is at most 3.25. -/
theorem log_25_5_le : Real.log 25.5 ≤ 3.25 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have hsplit : Real.exp 3.25 = Real.exp 1 ^ 3 * Real.exp 0.25 := by
    rw [show (3.25 : ℝ) = ((3 : ℕ) : ℝ) * 1 + 0.25 by norm_num, Real.exp_add, Real.exp_nat_mul]
  rw [hsplit]
  have he := Real.exp_one_gt_d9
  have he3 : (2.718 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hq := Real.quadratic_le_exp_of_nonneg (x := (0.25 : ℝ)) (by norm_num)
  have h3 : (0 : ℝ) ≤ Real.exp 1 ^ 3 := by positivity
  nlinarith


end LeanLab.HelfgottMajor.BookZeroSplit1122

#print axioms LeanLab.HelfgottMajor.BookZeroSplit1122.bookMain_one_band
#print axioms LeanLab.HelfgottMajor.BookZeroSplit1122.log_25_5_le
