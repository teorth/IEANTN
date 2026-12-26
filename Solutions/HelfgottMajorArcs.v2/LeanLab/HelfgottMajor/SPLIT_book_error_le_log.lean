module

public import LeanLab.HelfgottMajor.ZeroCount1623

/-!
The comparison between the count error and the density logarithm.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor
open Real

/-- LEAF. Class EASY. Helfgott Part I page 86 display 3.95 and Part IV
page 431 display 16.21. Above height one hundred the density logarithm
is at least 2.7 and the count error is at most 1.52 times that logarithm. -/
theorem book_error_le_log {q : ℕ} [NeZero q] {T : ℝ} (hT : 100 ≤ T) :
    2.7 ≤ log ((q : ℝ) * T / (2 * π)) ∧
    ZeroCount1623.bookError q T ≤ 1.52 * log ((q : ℝ) * T / (2 * π)) := by
  have hT0 : 0 < T := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hqT : T ≤ (q : ℝ) * T := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hq hT0.le
  let L := log ((q : ℝ) * T / (2 * π))
  have hL : 2.7 ≤ L := by
    have h15 : (15 : ℝ) ≤ (q : ℝ) * T / (2 * π) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [pi_lt_d4]
    have h16 : log (16 : ℝ) = 4 * log 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, log_pow]
      norm_num
    have hlo : log (16 : ℝ) - log 15 ≤ 1 / 15 := by
      rw [← log_div (by norm_num) (by norm_num)]
      exact (log_le_sub_one_of_pos (by norm_num)).trans_eq (by norm_num)
    exact (show (2.7 : ℝ) ≤ log 15 by linarith [log_two_gt_d9]).trans
      (log_le_log (by norm_num) h15)
  have hlogπ : log (2 * π) ≤ 2 := by
    have he2 : 7 ≤ exp (2 : ℝ) := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
      nlinarith [exp_one_gt_d9, sq_nonneg (exp 1 - 2.7)]
    rw [log_le_iff_le_exp (by positivity)]
    linarith [pi_lt_d4]
  have hlo : log ((q : ℝ) * T) = L + log (2 * π) := by
    change _ = log ((q : ℝ) * T / (2 * π)) + _
    rw [log_div (hT0.trans_le hqT).ne' (by positivity)]
    ring
  refine ⟨hL, ?_⟩
  unfold ZeroCount1623.bookError
  change 0.15 * log ((q : ℝ) * T) + 3.389 ≤ 1.52 * L
  rw [hlo]
  linarith

end LeanLab.HelfgottMajor
