/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import Sieve
import SieveShard1
import SieveShard2
import SieveShard3
import SieveShard4
import SieveShard5
import SieveShard6
import SieveShard7
import SieveShard8

/-!
# Small-range verification on `[2, 100000]` and certified `-A(100000)` bound

Chains the eight kernel-checked shards `SieveShard1..8` to establish:
1. `small_range_bound`: `IEANTN.li x - IEANTN.primeCounting x ≤ targetRHS x` for all `x ∈ [2, 100000]`.
2. `neg_A_100000_le`: `IEANTN.li 100000 - IEANTN.primeCounting 100000 - (100000 - Chebyshev.theta 100000) / Real.log 100000 ≤ 109 / 10`.
-/

namespace ButheNumericsPiSol

open Real

private lemma base_pi_two : (1 : ℕ) = Nat.primeCounting 2 := by decide

private lemma base_theta_two :
    Chebyshev.theta (2 : ℝ) ≤ (6931472 : ℝ) / (LOG_SCALE : ℝ) := by
  have hth : Chebyshev.theta (2 : ℝ) = Real.log 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, theta_nat_eq_sum_Ico 2]
    have hset : (Finset.Ico 0 3).filter Nat.Prime = {2} := by decide
    rw [hset, Finset.sum_singleton]
  rw [hth]
  have := Real.log_two_lt_d9
  norm_num [LOG_SCALE] at *
  linarith

private lemma base_li_two :
    IEANTN.li (2 : ℝ) ≤ (11200 : ℝ) / (LI_SCALE : ℝ) := by
  have h := li_two_le
  norm_num [LI_SCALE] at *
  linarith

/-- Combined soundness across all 8 shards covering `[2, 100000]`. -/
theorem small_range_summary :
    9592 = Nat.primeCounting 100000 ∧
    Chebyshev.theta (100000 : ℝ) ≤ (996853960917 : ℝ) / (LOG_SCALE : ℝ) ∧
    IEANTN.li (100000 : ℝ) ≤ (96302216 : ℝ) / (LI_SCALE : ℝ) ∧
    (∀ x : ℝ, 2 ≤ x → x ≤ 100000 →
      IEANTN.li x - IEANTN.primeCounting x ≤ targetRHS x) := by
  have h1 := checkSteps_sound shard1_check (by norm_num) (by norm_num)
    base_pi_two (by simpa using base_theta_two) (by simpa using base_li_two)
  have h2 := checkSteps_sound shard2_check (by norm_num) (by norm_num)
    h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1
  have h3 := checkSteps_sound shard3_check (by norm_num) (by norm_num)
    h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2.1
  have h4 := checkSteps_sound shard4_check (by norm_num) (by norm_num)
    h3.2.2.1 h3.2.2.2.1 h3.2.2.2.2.1
  have h5 := checkSteps_sound shard5_check (by norm_num) (by norm_num)
    h4.2.2.1 h4.2.2.2.1 h4.2.2.2.2.1
  have h6 := checkSteps_sound shard6_check (by norm_num) (by norm_num)
    h5.2.2.1 h5.2.2.2.1 h5.2.2.2.2.1
  have h7 := checkSteps_sound shard7_check (by norm_num) (by norm_num)
    h6.2.2.1 h6.2.2.2.1 h6.2.2.2.2.1
  have h8 := checkSteps_sound shard8_check (by norm_num) (by norm_num)
    h7.2.2.1 h7.2.2.2.1 h7.2.2.2.2.1
  refine ⟨h8.2.2.1, by simpa using h8.2.2.2.1, by simpa using h8.2.2.2.2.1, ?_⟩
  intro x hx2 hx100
  by_cases c1 : x ≤ 12500
  · exact h1.2.2.2.2.2 (by norm_num) x (by norm_num; linarith) (by norm_num; linarith)
  · by_cases c2 : x ≤ 25000
    · exact h2.2.2.2.2.2 (by norm_num) x (by norm_num; linarith) (by norm_num; linarith)
    · by_cases c3 : x ≤ 37500
      · exact h3.2.2.2.2.2 (by norm_num) x (by norm_num; linarith) (by norm_num; linarith)
      · by_cases c4 : x ≤ 50000
        · exact h4.2.2.2.2.2 (by norm_num) x (by norm_num; linarith) (by norm_num; linarith)
        · by_cases c5 : x ≤ 62500
          · exact h5.2.2.2.2.2 (by norm_num) x (by norm_num; linarith) (by norm_num; linarith)
          · by_cases c6 : x ≤ 75000
            · exact h6.2.2.2.2.2 (by norm_num) x (by norm_num; linarith) (by norm_num; linarith)
            · by_cases c7 : x ≤ 87500
              · exact h7.2.2.2.2.2 (by norm_num) x (by norm_num; linarith) (by norm_num; linarith)
              · exact h8.2.2.2.2.2 (by norm_num) x (by norm_num; linarith) (by norm_num; linarith)

theorem small_range_bound {x : ℝ} (hx2 : 2 ≤ x) (hx100 : x ≤ 100000) :
    IEANTN.li x - IEANTN.primeCounting x ≤ targetRHS x :=
  small_range_summary.2.2.2 x hx2 hx100

theorem neg_A_100000_le :
    IEANTN.li 100000 - IEANTN.primeCounting 100000 -
      (100000 - Chebyshev.theta 100000) / Real.log 100000 ≤ 109 / 10 := by
  obtain ⟨hpi, hth, hli, _⟩ := small_range_summary
  have hpi_r : IEANTN.primeCounting (100000 : ℝ) = 9592 := by
    unfold IEANTN.primeCounting
    have hfl : Nat.floor (100000 : ℝ) = 100000 := by norm_num
    rw [hfl, ← hpi]
    norm_num
  have hlog_hi : Real.log (100000 : ℝ) ≤ ((logHiNat 100000 : ℕ) : ℝ) / (LOG_SCALE : ℝ) := by
    have := (log_bounds_of_pos (n := 100000) (by norm_num) (by norm_num)).2
    simpa using this
  have hlog_val : logHiNat 100000 = 115129262 := by decide +kernel
  rw [hlog_val] at hlog_hi
  have hlog_pos : (0 : ℝ) < Real.log 100000 := Real.log_pos (by norm_num)
  have hnum_nn : (0 : ℝ) ≤ 100000 - (996853960917 : ℝ) / (LOG_SCALE : ℝ) := by
    norm_num [LOG_SCALE]
  have hquot : (100000 - (996853960917 : ℝ) / (LOG_SCALE : ℝ)) /
      ((115129262 : ℝ) / (LOG_SCALE : ℝ)) ≤
      (100000 - Chebyshev.theta 100000) / Real.log 100000 := by
    calc (100000 - (996853960917 : ℝ) / (LOG_SCALE : ℝ)) /
          ((115129262 : ℝ) / (LOG_SCALE : ℝ))
        ≤ (100000 - (996853960917 : ℝ) / (LOG_SCALE : ℝ)) / Real.log 100000 :=
          div_le_div_of_nonneg_left hnum_nn hlog_pos hlog_hi
      _ ≤ (100000 - Chebyshev.theta 100000) / Real.log 100000 :=
          div_le_div_of_nonneg_right (by linarith) hlog_pos.le
  rw [hpi_r]
  norm_num [LOG_SCALE, LI_SCALE] at hli hquot ⊢
  linarith

end ButheNumericsPiSol
