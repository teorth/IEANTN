/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Rosser1941.v1.Conclusions
import IEANTN.Nodes.ZeroCount.v3.Conclusions
import IEANTN.Nodes.ZetaZeroLocations.v1.Conclusions
import IEANTN.Nodes.ZetaZeroLocations.v2.Conclusions
import IEANTN.Nodes.ZetaZeroLocations.v3.Conclusions
import IEANTN.Nodes.ZetaZeroLocations.v4.Conclusions
import IEANTN.Nodes.ZetaZeroLocations.v5.Conclusions
import IEANTN.Nodes.ZetaZeroLocations.v6.Conclusions
import ZCount

/-!
# The global bound in Chirre and Helfgott, Lemma B.1

The argument in `Rosser1941.v1`'s Examples works a little below `exp 9`.
The threshold matters here: `6000` is the end of the sixth table.
-/

open Real IEANTN ZeroCount.v1 ZC

private lemma large_error (h : Rosser1941.v1.theorem_19) {t : ℝ} (ht : 6000 ≤ t) :
    |zetaNClosed t - rvmMain t| ≤ 1 / 5 * log t + 2 := by
  have hL : 8.685 ≤ log t := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 13) (show (2 : ℝ) ^ 13 ≤ t * 1.081 ^ 4 by
      linarith)
    rw [log_mul (by linarith) (by norm_num), log_pow, log_pow] at h
    norm_num at h
    linarith [log_two_gt_d9, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.081)]
  have hLL : log (log t) ≤ log t / 8 + log 8 - 1 := by
    have h1 := log_le_sub_one_of_pos (show 0 < log t / 8 by linarith)
    rw [log_div (by linarith) (by norm_num)] at h1
    linarith
  have h8 : log 8 < 2.0795 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
    norm_num
    linarith [log_two_lt_d9]
  have H := h t (by linarith)
  unfold zetaNClosed rvmMain
  linarith

theorem ZeroCount.v3.challenge_rvm_error_bound
    (rosser1941_v1_theorem_19 : Rosser1941.v1.theorem_19)
    (zetazerolocations_v1_located_0_1000 : ZetaZeroLocations.v1.located_0_1000)
    (zetazerolocations_v1_unique_0_1000 : ZetaZeroLocations.v1.unique_0_1000)
    (zetazerolocations_v2_located_1000_2000 : ZetaZeroLocations.v2.located_1000_2000)
    (zetazerolocations_v2_unique_1000_2000 : ZetaZeroLocations.v2.unique_1000_2000)
    (zetazerolocations_v3_located_2000_3000 : ZetaZeroLocations.v3.located_2000_3000)
    (zetazerolocations_v3_unique_2000_3000 : ZetaZeroLocations.v3.unique_2000_3000)
    (zetazerolocations_v4_located_3000_4000 : ZetaZeroLocations.v4.located_3000_4000)
    (zetazerolocations_v4_unique_3000_4000 : ZetaZeroLocations.v4.unique_3000_4000)
    (zetazerolocations_v5_located_4000_5000 : ZetaZeroLocations.v5.located_4000_5000)
    (zetazerolocations_v5_unique_4000_5000 : ZetaZeroLocations.v5.unique_4000_5000)
    (zetazerolocations_v6_located_5000_6000 : ZetaZeroLocations.v6.located_5000_6000)
    (zetazerolocations_v6_unique_5000_6000 : ZetaZeroLocations.v6.unique_5000_6000) :
    ZeroCount.v3.rvm_error_bound := by
  intro t ht
  rcases le_total 6000 t with h | h
  · exact large_error rosser1941_v1_theorem_19 h
  suffices |zetaNClosed t - rvmMain t| ≤ 2 by linarith [log_nonneg ht]
  refine finite_error ?_ ?_ ht h
  · rintro s ⟨hs, ⟨h₀, h₆⟩, hz⟩
    simp only [ords, List.mem_append]
    by_cases h1 : s.im ≤ 1000
    · obtain ⟨_, ho, m, hm, he⟩ := zetazerolocations_v1_located_0_1000 s
        ⟨hs, ⟨by linarith, by linarith⟩, hz⟩
      exact ⟨ho, m, by tauto, he⟩
    by_cases h2 : s.im ≤ 2000
    · obtain ⟨_, ho, m, hm, he⟩ := zetazerolocations_v2_located_1000_2000 s
        ⟨hs, ⟨by linarith, by linarith⟩, hz⟩
      exact ⟨ho, m, by tauto, he⟩
    by_cases h3 : s.im ≤ 3000
    · obtain ⟨_, ho, m, hm, he⟩ := zetazerolocations_v3_located_2000_3000 s
        ⟨hs, ⟨by linarith, by linarith⟩, hz⟩
      exact ⟨ho, m, by tauto, he⟩
    by_cases h4 : s.im ≤ 4000
    · obtain ⟨_, ho, m, hm, he⟩ := zetazerolocations_v4_located_3000_4000 s
        ⟨hs, ⟨by linarith, by linarith⟩, hz⟩
      exact ⟨ho, m, by tauto, he⟩
    by_cases h5 : s.im ≤ 5000
    · obtain ⟨_, ho, m, hm, he⟩ := zetazerolocations_v5_located_4000_5000 s
        ⟨hs, ⟨by linarith, by linarith⟩, hz⟩
      exact ⟨ho, m, by tauto, he⟩
    · obtain ⟨_, ho, m, hm, he⟩ := zetazerolocations_v6_located_5000_6000 s
        ⟨hs, ⟨by linarith, by linarith⟩, hz⟩
      exact ⟨ho, m, by tauto, he⟩
  · intro m hm
    simp only [ords, List.mem_append] at hm
    rcases hm with ((((hm | hm) | hm) | hm) | hm) | hm
    · exact zetazerolocations_v1_unique_0_1000 m hm
    · exact zetazerolocations_v2_unique_1000_2000 m hm
    · exact zetazerolocations_v3_unique_2000_3000 m hm
    · exact zetazerolocations_v4_unique_3000_4000 m hm
    · exact zetazerolocations_v5_unique_4000_5000 m hm
    · exact zetazerolocations_v6_unique_5000_6000 m hm
