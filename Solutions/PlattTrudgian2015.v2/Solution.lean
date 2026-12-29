/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import PSRange
import PSMain

open Complex Hiary

namespace PT

lemma p6_le (s : ℂ) (hs : s.re = 1 / 2) (b M : ℝ) (hb : s.im ^ 2 ≤ b) (hm : 0 ≤ M)
    (h : ((1 / 2 : ℝ) ^ 2 + b) * ((1 / 2 + 1) ^ 2 + b) * ((1 / 2 + 2) ^ 2 + b) *
        ((1 / 2 + 3) ^ 2 + b) * ((1 / 2 + 4) ^ 2 + b) * ((1 / 2 + 5) ^ 2 + b) ≤ M ^ 2) :
    ‖P6 s‖ ≤ M := by
  rw [Complex.norm_def, Real.sqrt_le_iff]
  refine ⟨hm, ?_⟩
  simp only [P6, normSq_mul]
  simp [normSq_apply, hs, ← sq]
  calc
    _ ≤ ((1 / 2 : ℝ) ^ 2 + b) * ((1 / 2 + 1) ^ 2 + b) * ((1 / 2 + 2) ^ 2 + b) *
        ((1 / 2 + 3) ^ 2 + b) * ((1 / 2 + 4) ^ 2 + b) * ((1 / 2 + 5) ^ 2 + b) := by
      have : 0 ≤ b := le_trans (sq_nonneg _) hb
      gcongr <;> norm_num
    _ ≤ M ^ 2 := h

private lemma bound (t M : ℝ) (ha : 2 ≤ t) (hb : t ≤ 3)
    (h : ‖P6 (1 / 2 + t * I)‖ ≤ M) :
    ‖riemannZeta (1 / 2 + t * I)‖ ≤ 0.546 + 0.00000955 * M := by
  let s : ℂ := 1 / 2 + t * I
  have hs : s.re = 1 / 2 := by simp [s]
  have h0 : s ∈ QP0 := ⟨by rw [hs]; norm_num, by simp [s]; linarith⟩
  calc
    ‖riemannZeta s‖ ≤ ‖riemannZeta s - em6Factor 1 s‖ + ‖em6Factor 1 s‖ := by
      simpa using norm_add_le (riemannZeta s - em6Factor 1 s) (em6Factor 1 s)
    _ ≤ _ := by linarith only [cutoff_one h0 hs, h, main_le t ha hb]

end PT

theorem PlattTrudgian2015.v2.challenge_lemma_small_t
    (hiarypatelyang_v1_zeta_half_line_bound : HiaryPatelYang.v1.zeta_half_line_bound) :
    PlattTrudgian2015.v2.lemma_small_t := by
  apply PT.assemble hiarypatelyang_v1_zeta_half_line_bound
  · intro t ha hb
    refine (PT.bound t 2171 (by linarith) (by linarith) ?_).trans (by norm_num)
    exact PT.p6_le _ (by simp) 4.41 2171 (by simp; nlinarith) (by norm_num) (by norm_num)
  · intro t ha hb
    refine (PT.bound t 3123 (by linarith) (by linarith) ?_).trans (by norm_num)
    exact PT.p6_le _ (by simp) 5.76 3123 (by simp; nlinarith) (by norm_num) (by norm_num)
  · intro t ha hb
    refine (PT.bound t 6223 (by linarith) (by linarith) ?_).trans (by norm_num)
    exact PT.p6_le _ (by simp) 9 6223 (by simp; nlinarith) (by norm_num) (by norm_num)
