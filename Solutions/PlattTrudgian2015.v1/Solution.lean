/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.PlattTrudgian2015.v1.Conclusions

import PTLarge
import PTMid
import PTNear

/-! # Platt and Trudgian, the shifted critical-line bound

The cutoff `Q = 4.678` leaves less than 0.0002 of slack at the origin. Use two
Euler–Maclaurin blocks there and one once `t ≥ 0.2`.
-/

open Hiary Complex

private theorem small (t : ℝ) (ha : 0 < t) (hb : t ≤ 2) :
    ‖riemannZeta (1 / 2 + t * I)‖ ≤ 1.4605 := by
  rcases le_total 0.2 t with h | h
  · exact PT.mid t h hb
  let s : ℂ := 1 / 2 + t * I
  have hr : s.re = 1 / 2 := by simp [s]
  have hi : s.im = t := by simp [s]
  have hq : s ∈ QP0 := ⟨by rw [hr]; norm_num, by rw [hi]; exact ha⟩
  have hp := PT.p6_le s hr 0.04 180 (by rw [hi]; nlinarith) (by norm_num) (by norm_num)
  have he := zeta_em6_error_two hq hr
  have hm : ‖em6Main 2 s‖ ≤ 1.46039 := PT.near t ha h
  calc
    ‖riemannZeta s‖ ≤ ‖riemannZeta s - em6Main 2 s‖ + ‖em6Main 2 s‖ := by
      simpa using norm_add_le (riemannZeta s - em6Main 2 s) (em6Main 2 s)
    _ ≤ 1.4605 := by linarith only [hp, he, hm]

theorem PlattTrudgian2015.v1.challenge_lemma_small_t : PlattTrudgian2015.v1.lemma_small_t := by
  sorry

theorem PlattTrudgian2015.v1.challenge_theorem_1 : PlattTrudgian2015.v1.theorem_1 := by
  sorry

theorem PlattTrudgian2015.v1.challenge_corollary_q
    (platttrudgian2015_v1_theorem_1 : PlattTrudgian2015.v1.theorem_1)
    (_platttrudgian2015_v1_lemma_small_t : PlattTrudgian2015.v1.lemma_small_t) :
    PlattTrudgian2015.v1.corollary_q :=
  PT.shift platttrudgian2015_v1_theorem_1 small

theorem PlattTrudgian2015.v1.challenge_corollary_1
    (platttrudgian2015_v1_theorem_1 : PlattTrudgian2015.v1.theorem_1)
    (platttrudgian2015_v1_corollary_q : PlattTrudgian2015.v1.corollary_q) :
    PlattTrudgian2015.v1.corollary_1 := by
  sorry
