/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import IEANTN.Nodes.RosserSchoenfeld1962Theorem5.v1.Conclusions
import Elementary

namespace RosserSchoenfeld1962Theorem5.v1

theorem challenge_lower_bound_from_theorem20 : lower_bound_from_theorem20 := by
  intro B h x hx hX
  have hL : 0 < Real.log x := Real.log_pos hx
  have ht : 0 < 1 / (2 * Real.log x ^ 2) := by positivity
  have hl := (h x hx hX).1
  linarith

theorem challenge_upper_bound_from_theorem20 : upper_bound_from_theorem20 := by
  intro B h x hx hX
  exact RS1962Theorem5.theorem20_upper B (primeReciprocalSum x) x hx
    (h x (by linarith) hX).2

theorem challenge_bounds_from_lemma13 : bounds_from_lemma13 := by
  intro B h x hx
  exact RS1962Theorem5.lemma13_bounds B (primeReciprocalSum x) x (by norm_num at hx; linarith)
    (h x hx)

theorem challenge_theorem5_from_inputs : theorem5_from_inputs := by
  intro B h20 h13 hfinite
  constructor
  · intro x hx
    by_cases hX : x ≤ 10 ^ (8 : ℕ)
    · exact challenge_lower_bound_from_theorem20 B h20 x hx hX
    · exact (challenge_bounds_from_lemma13 B h13 x (le_of_not_ge hX)).1
  · intro x hx
    by_cases hsmall : x < 681
    · exact hfinite x hx hsmall
    · by_cases hX : x ≤ 10 ^ (8 : ℕ)
      · exact challenge_upper_bound_from_theorem20 B h20 x (le_of_not_gt hsmall) hX
      · exact (challenge_bounds_from_lemma13 B h13 x (le_of_not_ge hX)).2

end RosserSchoenfeld1962Theorem5.v1
