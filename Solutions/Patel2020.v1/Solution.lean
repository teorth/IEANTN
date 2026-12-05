/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenzhuo Zhao
-/
import IEANTN.Nodes.Patel2020.v1.Conclusions
import Patel.ChengGraham2
import Patel.ChengGraham3
import Patel.ZetaRange1
import Patel.ZetaRange2
import Patel.ZetaRange3

/-!
# Solution for `Patel2020.v1`

Proves the three conclusions declared in `IEANTN.Nodes.Patel2020.v1.Conclusions`:
- `Patel2020.v1.challenge_cheng_graham_lemma_2`
- `Patel2020.v1.challenge_cheng_graham_lemma_3`
- `Patel2020.v1.challenge_zeta_one_bound`
-/

open Complex

theorem Patel2020.v1.challenge_cheng_graham_lemma_2 :
    Patel2020.v1.cheng_graham_lemma_2 :=
  Patel.cheng_graham_lemma_2_proved

theorem Patel2020.v1.challenge_cheng_graham_lemma_3 :
    Patel2020.v1.cheng_graham_lemma_3 :=
  Patel.cheng_graham_lemma_3_proved

theorem Patel2020.v1.challenge_zeta_one_bound :
    Patel2020.v1.zeta_one_bound := by
  intro t ht
  have h1 := Patel.zeta_bound_range1 ht
  have h2 : ‖riemannZeta (1 + t * I)‖ ≤ Real.log t / 2 + 1.93 := by
    by_cases h47 : t ≤ 47
    · have hlog : Real.log t ≤ 3.86 :=
        (Real.log_le_log (by linarith) h47).trans Patel.log_47_le
      linarith
    · exact Patel.zeta_bound_range2 (le_of_not_ge h47)
  refine le_min h1 (le_min h2 ?_)
  by_cases h140 : Real.log t ≤ 140.3
  · linarith
  · exact Patel.zeta_bound_range3 (by linarith) (le_of_not_ge h140)
