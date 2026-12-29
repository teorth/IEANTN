/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Analytic
import Certificates
import Sound
import IEANTN.Nodes.Schoenfeld1976.v2.Conclusions
import IEANTN.Nodes.Schoenfeld1976.v3.Conclusions

/-!
# Solution: `Schoenfeld1976.v3`

Use (5.6a*) for the upper bound and (5.6b*) above `exp 22`. The lower
bound below `exp 22` follows from Büthe for `x ≥ 1300000`, and a finite
prime sum on the remaining interval. `Sound` and `Checker` adapt the method
of Joshua Pinckard in `Schoenfeld1976PsiLog.v1` to θ.
-/

open Schoenfeld1976.v3

theorem Schoenfeld1976.v3.challenge_theta_log_5_6
    (schoenfeld1976_v2_theta_log_upper_5_6a : Schoenfeld1976.v2.theta_log_upper_5_6a)
    (schoenfeld1976_v2_psi_theta_log_5_6b : Schoenfeld1976.v2.psi_theta_log_5_6b)
    (buthe_v4_theorem_2_theta : Buthe.v4.theorem_2_theta) :
    Schoenfeld1976.v3.theta_log_5_6 := by
  intro rh x hx
  have hl := Real.log_pos (show 1 < x by linarith)
  have hx0 : 0 < x := by linarith
  rcases le_or_gt (Real.exp 22) x with hu | hu
  · exact (schoenfeld1976_v2_psi_theta_log_5_6b rh x hu).2.trans
      (div_lt_div_of_pos_right (by apply mul_lt_mul_of_pos_right _ hx0; norm_num) hl)
  refine abs_lt.mpr ⟨?_, ?_⟩
  · rcases le_total x 1300000 with hf | hm
    · linarith [finite_lower Certificates.allPrimes hx hf]
    · linarith [middle buthe_v4_theorem_2_theta hm hu]
  · exact (schoenfeld1976_v2_theta_log_upper_5_6a rh x (by linarith)).trans
      (div_lt_div_of_pos_right (by apply mul_lt_mul_of_pos_right _ hx0; norm_num) hl)
