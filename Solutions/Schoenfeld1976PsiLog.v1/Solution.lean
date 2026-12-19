/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Nodes.BKLNW.v2.Conclusions
import IEANTN.Nodes.ButheNumerics.v1.Conclusions
import IEANTN.Nodes.FKS.v3.Conclusions
import IEANTN.Nodes.Schoenfeld1976PsiLog.v1.Conclusions
import LargeRange
import Cert01
import Cert02
import Cert03
import Cert04
import Cert05
import Cert06
import Cert07
import Cert08
import Cert09
import Cert10
import Cert11
import Cert12
import Cert13
import Cert14
import Cert15
import Cert16

/-!
# Solution: `Schoenfeld1976PsiLog.v1`

Proves both `Schoenfeld1976PsiLog.v1.challenge_psi_log_5_5a` and
`Schoenfeld1976PsiLog.v1.challenge_psi_log_lower_5_5b` (exact canonical statement fingerprint
matches to `Schoenfeld1976.v1.psi_log_5_5a` and `Schoenfeld1976.v1.psi_log_lower_5_5b`) from
`ButheNumerics.v1.eq_6_2`, `BKLNW.v2.table8_psi_bound_above`, and `FKS.v3.psi_classical_bound`,
using kernel-verified Pocklington prime and prime-power certificates on `(11776, 211949]`.
-/

namespace Schoenfeld1976PsiLog.Sol

open Real Schoenfeld1976PsiLog.Pocklington Schoenfeld1976PsiLog.LogBounds
  Schoenfeld1976PsiLog.LargeRange

private def S_TOTAL : ℕ := 200456766668

private def fullBlock : List PsiEntry :=
  (((((((((((((((Cert01.block ++ Cert02.block) ++ Cert03.block) ++ Cert04.block) ++
    Cert05.block) ++ Cert06.block) ++ Cert07.block) ++ Cert08.block) ++
    Cert09.block) ++ Cert10.block) ++ Cert11.block) ++ Cert12.block) ++
    Cert13.block) ++ Cert14.block) ++ Cert15.block) ++ Cert16.block)

private theorem fullBlock_ok :
    checkBlock S_TOTAL (11776, 0) fullBlock = some (211949, S_TOTAL) := by
  unfold fullBlock
  have h01 : checkBlock S_TOTAL (11776, 0) Cert01.block = some (22307, 10652277493) :=
    Cert01.block_ok
  have h02 := checkBlock_append S_TOTAL _ _ _ _ _ h01 Cert02.block_ok
  have h03 := checkBlock_append S_TOTAL _ _ _ _ _ h02 Cert03.block_ok
  have h04 := checkBlock_append S_TOTAL _ _ _ _ _ h03 Cert04.block_ok
  have h05 := checkBlock_append S_TOTAL _ _ _ _ _ h04 Cert05.block_ok
  have h06 := checkBlock_append S_TOTAL _ _ _ _ _ h05 Cert06.block_ok
  have h07 := checkBlock_append S_TOTAL _ _ _ _ _ h06 Cert07.block_ok
  have h08 := checkBlock_append S_TOTAL _ _ _ _ _ h07 Cert08.block_ok
  have h09 := checkBlock_append S_TOTAL _ _ _ _ _ h08 Cert09.block_ok
  have h10 := checkBlock_append S_TOTAL _ _ _ _ _ h09 Cert10.block_ok
  have h11 := checkBlock_append S_TOTAL _ _ _ _ _ h10 Cert11.block_ok
  have h12 := checkBlock_append S_TOTAL _ _ _ _ _ h11 Cert12.block_ok
  have h13 := checkBlock_append S_TOTAL _ _ _ _ _ h12 Cert13.block_ok
  have h14 := checkBlock_append S_TOTAL _ _ _ _ _ h13 Cert14.block_ok
  have h15 := checkBlock_append S_TOTAL _ _ _ _ _ h14 Cert15.block_ok
  exact checkBlock_append S_TOTAL _ _ _ _ _ h15 Cert16.block_ok

private theorem anchor_lo (heq62 : ButheNumerics.v1.eq_6_2) :
    (PSI_X0_LB + (0 : ℕ) : ℝ) / (SCALE : ℝ) ≤ Chebyshev.psi ((11776 : ℕ) : ℝ) := by
  have h62 := (heq62 11776 (by norm_num) (by norm_num)).2
  have hsq_pos : (0 : ℝ) < Real.sqrt 11776 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_le_iff₀ hsq_pos] at h62
  have hsq_ub : Real.sqrt 11776 ≤ 108.51728 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  norm_num [PSI_X0_LB, SCALE]
  linarith

private theorem anchor_hi (heq62 : ButheNumerics.v1.eq_6_2) :
    Chebyshev.psi ((211949 : ℕ) : ℝ) + (S_TOTAL : ℝ) / (SCALE : ℝ) ≤
      (PSI_X1_UB + S_TOTAL : ℝ) / (SCALE : ℝ) := by
  have h62 := (heq62 211949 (by norm_num) (by norm_num)).1
  have hsq_pos : (0 : ℝ) < Real.sqrt 211949 := Real.sqrt_pos.mpr (by norm_num)
  rw [le_div_iff₀ hsq_pos] at h62
  have hsq_ub : Real.sqrt 211949 ≤ 460.3792 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hpsi_ub : Chebyshev.psi ((211949 : ℕ) : ℝ) ≤ (PSI_X1_UB : ℝ) / (SCALE : ℝ) := by
    norm_num [PSI_X1_UB, SCALE]
    linarith
  have hsplit : (PSI_X1_UB + S_TOTAL : ℝ) / (SCALE : ℝ) =
      (PSI_X1_UB : ℝ) / (SCALE : ℝ) + (S_TOTAL : ℝ) / (SCALE : ℝ) := by ring
  linarith

private theorem finite_bounds (heq62 : ButheNumerics.v1.eq_6_2) :
    (∀ x : ℝ, 89909 ≤ x → x ≤ 200950 →
      -(0.0220646 * x / Real.log x) < Chebyshev.psi x - x) ∧
    (∀ x : ℝ, 161971 ≤ x → x ≤ 195070 →
      Chebyshev.psi x - x < 0.0220646 * x / Real.log x) := by
  have hsound := checkBlock_sound S_TOTAL fullBlock 11776 0 211949 S_TOTAL
    fullBlock_ok (anchor_lo heq62) (anchor_hi heq62)
  refine ⟨fun x hx1 hx2 ↦ hsound.2.1 x (by norm_num; linarith) (by norm_num; linarith) hx1 hx2,
    fun x hx1 hx2 ↦ hsound.2.2 x (by norm_num; linarith) (by norm_num; linarith) hx1 hx2⟩

end Schoenfeld1976PsiLog.Sol

open Schoenfeld1976PsiLog.Sol Schoenfeld1976PsiLog.LargeRange

theorem Schoenfeld1976PsiLog.v1.challenge_psi_log_lower_5_5b
    (buthenumerics_v1_eq_6_2 : ButheNumerics.v1.eq_6_2)
    (bklnw_v2_table8_psi_bound_above : BKLNW.v2.table8_psi_bound_above)
    (fks_v3_psi_classical_bound : FKS.v3.psi_classical_bound) :
    Schoenfeld1976PsiLog.v1.psi_log_lower_5_5b := by
  intro _ x hx
  by_cases h200 : x ≤ 200950
  · exact (finite_bounds buthenumerics_v1_eq_6_2).1 x hx h200
  · exact lower_of_ge_200950 buthenumerics_v1_eq_6_2 bklnw_v2_table8_psi_bound_above
      fks_v3_psi_classical_bound (not_le.mp h200).le

theorem Schoenfeld1976PsiLog.v1.challenge_psi_log_5_5a
    (buthenumerics_v1_eq_6_2 : ButheNumerics.v1.eq_6_2)
    (bklnw_v2_table8_psi_bound_above : BKLNW.v2.table8_psi_bound_above)
    (fks_v3_psi_classical_bound : FKS.v3.psi_classical_bound) :
    Schoenfeld1976PsiLog.v1.psi_log_5_5a := by
  intro hrh x hx
  have hlo : -(0.0220646 * x / Real.log x) < Chebyshev.psi x - x :=
    Schoenfeld1976PsiLog.v1.challenge_psi_log_lower_5_5b
      buthenumerics_v1_eq_6_2 bklnw_v2_table8_psi_bound_above fks_v3_psi_classical_bound
      hrh x (by linarith)
  have hhi : Chebyshev.psi x - x < 0.0220646 * x / Real.log x := by
    by_cases h195 : x ≤ 195070
    · exact (finite_bounds buthenumerics_v1_eq_6_2).2 x hx h195
    · exact upper_of_ge_195070 buthenumerics_v1_eq_6_2 bklnw_v2_table8_psi_bound_above
        fks_v3_psi_classical_bound (not_le.mp h195).le
  exact abs_lt.mpr ⟨hlo, hhi⟩
