/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.BKLNW.v1.Conclusions
import IEANTN.Nodes.Buthe2016.v1.Conclusions
import IEANTN.Nodes.Hiary2016.v1.Conclusions
import IEANTN.Nodes.JohnstonYang.v1.Conclusions
import IEANTN.Nodes.MT.v1.Conclusions
import IEANTN.Nodes.PlattTrudgian.v1.Conclusions
import JCor12
import JSmall
import JTransfer

theorem JohnstonYang.v1.challenge_theorem_1_1
    (platttrudgian_v1_rh_up_to_exact : PlattTrudgian.v1.rh_up_to_exact)
    (buthe2016_v1_theorem_2_psi : Buthe2016.v1.theorem_2_psi)
    (bklnw_v1_table8_psi_bound : BKLNW.v1.table8_psi_bound)
    (mt_v1_zero_free_region_sharpened : MT.v1.zero_free_region_sharpened)
    (hiary2016_v1_zeta_half_line_bound : Hiary2016.v1.zeta_half_line_bound) :
    JohnstonYang.v1.theorem_1_1 := by
  sorry

theorem JohnstonYang.v1.challenge_theorem_1_1_table_classical
    (platttrudgian_v1_rh_up_to_exact : PlattTrudgian.v1.rh_up_to_exact)
    (buthe2016_v1_theorem_2_psi : Buthe2016.v1.theorem_2_psi)
    (bklnw_v1_table8_psi_bound : BKLNW.v1.table8_psi_bound)
    (mt_v1_zero_free_region_sharpened : MT.v1.zero_free_region_sharpened)
    (hiary2016_v1_zeta_half_line_bound : Hiary2016.v1.zeta_half_line_bound) :
    JohnstonYang.v1.theorem_1_1_table_classical := by
  sorry

theorem JohnstonYang.v1.challenge_theorem_1_1_table_numerical
    (platttrudgian_v1_rh_up_to_exact : PlattTrudgian.v1.rh_up_to_exact)
    (buthe2016_v1_theorem_2_psi : Buthe2016.v1.theorem_2_psi)
    (bklnw_v1_table8_psi_bound : BKLNW.v1.table8_psi_bound)
    (mt_v1_zero_free_region_sharpened : MT.v1.zero_free_region_sharpened)
    (hiary2016_v1_zeta_half_line_bound : Hiary2016.v1.zeta_half_line_bound) :
    JohnstonYang.v1.theorem_1_1_table_numerical := by
  sorry

theorem JohnstonYang.v1.challenge_corollary_1_2
    (johnstonyang_v1_theorem_1_1_table_classical : JohnstonYang.v1.theorem_1_1_table_classical)
    (platttrudgian_v1_rh_up_to_exact : PlattTrudgian.v1.rh_up_to_exact)
    (buthe2016_v1_theorem_2_theta : Buthe2016.v1.theorem_2_theta)
    (bklnw_v1_corollary_5_1 : BKLNW.v1.corollary_5_1) :
    JohnstonYang.v1.corollary_1_2 := by
  exact JClass.cor12 johnstonyang_v1_theorem_1_1_table_classical
    platttrudgian_v1_rh_up_to_exact buthe2016_v1_theorem_2_theta bklnw_v1_corollary_5_1

theorem JohnstonYang.v1.challenge_corollary_1_3
    (johnstonyang_v1_corollary_1_2 : JohnstonYang.v1.corollary_1_2)
    (platttrudgian_v1_rh_up_to_exact : PlattTrudgian.v1.rh_up_to_exact)
    (buthe2016_v1_theorem_2_theta : Buthe2016.v1.theorem_2_theta)
    (buthe2016_v1_theorem_2_li_minus_pi : Buthe2016.v1.theorem_2_li_minus_pi) :
    JohnstonYang.v1.corollary_1_3 := by
  intro x hx
  rcases le_or_gt x 2657 with h | h
  · exact JClass.small hx h
  rcases le_or_gt x (Real.exp 54) with h' | h'
  · exact JClass.mid platttrudgian_v1_rh_up_to_exact buthe2016_v1_theorem_2_li_minus_pi
      h (h'.trans (Real.exp_le_exp.mpr (by norm_num)))
  have hπ := JClass.large_pi platttrudgian_v1_rh_up_to_exact buthe2016_v1_theorem_2_theta
    buthe2016_v1_theorem_2_li_minus_pi johnstonyang_v1_corollary_1_2 h'.le
  unfold JClass.scale at hπ
  simpa only [mul_assoc] using hπ

theorem JohnstonYang.v1.challenge_theorem_1_4_psi
    (johnstonyang_v1_theorem_1_1 : JohnstonYang.v1.theorem_1_1)
    (platttrudgian_v1_rh_up_to_exact : PlattTrudgian.v1.rh_up_to_exact)
    (buthe2016_v1_theorem_2_psi : Buthe2016.v1.theorem_2_psi)
    (bklnw_v1_table8_psi_bound : BKLNW.v1.table8_psi_bound)
    (hiary2016_v1_zeta_half_line_bound : Hiary2016.v1.zeta_half_line_bound) :
    JohnstonYang.v1.theorem_1_4_psi := by
  sorry

theorem JohnstonYang.v1.challenge_theorem_1_4_theta
    (johnstonyang_v1_theorem_1_4_psi : JohnstonYang.v1.theorem_1_4_psi)
    (platttrudgian_v1_rh_up_to_exact : PlattTrudgian.v1.rh_up_to_exact)
    (buthe2016_v1_theorem_2_theta : Buthe2016.v1.theorem_2_theta)
    (bklnw_v1_corollary_5_1 : BKLNW.v1.corollary_5_1) :
    JohnstonYang.v1.theorem_1_4_theta := by
  sorry

theorem JohnstonYang.v1.challenge_theorem_1_4_pi
    (platttrudgian_v1_rh_up_to_exact : PlattTrudgian.v1.rh_up_to_exact)
    (buthe2016_v1_theorem_2_theta : Buthe2016.v1.theorem_2_theta)
    (buthe2016_v1_theorem_2_li_minus_pi : Buthe2016.v1.theorem_2_li_minus_pi) :
    JohnstonYang.v1.theorem_1_4_pi := by
  sorry

theorem JohnstonYang.v1.challenge_theorem_1_5
    (johnstonyang_v1_corollary_1_2 : JohnstonYang.v1.corollary_1_2) :
    JohnstonYang.v1.theorem_1_5 := by
  sorry
