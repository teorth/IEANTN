/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Johnston.v3.Conclusions
import IEANTN.Nodes.ButheTheorem2.v1.Conclusions
import IEANTN.Nodes.RosserSchoenfeld1962.v4.Conclusions
import Initial
import Height
import MainTerm
import IEANTN.Nodes.ButheTheorem2RiemannPi.v1.Conclusions
import Range
import Summation
import Counts
import Difference

/-!
# Johnston's Table 2

For `x ≥ 10^19` the two terms in the CH2 estimate cost at most `3.2 * 0.15`
and `0.05` times the target. The resulting factor `0.53` also works down to
100 by Büthe's bound. This leaves room for prime powers in the θ estimate.
-/

namespace Johnston.v3

open IEANTN Real

private lemma row {a K : ℝ} (h : (a, K) ∈ Johnston.v1.table2) :
    1 ≤ a ∧ 1.16 ≤ a * K := by
  simp only [Johnston.v1.table2, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

private lemma room {x a : ℝ} (hx : 100 ≤ x) (ha : 1 ≤ a) :
    16 * √x ≤ a * √x * log x ^ 2 := by
  have hl : 4 ≤ log x := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 6) (le_trans (by norm_num) hx)
    rw [log_pow] at h
    norm_num at h
    linarith only [h, log_two_gt_d9]
  calc
    _ = 1 * √x * 4 ^ 2 := by ring
    _ ≤ _ := by gcongr

private lemma estimate (hb : ButheTheorem2.v1.theorem_2_psi)
    (hp : PlattTrudgian.v1.rh_up_to) (hc : CH2.v1.corollary_1_2_psi)
    {a K T x : ℝ} (ha : 1 ≤ a) (hk : 1.16 ≤ a * K) (hr : RiemannHypothesisUpTo T)
    (hx : 100 ≤ x) (hw : Johnston.v1.withinWeakRange K T x) :
    |Chebyshev.psi x - x| ≤ 0.53 * (a * √x * log x ^ 2) := by
  rcases le_total x (10 ^ (19 : ℕ)) with hu | hu
  · rw [abs_sub_comm]
    exact (hb x (by linarith) hu).trans (by linarith [room hx ha, sqrt_nonneg x])
  obtain ⟨H, hH, hrH, huH, hs⟩ := height hp hu ha hk hr hw
  apply (ch2_estimate hc hH hrH (by linarith) huH).trans
  have h₁ := mul_le_mul_of_nonneg_right hs (sqrt_nonneg x)
  have h₂ := mul_le_mul_of_nonneg_right ha (show 0 ≤ √x * log x ^ 2 by positivity)
  linarith only [h₁, h₂]

private lemma small {x a : ℝ} (hx : 3 ≤ x) (hu : x ≤ 100) (ha : 1 ≤ a) :
    |Chebyshev.psi x - x| < a * √x * log x ^ 2 ∧
    |Chebyshev.theta x - x| < a * √x * log x ^ 2 := by
  have h := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sqrt_nonneg x) ha)
    (sq_nonneg (log x))
  exact ⟨(initial hx hu).1.trans_le h, (initial hx hu).2.trans_le h⟩

theorem challenge_theorem_4_1_psi
    (buthetheorem2_v1_theorem_2_psi : ButheTheorem2.v1.theorem_2_psi)
    (platttrudgian_v1_rh_up_to : PlattTrudgian.v1.rh_up_to)
    (ch2_v1_corollary_1_2_psi : CH2.v1.corollary_1_2_psi) :
    Johnston.v3.theorem_4_1_psi := by
  intro a K hrow T hr x hx hw
  obtain ⟨ha, hk⟩ := row hrow
  rcases le_total x 100 with hu | hu
  · exact (small hx hu ha).1
  have he := estimate buthetheorem2_v1_theorem_2_psi platttrudgian_v1_rh_up_to
    ch2_v1_corollary_1_2_psi ha hk hr hu hw
  have hs : 0 < √x := sqrt_pos.2 (by linarith)
  linarith only [room hu ha, hs, he]

theorem challenge_theorem_4_1_theta
    (buthetheorem2_v1_theorem_2_psi : ButheTheorem2.v1.theorem_2_psi)
    (platttrudgian_v1_rh_up_to : PlattTrudgian.v1.rh_up_to)
    (ch2_v1_corollary_1_2_psi : CH2.v1.corollary_1_2_psi)
    (rosserschoenfeld1962_v4_equation_3_36 : RosserSchoenfeld1962.v4.equation_3_36) :
    Johnston.v3.theorem_4_1_theta := by
  intro a K hrow T hr x hx hw
  obtain ⟨ha, hk⟩ := row hrow
  rcases le_total x 100 with hu | hu
  · exact (small hx hu ha).2
  have he := estimate buthetheorem2_v1_theorem_2_psi platttrudgian_v1_rh_up_to
    ch2_v1_corollary_1_2_psi ha hk hr hu hw
  have hs : 0 < √x := sqrt_pos.2 (by linarith)
  have hd := rosserschoenfeld1962_v4_equation_3_36 x (by linarith)
  rw [abs_le] at he
  rw [abs_lt]
  constructor <;> linarith [room hu ha, Chebyshev.theta_le_psi x]

private lemma prime_estimate (hb : ButheTheorem2.v1.theorem_2_psi)
    (hp : PlattTrudgian.v1.rh_up_to) (hc : CH2.v1.corollary_1_2_psi)
    (hi : ButheTheorem2RiemannPi.v1.theorem_2_li_minus_riemann_pi)
    {a K T x : ℝ} (ha : 1 ≤ a) (hk : 1.16 ≤ a * K) (hr : RiemannHypothesisUpTo T)
    (hx : 8 ≤ x) (hw : Johnston.v1.withinWeakRange K T x) :
    |riemannPrimeCounting x - li x| + 1.1 * √x < a * √x * log x := by
  have hs : 0 < √x := sqrt_pos.2 (by linarith)
  have hl := mul_le_mul_of_nonneg_right ha (show 0 ≤ √x * log x from
    mul_nonneg hs.le (log_nonneg (by linarith)))
  rcases le_total x (10 ^ (19 : ℕ)) with hu | hu
  · have hlog : 2 ≤ log x := by
      have h := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 3) (show 2 ^ 3 ≤ x by linarith)
      rw [log_pow] at h
      norm_num at h
      linarith [log_two_gt_d9]
    have hu' := hi x (by linarith) hu
    rw [abs_sub_comm] at hu'
    have h := mul_le_mul_of_nonneg_left hlog hs.le
    have he : √x / log x ≤ √x / 2 := div_le_div_of_nonneg_left hs.le (by norm_num) hlog
    linarith only [hu', he, h, hl, hs]
  have hk0 : 0 ≤ K := by
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a by linarith) hn.le]
  have h0 := hb (10 ^ (19 : ℕ)) (by norm_num) le_rfl
  rw [abs_sub_comm] at h0
  have h := summation ha hu (hi _ (by norm_num) le_rfl)
    (fun t ht ↦ estimate hb hp hc ha hk hr (by linarith [ht.1])
      (weak_range hk0 hw ht.1 ht.2))
    (h0.trans (mul_le_mul_of_nonneg_right (by norm_num) (sqrt_nonneg _)))
  have hlog : 6 ≤ log x := by
    have h' := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 10) (show 2 ^ 10 ≤ x by linarith)
    rw [log_pow] at h'
    norm_num at h'
    linarith [log_two_gt_d9]
  linarith only [hs, hl, h, mul_le_mul_of_nonneg_left hlog hs.le]

theorem challenge_theorem_4_1_li_minus_riemann_pi
    (buthetheorem2_v1_theorem_2_psi : ButheTheorem2.v1.theorem_2_psi)
    (platttrudgian_v1_rh_up_to : PlattTrudgian.v1.rh_up_to)
    (ch2_v1_corollary_1_2_psi : CH2.v1.corollary_1_2_psi)
    (buthetheorem2riemannpi_v1_theorem_2_li_minus_riemann_pi :
      ButheTheorem2RiemannPi.v1.theorem_2_li_minus_riemann_pi) :
    Johnston.v3.theorem_4_1_li_minus_riemann_pi := by
  intro a K hrow T hr x hx hw
  obtain ⟨ha, hk⟩ := row hrow
  rcases le_total x 8 with hu | hu
  · exact (counts hx hu).1.trans_le (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (sqrt_nonneg x) ha) (log_nonneg (by linarith)))
  have he := prime_estimate buthetheorem2_v1_theorem_2_psi platttrudgian_v1_rh_up_to
    ch2_v1_corollary_1_2_psi buthetheorem2riemannpi_v1_theorem_2_li_minus_riemann_pi ha hk hr hu hw
  linarith [sqrt_nonneg x]

theorem challenge_theorem_4_1_li_minus_pi
    (buthetheorem2_v1_theorem_2_psi : ButheTheorem2.v1.theorem_2_psi)
    (platttrudgian_v1_rh_up_to : PlattTrudgian.v1.rh_up_to)
    (ch2_v1_corollary_1_2_psi : CH2.v1.corollary_1_2_psi)
    (buthetheorem2riemannpi_v1_theorem_2_li_minus_riemann_pi :
      ButheTheorem2RiemannPi.v1.theorem_2_li_minus_riemann_pi)
    (rosserschoenfeld1962_v4_equation_3_36 : RosserSchoenfeld1962.v4.equation_3_36) :
    Johnston.v3.theorem_4_1_li_minus_pi := by
  intro a K hrow T hr x hx hw
  obtain ⟨ha, hk⟩ := row hrow
  rcases le_total x 8 with hu | hu
  · exact (counts hx hu).2.trans_le (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (sqrt_nonneg x) ha) (log_nonneg (by linarith)))
  have he := prime_estimate buthetheorem2_v1_theorem_2_psi platttrudgian_v1_rh_up_to
    ch2_v1_corollary_1_2_psi buthetheorem2riemannpi_v1_theorem_2_li_minus_riemann_pi ha hk hr hu hw
  have hd := difference rosserschoenfeld1962_v4_equation_3_36 hx
  rw [abs_sub_comm] at hd
  exact (abs_sub_le _ (riemannPrimeCounting x) _).trans_lt (by linarith)

end Johnston.v3
