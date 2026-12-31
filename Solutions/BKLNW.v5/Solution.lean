/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.BKLNW.v5.Conclusions
import IEANTN.Nodes.BKLNWTable8Inputs.v1.Conclusions
import IEANTN.Nodes.Buthe.v1.Conclusions
import IEANTN.Nodes.Buthe2016.v3.Conclusions
import IEANTN.Nodes.FKSNumerics.v1.Conclusions
import IEANTN.Nodes.PlattTrudgian.v1.Conclusions
import IEANTN.Bridges.Platt.P2017ToP2015
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The 58 above-threshold bounds in BKLNW Table 8

The first nine rows use Büthe's square root bound up to `10^19`, then a new
application of the Logan kernel estimate. From `exp 45` to `exp 2500` we need
only four more choices of parameters. The last 35 rows use the middle range
of FKS, with the tangent argument from Robert Sneiderman's `FromFKS` bridge.
-/

open IEANTN Real

private theorem kernel (h : Buthe2016.v3.theorem_1)
    (out : BKLNWTable8Inputs.v1.theorem_1_output) (rh : PlattTrudgian.v1.rh_up_to)
    {b c T α δ x : ℝ} (hr : (b,c,T,α,δ) ∈ BKLNWTable8Inputs.v1.rows)
    (hT : c / (c / T) ≤ 3 * 10 ^ (12 : ℕ)) (hx : exp b ≤ x) :
    |Chebyshev.psi x - x| ≤ δ * x := by
  obtain ⟨hp, he⟩ := out _ _ _ _ _ hr
  rw [margin, pow_zero, one_mul] at he
  have hz := IEANTN.Bridges.Platt.riemannHypothesisUpTo_mono hT rh
  have hh := h c (c / T) _ α hp hz x (by rw [← exp_add, add_sub_cancel]; exact hx)
  rw [mul_comm δ]
  exact hh.trans (mul_le_mul_of_nonneg_left he ((exp_pos _).le.trans hx))

private theorem early (small : Buthe.v1.theorem_2_psi)
    (h : Buthe2016.v3.theorem_1) (out : BKLNWTable8Inputs.v1.theorem_1_output)
    (rh : PlattTrudgian.v1.rh_up_to) {b : ℕ} {δ x : ℝ} (hx : exp b ≤ x)
    (hb : 20 ≤ b) (hd : 1.93378e-8 ≤ δ)
    (hs : 0.94 ^ 2 ≤ δ ^ 2 * 2.718281828 ^ b) :
    |Chebyshev.psi x - x| ≤ δ * x := by
  have hx' : 11 < x := by
    linarith [Real.add_one_le_exp (b : ℝ), (show (20 : ℝ) ≤ b by exact_mod_cast hb)]
  have hx0 : 0 < x := by linarith
  by_cases hx19 : x ≤ 10 ^ (19 : ℕ)
  · have he : (2.718281828 : ℝ) ^ b ≤ x := by
      apply le_trans _ hx
      rw [← mul_one (b : ℝ), exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) b
    have hs' := hs.trans (mul_le_mul_of_nonneg_left he (sq_nonneg δ))
    have hδ : 0 ≤ δ := by linarith
    have hd' : 0.94 ≤ δ * √x := by
      apply le_of_sq_le_sq _ (by positivity)
      rwa [mul_pow, Real.sq_sqrt hx0.le]
    rw [abs_sub_comm]
    apply (small x hx' hx19).trans
    simpa only [mul_assoc, Real.mul_self_sqrt hx0.le] using
      mul_le_mul_of_nonneg_right hd' (Real.sqrt_nonneg x)
  · have hxlog : exp (19 * log 10) ≤ x := by
      rw [show (19 : ℝ) = (↑(19 : ℕ) : ℝ) by norm_num, exp_nat_mul, exp_log (by norm_num)]
      exact (lt_of_not_ge hx19).le
    apply le_trans _ (mul_le_mul_of_nonneg_right hd hx0.le)
    exact kernel h out rh (c := 25) (T := 2900000000) (α := 0.11)
      (by simp [BKLNWTable8Inputs.v1.rows]) (by norm_num) hxlog

/-- Bound the exponential tail using the tangent inequality for exp. -/
private theorem tail_bound {s m : ℝ} (hm : 3 ≤ m) (hs : m / 2 ≤ s) :
    s ^ 3 * exp (-2 * s) ≤ (m / 2) ^ 3 * exp (-m) := by
  let t := (2 * s - m) / 3
  have ht : 0 ≤ t := by unfold t; linarith
  have h : s ≤ m / 2 * exp t := by
    have hst : s = (m + 3 * t) / 2 := by unfold t; ring
    linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) (by linarith : 0 ≤ m),
      mul_le_mul_of_nonneg_right hm ht]
  calc
    _ ≤ (m / 2 * exp t) ^ 3 * exp (-2 * s) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) h 3) (exp_pos _).le
    _ = _ := by
      rw [mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 2
      unfold t
      push_cast
      ring

private theorem late (fks : FKSNumerics.v1.psi_classical_mid_range)
    {X x ε : ℝ} (hx : exp X ≤ x) (hx' : x ≤ exp 25000) (hX : 2100 ≤ X)
    (m : ℕ) (hm : 3 ≤ (m : ℝ)) (hmx : (m / 2 : ℝ) ^ 2 * 5.5666305 ≤ X)
    (he : 121.096 * (m / 2 : ℝ) ^ 3 ≤ ε * (2.71828 : ℝ) ^ m) :
    |Chebyshev.psi x - x| ≤ ε * x := by
  have hxpos := (exp_pos _).trans_le hx
  have hlog := (Real.le_log_iff_exp_le hxpos).mpr hx
  let z := log x / 5.5666305
  have hz : (m / 2 : ℝ) ^ 2 ≤ z := (le_div_iff₀ (by norm_num : (0 : ℝ) < 5.5666305)).mpr
    (hmx.trans hlog)
  have h32 : z ^ (3 / 2 : ℝ) = √z ^ 3 := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul ((sq_nonneg _).trans hz)]
    norm_num
  have h := fks x ⟨(Real.exp_le_exp.mpr hX).trans hx,
    hx'.trans (Real.exp_le_exp.mpr (by norm_num))⟩
  rw [margin, pow_zero, one_mul] at h
  apply (div_le_iff₀ hxpos).mp
  apply h.trans
  unfold admissibleBound
  rw [h32, ← sqrt_eq_rpow, mul_assoc]
  apply (mul_le_mul_of_nonneg_left (tail_bound hm (Real.le_sqrt_of_sq_le hz))
    (by norm_num : (0 : ℝ) ≤ 121.096)).trans
  rw [← mul_assoc, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  have hep : 0 ≤ ε := nonneg_of_mul_nonneg_left
    ((by positivity : (0 : ℝ) ≤ 121.096 * (m / 2 : ℝ) ^ 3).trans he) (by positivity)
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ hep
  rw [← mul_one (m : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) m

set_option maxHeartbeats 8000000 in
theorem BKLNW.v5.challenge_table8_psi_bound_above
    (buthe_v1_theorem_2_psi : Buthe.v1.theorem_2_psi)
    (buthe2016_v3_theorem_1 : Buthe2016.v3.theorem_1)
    (bklnwtable8inputs_v1_theorem_1_output : BKLNWTable8Inputs.v1.theorem_1_output)
    (platttrudgian_v1_rh_up_to : PlattTrudgian.v1.rh_up_to)
    (fksnumerics_v1_psi_classical_mid_range : FKSNumerics.v1.psi_classical_mid_range) :
    BKLNW.v5.table8_psi_bound_above := by
  let small := buthe_v1_theorem_2_psi
  let h := buthe2016_v3_theorem_1
  let out := bklnwtable8inputs_v1_theorem_1_output
  let rh := platttrudgian_v1_rh_up_to
  let fks := fksnumerics_v1_psi_classical_mid_range
  have r45 {x : ℝ} (hx : exp 45 ≤ x) : |Chebyshev.psi x - x| ≤ 1.09073e-8 * x :=
    kernel h out rh (c := 28) (T := 6000000000) (α := 0.12)
      (by simp [BKLNWTable8Inputs.v1.rows]) (by norm_num) hx
  have r50 {x : ℝ} (hx : exp 50 ≤ x) : |Chebyshev.psi x - x| ≤ 1.11990e-9 * x :=
    kernel h out rh (c := 31) (T := 71000000000) (α := 0.116)
      (by simp [BKLNWTable8Inputs.v1.rows]) (by norm_num) hx
  have r100 {x : ℝ} (hx : exp 100 ≤ x) : |Chebyshev.psi x - x| ≤ 2.45299e-12 * x :=
    kernel h out rh (c := 33) (T := 3000000000000) (α := 0.06)
      (by simp [BKLNWTable8Inputs.v1.rows]) (by norm_num) hx
  have r200 {x : ℝ} (hx : exp 200 ≤ x) : |Chebyshev.psi x - x| ≤ 1.92279e-12 * x :=
    kernel h out rh (c := 33) (T := 3000000000000) (α := 0.03)
      (by simp [BKLNWTable8Inputs.v1.rows]) (by norm_num) hx
  intro p hp x hx hx'
  have hx0 := (exp_pos _).le.trans hx
  simp only [BKLNW.v1.table8, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact early small h out rh hx (by norm_num) (by norm_num) (by norm_num)
  · exact early small h out rh hx (by norm_num) (by norm_num) (by norm_num)
  · exact early small h out rh hx (by norm_num) (by norm_num) (by norm_num)
  · exact early small h out rh hx (by norm_num) (by norm_num) (by norm_num)
  · exact early small h out rh hx (by norm_num) (by norm_num) (by norm_num)
  · exact early small h out rh hx (by norm_num) (by norm_num) (by norm_num)
  · exact early small h out rh hx (by norm_num) (by norm_num) (by norm_num)
  · exact early small h out rh hx (by norm_num) (by norm_num) (by norm_num)
  · exact early small h out rh hx (by norm_num) (by norm_num) (by norm_num)
  · exact r45 (by simpa using hx)
  · exact r50 (by simpa using hx)
  · exact r100 (by simpa using hx)
  · exact (r200 ((exp_le_exp.mpr (by norm_num)).trans hx)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hx0)
  · exact (r200 ((exp_le_exp.mpr (by norm_num)).trans hx)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hx0)
  · exact (r200 ((exp_le_exp.mpr (by norm_num)).trans hx)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hx0)
  · exact (r200 ((exp_le_exp.mpr (by norm_num)).trans hx)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hx0)
  · exact (r200 ((exp_le_exp.mpr (by norm_num)).trans hx)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hx0)
  · exact (r200 ((exp_le_exp.mpr (by norm_num)).trans hx)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hx0)
  · exact (r200 ((exp_le_exp.mpr (by norm_num)).trans hx)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hx0)
  · exact (r200 ((exp_le_exp.mpr (by norm_num)).trans hx)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hx0)
  · exact (r200 ((exp_le_exp.mpr (by norm_num)).trans hx)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hx0)
  · exact (r200 ((exp_le_exp.mpr (by norm_num)).trans hx)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hx0)
  · exact (r200 ((exp_le_exp.mpr (by norm_num)).trans hx)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hx0)
  · exact late fks hx hx' (by norm_num) 42 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 46 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 50 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 53 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 56 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 59 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 62 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 65 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 68 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 70 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 73 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 75 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 78 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 80 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 82 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 84 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 86 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 88 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 90 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 92 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 94 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 96 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 98 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 100 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 103 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 107 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 110 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 113 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 116 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 119 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 122 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 125 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 128 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 131 (by norm_num) (by norm_num) (by norm_num)
  · exact late fks hx hx' (by norm_num) 134 (by norm_num) (by norm_num) (by norm_num)
