/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard, Teddy Tennant
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.NormNum.Prime
import IEANTN.Nodes.BKLNW.v2.Conclusions
import IEANTN.Nodes.FKS2.v1.Conclusions
import IEANTN.Nodes.Buthe.v1.Conclusions
import IEANTN.Nodes.Buthe.v4.Conclusions
import IEANTN.Nodes.Dusart2010.v2.Conclusions
import IEANTN.Nodes.Dusart2010Numerics.v1.Conclusions

/-!
# Dusart 2010, Theorem 5.2, k = 2, eta = 0.05

The antitonicity lemma comes from Joshua Pinckard's `Solutions/MT.v3/Solution.lean`.
Instead of using BKLNW Corollary 5.1, weight the elementary ψ - θ estimate separately.
-/

namespace Dusart2010.v2

open IEANTN Real

private theorem pow_mul_exp_neg_antitone {k : ℕ} {c a : ℝ}
    (hc : 0 < c) (ha : 0 ≤ a) (hka : (k : ℝ) ≤ c * a) :
    AntitoneOn (fun t : ℝ ↦ t ^ k * Real.exp (-c * t)) (Set.Ici a) := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ k * Real.exp (-c * s))
      ((k : ℝ) * t ^ (k - 1) * Real.exp (-c * t) + t ^ k * (Real.exp (-c * t) * (-c))) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ k) ((k : ℝ) * t ^ (k - 1)) t := by
      simpa using hasDerivAt_pow k t
    have hlin : HasDerivAt (fun s : ℝ ↦ -c * s) (-c) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-c)
    exact h1.mul ((Real.hasDerivAt_exp (-c * t)).comp t hlin)
  refine antitoneOn_of_deriv_nonpos (convex_Ici _)
    ((continuous_pow k).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  rw [interior_Ici] at ht; rw [(hd t).deriv]
  have hta : a < t := Set.mem_Ioi.mp ht
  have ht0 : 0 < t := lt_of_le_of_lt ha hta
  rcases k with _ | k
  · simp only [pow_zero, Nat.cast_zero, zero_mul, one_mul, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  · rw [Nat.add_sub_cancel, show ((k + 1 : ℕ) : ℝ) * t ^ k * Real.exp (-c * t) +
        t ^ (k + 1) * (Real.exp (-c * t) * (-c)) =
        t ^ k * (((k + 1 : ℕ) : ℝ) - c * t) * Real.exp (-c * t) by rw [pow_succ]; ring]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith)) (Real.exp_pos _).le

private theorem exp_log_half {x : ℝ} (h : 0 < x) : exp (-(1/2) * log x) = (√x)⁻¹ := by
  rw [neg_mul, exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos h, mul_comm]

/-- Weight the two errors separately: the elementary ψ - θ bound in Mathlib
is sufficient since `t³ exp(-t/2)` is already small and decreasing at 40. -/
private theorem table8_range (htab : BKLNW.v2.table8_psi_bound_above)
    {x : ℝ} (hx1 : exp 40 ≤ x) (hx2 : x ≤ exp 1450) : Eθ x * log x ^ 2 < 0.05 := by
  have hxpos : 0 < x := (exp_pos _).trans_le hx1
  have hxlog : 40 ≤ log x := (le_log_iff_exp_le hxpos).mpr hx1
  have hxlog' : log x ≤ 1450 := (log_le_iff_le_exp hxpos).mpr hx2
  have hlog : 0 < log x := by linarith
  have hpsi : |Chebyshev.psi x - x| ≤ 1.93378e-8 * x :=
    htab ((40 : ℕ), (1.93378e-8 : ℝ)) (by simp [BKLNW.v1.table8]) x
      (by simpa using hx1) (le_trans hx2 (Real.exp_le_exp.mpr (by norm_num)))
  have hdiff := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log
    ((Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 40)).trans hx1)
  have habs : |Chebyshev.theta x - x| ≤ 1.93378e-8 * x + 2 * √x * log x := by
    rw [show Chebyshev.theta x - x = (Chebyshev.psi x - x) -
      (Chebyshev.psi x - Chebyshev.theta x) by ring]
    exact (abs_sub _ _).trans (add_le_add hpsi hdiff)
  have hanti := pow_mul_exp_neg_antitone (k := 3) (c := 1/2) (a := 40)
    (by norm_num) (by norm_num) (by norm_num)
  have he : exp (-(1/2) * 40) ≤ (2.7 : ℝ)⁻¹ ^ 20 := by
    rw [show exp (-(1/2) * 40) = (exp 1)⁻¹ ^ 20 by rw [inv_pow, ← exp_nat_mul, ← exp_neg]; norm_num]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])) _
  unfold Eθ
  calc
    _ ≤ (1.93378e-8 * x + 2 * √x * log x) / x * log x ^ 2 := by gcongr
    _ = 1.93378e-8 * log x ^ 2 + 2 * (log x ^ 3 * exp (-(1/2) * log x)) := by
      rw [exp_log_half hxpos]
      have hs := Real.sqrt_pos.mpr hxpos
      field_simp
      ring_nf
      rw [Real.sq_sqrt hxpos.le]
    _ ≤ 1.93378e-8 * 1450 ^ 2 + 2 * (40 ^ 3 * exp (-(1/2) * 40)) := by
      apply add_le_add
      · gcongr
      exact mul_le_mul_of_nonneg_left (hanti (le_refl (40 : ℝ)) hxlog hxlog) (by norm_num)
    _ ≤ 1.93378e-8 * 1450 ^ 2 + 2 * (40 ^ 3 * ((2.7 : ℝ)⁻¹ ^ 20)) := by gcongr
    _ < 0.05 := by norm_num

private theorem fks_range (hfks : FKS2.v1.corollary_14) {x : ℝ} (hx : exp 1450 ≤ x) :
    Eθ x * log x ^ 2 < 0.05 := by
  have hx2 : (2 : ℝ) ≤ x := le_trans Real.exp_one_gt_two.le
    (le_trans (exp_le_exp.mpr (by norm_num)) hx)
  have hL : (1450 : ℝ) ≤ log x := (le_log_iff_exp_le (by linarith : 0 < x)).mpr hx
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hfks x hx2) (sq_nonneg _)) ?_
  unfold admissibleBound
  set R : ℝ := 5.5666305
  set u := √(log x / R)
  have hR : 0 < R := by unfold R; norm_num
  have hdiv : 0 < log x / R := div_pos (by linarith) hR
  have hu : 16 ≤ u := by
    rw [Real.le_sqrt (by norm_num) hdiv.le, le_div_iff₀ hR]
    unfold R; linarith
  have hp : (log x / R) ^ ((3 : ℝ) / 2) = u ^ 3 := by
    rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hdiv,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    exact (congrArg (· * u) (Real.sq_sqrt hdiv.le).symm).trans (by ring)
  have hL' : log x = u ^ 2 * R := by rw [Real.sq_sqrt hdiv.le, div_mul_cancel₀ _ hR.ne']
  rw [hp, ← Real.sqrt_eq_rpow]
  change 121.0961 * u ^ 3 * exp (-2 * u) * log x ^ 2 < 0.05
  have hanti := pow_mul_exp_neg_antitone (k := 7) (c := 2) (a := 16)
    (by norm_num) (by norm_num) (by norm_num)
  have he : exp (-2 * 16) ≤ (2.7 : ℝ)⁻¹ ^ 32 := by
    rw [show exp (-2 * 16) = (exp 1)⁻¹ ^ 32 by rw [inv_pow, ← exp_nat_mul, ← exp_neg]; norm_num]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])) _
  calc
    _ = 121.0961 * R ^ 2 * (u ^ 7 * exp (-2 * u)) := by rw [hL']; ring
    _ ≤ 121.0961 * R ^ 2 * (16 ^ 7 * exp (-2 * 16)) :=
      mul_le_mul_of_nonneg_left (hanti (le_refl (16 : ℝ)) hu hu) (by positivity)
    _ ≤ 121.0961 * R ^ 2 * (16 ^ 7 * ((2.7 : ℝ)⁻¹ ^ 32)) := by gcongr
    _ < 0.05 := by unfold R; norm_num

private theorem log_cutoff_le : log 201182287 ≤ (19.1197219575 : ℝ) := by
  rw [log_le_iff_le_exp (by norm_num : (0 : ℝ) < 201182287),
    show (19.1197219575 : ℝ) = 19 + 0.1197219575 by norm_num, exp_add]
  have he19 : (2.7182818283 : ℝ) ^ 19 ≤ exp 19 := by
    rw [show (19 : ℝ) = (19 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.1197219575) 8
  refine le_trans ?_ (mul_le_mul he19 he (by positivity) (exp_pos 19).le)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem buthe_comparison {x : ℝ} (hx : 201182287 ≤ x) :
    1.94 * √x < 0.05 * x / log x ^ 2 := by
  have hxpos : 0 < x := by linarith
  have h4 : 4 ≤ log 201182287 := by
    rw [le_log_iff_exp_le (by norm_num : (0 : ℝ) < 201182287)]
    rw [show exp 4 = exp 1 ^ 4 by rw [← exp_nat_mul]; norm_num]
    exact le_trans (pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_three.le _) (by norm_num)
  have hlog := log_le_log (by norm_num : (0 : ℝ) < 201182287) hx
  have hanti := pow_mul_exp_neg_antitone (k := 2) (c := 1/2) (a := 4)
    (by norm_num) (by norm_num) (by norm_num)
  have h := hanti h4 (h4.trans hlog) hlog
  dsimp only at h
  rw [exp_log_half hxpos, exp_log_half (by norm_num), ← div_eq_mul_inv, ← div_eq_mul_inv] at h
  have hbase : 1.94 * log 201182287 ^ 2 < 0.05 * √201182287 := by
    calc
      _ ≤ 1.94 * (19.1197219575 : ℝ) ^ 2 := by gcongr; linarith [log_cutoff_le]
      _ < _ := by rw [← div_lt_iff₀' (by norm_num : (0 : ℝ) < 0.05),
                    Real.lt_sqrt (by norm_num)]; norm_num
  have hs := Real.sqrt_pos.mpr hxpos
  have h1 := (div_le_div_iff₀ hs (by positivity)).mp h
  have h2 : 1.94 * log x ^ 2 < 0.05 * √x := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ √(201182287 : ℝ) by positivity)
    nlinarith only [h1, mul_lt_mul_of_pos_right hbase hs]
  have hxlog : 0 < log x := by linarith
  rw [lt_div_iff₀ (by positivity : 0 < log x ^ 2)]
  nlinarith only [mul_lt_mul_of_pos_right h2 hs, Real.sq_sqrt hxpos.le]

private theorem exp40_le : exp 40 ≤ 10 ^ 19 := by
  rw [show exp 40 = exp 1 ^ 40 by rw [← exp_nat_mul]; norm_num]
  exact le_trans (pow_le_pow_left₀ (exp_pos _).le
    (show exp 1 ≤ 2.72 by linarith [Real.exp_one_lt_d9]) _) (by norm_num)

/-- Büthe takes over at the first integer where the 1.94 bound is sufficient.
Table 8 with b = 40 covers the whole remaining range up to the FKS estimate. -/
private theorem large_range
    (hupper : Buthe.v4.theorem_2_theta) (hlower : Buthe.v1.theorem_2_theta_lower)
    (htab : BKLNW.v2.table8_psi_bound_above)
    (hfks : FKS2.v1.corollary_14) {x : ℝ} (hx : 201182287 ≤ x) :
    |Chebyshev.theta x - x| < 0.05 * x / log x ^ 2 := by
  rcases le_total x (exp 40) with hx40 | hx40
  · have hpos := hlower x (by linarith) (hx40.trans exp40_le)
    rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.sqrt_nonneg x] : 0 ≤ x - Chebyshev.theta x)]
    exact lt_of_le_of_lt (hupper x (by linarith) (hx40.trans exp40_le)) (buthe_comparison hx)
  have hpos : 0 < x := by linarith
  have hlog : 0 < log x := log_pos (by linarith)
  have herr : Eθ x * log x ^ 2 < 0.05 := by
    rcases le_total x (exp 1450) with hx1450 | hx1450
    · exact table8_range htab hx40 hx1450
    exact fks_range hfks hx1450
  unfold Eθ at herr
  rw [div_mul_eq_mul_div, div_lt_iff₀ hpos] at herr
  exact (lt_div_iff₀ (by positivity : 0 < log x ^ 2)).mpr herr

private theorem cutoff_prime : Nat.Prime 201182287 := by norm_num

/-- Only left limits at primes need checking. Since the cutoff itself is prime, no
additional endpoint is needed. Strictness follows from `x < p` and positivity of θ. -/
private theorem before_cutoff
    (hcheck : ∀ p : ℕ, p.Prime → 122568683 < p → p ≤ 201182287 →
      (p : ℝ) - Chebyshev.theta (↑(p - 1 : ℕ)) ≤ 0.05 * p / log p ^ 2)
    {x : ℝ} (hx : 122568683 ≤ x) (hcut : x < 201182287) :
    x - Chebyshev.theta x < 0.05 * x / log x ^ 2 := by
  have hxpos : 0 < x := by linarith
  have hmax : ⌊x⌋₊ < 201182287 := (Nat.floor_lt hxpos.le).mpr (by simpa using hcut)
  have hex : ∃ p : ℕ, ⌊x⌋₊ < p ∧ p.Prime := ⟨_, hmax, cutoff_prime⟩
  let p := Nat.find hex
  have hmax' : p ≤ 201182287 := Nat.find_min' hex ⟨hmax, cutoff_prime⟩
  obtain ⟨hfloor, hp⟩ : ⌊x⌋₊ < p ∧ p.Prime := Nat.find_spec hex
  have hxp : x < (p : ℝ) := (Nat.floor_lt hxpos.le).mp hfloor
  have hp0 : 0 < (p : ℝ) := hxpos.trans hxp
  have hθ : Chebyshev.theta x = Chebyshev.theta ↑(p - 1 : ℕ) := by
    rw [Chebyshev.theta_eq_theta_coe_floor, Chebyshev.theta_eq_sum_primesLE_log,
      Chebyshev.theta_eq_sum_primesLE_log]
    have hset : Nat.primesLE ⌊x⌋₊ = Nat.primesLE (p - 1) := by
      ext q
      rw [Nat.mem_primesLE, Nat.mem_primesLE]
      refine ⟨fun h ↦ ⟨by omega, h.2⟩, fun h ↦ ⟨?_, h.2⟩⟩
      by_contra! hq
      have : p ≤ q := Nat.find_min' hex ⟨hq, h.2⟩
      omega
    rw [hset]
  have hmin : 122568683 < p := by exact_mod_cast hx.trans_lt hxp
  have h := hcheck p hp hmin hmax'
  rw [← hθ] at h
  have hlog := log_pos (show 1 < x by linarith)
  have hr : 1 - Chebyshev.theta x / p ≤ 0.05 / log p ^ 2 := by
    rw [← div_self hp0.ne', ← sub_div, div_le_iff₀ hp0]
    rwa [div_mul_eq_mul_div]
  have hr' : 1 - Chebyshev.theta x / x < 0.05 / log x ^ 2 := by
    calc
      _ < 1 - Chebyshev.theta x / p := sub_lt_sub_left
        (div_lt_div_of_pos_left (Chebyshev.theta_pos (by linarith)) hxpos hxp) _
      _ ≤ _ := hr.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ hlog.le (log_le_log hxpos hxp.le) _))
  rw [← div_self hxpos.ne', ← sub_div,
    div_lt_iff₀ hxpos, div_mul_eq_mul_div] at hr'
  exact hr'

/-- Reduction to a one-sided finite check in addition to the existing analytic bounds. -/
theorem challenge_theorem_5_2_k2_005
    (buthe_v4_theorem_2_theta : Buthe.v4.theorem_2_theta)
    (buthe_v1_theorem_2_theta_lower : Buthe.v1.theorem_2_theta_lower)
    (bklnw_v2_table8_psi_bound_above : BKLNW.v2.table8_psi_bound_above)
    (fks2_v1_corollary_14 : FKS2.v1.corollary_14)
    (dusart2010numerics_v1_endpoints : Dusart2010Numerics.v1.endpoints) :
    Dusart2010.v2.theorem_5_2_k2_005 := by
  intro x hx
  rcases lt_or_ge x 201182287 with hcut | hcut
  · have hpos := buthe_v1_theorem_2_theta_lower x (by linarith) (by linarith)
    rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.sqrt_nonneg x] : 0 ≤ x - Chebyshev.theta x)]
    exact before_cutoff dusart2010numerics_v1_endpoints hx hcut
  exact large_range buthe_v4_theorem_2_theta buthe_v1_theorem_2_theta_lower
    bklnw_v2_table8_psi_bound_above fks2_v1_corollary_14 hcut

end Dusart2010.v2
