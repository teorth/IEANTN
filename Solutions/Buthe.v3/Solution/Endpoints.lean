/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Solution.Weighted

/-!
# Four integral comparisons for the weighted Büthe reduction

Use `u = log x / 2`. For the two absolute upper bounds, start at `u = 1.24`,
just before `x = 12`. For the other two, start at `u = 4.5` and `u = 8.5`,
respectively. In the latter comparisons the base value of `F` cancels.

The derivative of `F (exp (2*u))` is `exp u / (2*u^2)`. Integrating the first
50 terms of the exponential series against `1 / (2*u^2)` gives `anti u`.
The uniform error in the exponential is at most `0.001`; the integral of
`1 / (2*u^2)` over any subinterval of `[1, 15]` is less than one.
-/

open Real MeasureTheory Set
namespace Buthe.Weighted

/-- Polynomial part of the elementary primitive in the coordinate `u = log x / 2`. -/
private noncomputable def poly (u : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 48, u^(i+1) / ((i+1 : ℝ) * (Nat.factorial (i+2) : ℝ))

private noncomputable def anti (u : ℝ) : ℝ := (log u - 1/u + poly u)/2

private noncomputable def truncExp (u : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 50, u ^ i / (Nat.factorial i : ℝ)

private theorem exp_sub_truncExp {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 15) :
    exp u - truncExp u ≤ 0.001 := by
  have hx : ‖(u : ℂ)‖ / (Nat.succ 50 : ℝ) ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu]
    norm_num
    linarith
  have h : |exp u - truncExp u| ≤ |u| ^ 50 / (Nat.factorial 50 : ℝ) * 2 := by
    unfold truncExp
    convert Complex.exp_bound' hx using 1 <;> norm_cast
  rw [abs_of_nonneg hu] at h
  refine (le_abs_self _).trans (h.trans ?_)
  calc
    _ ≤ (15 : ℝ) ^ 50 / (Nat.factorial 50 : ℝ) * 2 := by gcongr
    _ ≤ 0.001 := by norm_num

private theorem deriv_poly (u : ℝ) :
    HasDerivAt poly (∑ i ∈ Finset.range 48, u ^ i / (Nat.factorial (i+2) : ℝ)) u := by
  unfold poly
  refine HasDerivAt.fun_sum (A := fun i : ℕ ↦ fun t : ℝ ↦
    t ^ (i+1) / ((i+1 : ℝ) * (Nat.factorial (i+2) : ℝ))) ?_
  intro i _
  refine ((hasDerivAt_pow (i+1) u).div_const
    ((i+1 : ℝ) * (Nat.factorial (i+2) : ℝ))).congr_deriv ?_
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  field_simp

private theorem deriv_anti {u : ℝ} (hu : 0 < u) :
    HasDerivAt anti (truncExp u / (2 * u^2)) u := by
  have ht : truncExp u =
      u^2 * (∑ i ∈ Finset.range 48, u ^ i / (Nat.factorial (i+2) : ℝ)) + u + 1 := by
    unfold truncExp
    rw [Finset.sum_range_succ' _ 49, Finset.sum_range_succ' _ 48, Finset.mul_sum]
    simp only [zero_add, pow_one, pow_zero, Nat.factorial_one, Nat.factorial_zero,
      Nat.cast_one, div_one]
    refine congrArg (fun z : ℝ ↦ z + u + 1) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [← mul_div_assoc, mul_comm (u^2), ← pow_add]
  refine ((((Real.hasDerivAt_log hu.ne').sub ((hasDerivAt_const u (1 : ℝ)).fun_div
    (hasDerivAt_id' u) hu.ne')).add (deriv_poly u)).div_const 2).congr_deriv ?_
  rw [ht]
  field_simp
  ring

private theorem deriv_F_exp {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t ↦ F (exp (2*t))) (exp u / (2 * u^2)) u := by
  have hd {x : ℝ} (hx : 1 < x) : HasDerivAt F (f x) x := by
    have hc : ∀ t ∈ Ioi (1:ℝ), ContinuousAt f t := by
      intro t ht
      have hl := log_pos ht
      have hp : 0 < t := lt_trans zero_lt_one ht
      exact continuousAt_const.div (continuous_sqrt.continuousAt.mul
        ((continuousAt_log hp.ne').pow 2)) (by positivity)
    have hi : IntervalIntegrable f volume 12 x := by
      rcases le_total 12 x with h | h
      · exact intervalIntegrable_f (by norm_num) h
      · exact (intervalIntegrable_f hx h).symm
    exact intervalIntegral.integral_hasDerivAt_right hi
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi hc _ hx) (hc _ hx)
  refine ((hd (one_lt_exp_iff.mpr (show 0 < 2*u by positivity))).comp u
    ((hasDerivAt_id' u).const_mul 2).exp).congr_deriv ?_
  simp only [f, log_exp, ← exp_half, mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
  rw [two_mul u, exp_add]
  field_simp
  ring

/-- Integrating the truncated exponential in the coordinate `u = log x / 2`
incurs an error of at most `0.001` on any subinterval of `[1, 15]`. -/
private theorem anti_bound {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) (hv : v ≤ 15) :
    F (exp (2*v)) - F (exp (2*u)) ≤ anti v - anti u + 0.001 := by
  let p := fun t ↦ anti t - 0.001 / (2*t) - F (exp (2*t))
  let p' := fun t ↦ (truncExp t + 0.001 - exp t) / (2*t^2)
  have hd (t : ℝ) (ht : t ∈ Icc u v) : HasDerivAt p (p' t) t := by
    have ht0 := zero_lt_one.trans_le (hu.trans ht.1)
    refine (((deriv_anti ht0).sub ((hasDerivAt_const t (0.001 : ℝ)).fun_div
      ((hasDerivAt_id' t).const_mul 2) (by positivity))).sub (deriv_F_exp ht0)).congr_deriv ?_
    unfold p'
    field_simp
    ring
  have hn (t : ℝ) (ht : t ∈ Icc u v) : 0 ≤ p' t := by
    have h := exp_sub_truncExp (zero_le_one.trans (hu.trans ht.1)) (ht.2.trans hv)
    exact div_nonneg (by linarith) (by positivity)
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u v)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (f' := p') (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ hn t (interior_subset ht))
  have h := hm (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv
  dsimp [p] at h
  have hu0 : 0 < u := by linarith
  have hv0 := hu0.trans_le huv
  have h₁ : 0.001 / (2*u) ≤ 0.001 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h₂ : 0 ≤ 0.001 / (2*v) := by positivity
  linarith

/-! ### Rational evaluations and elementary bounds -/

private theorem poly_base : 0.780 ≤ poly 1.24 := by
  norm_num [poly, Finset.sum_range_succ, Nat.factorial]

private theorem poly8 : poly 8 ≤ 66.229 := by
  norm_num [poly, Finset.sum_range_succ, Nat.factorial]

private theorem poly11 : poly 11 ≤ 627 := by
  norm_num [poly, Finset.sum_range_succ, Nat.factorial]

private theorem poly15 : poly 15 ≤ 17020 := by
  norm_num [poly, Finset.sum_range_succ, Nat.factorial]

private theorem poly9half : 7 ≤ poly 4.5 := by
  norm_num [poly, Finset.sum_range_succ, Nat.factorial]

private theorem poly17half : 94 ≤ poly 8.5 := by
  norm_num [poly, Finset.sum_range_succ, Nat.factorial]

private theorem F_le_F {x y : ℝ} (hx : 1 < x) (h : x ≤ y) : F x ≤ F y := by
  have hi {t : ℝ} (ht : 1 < t) : IntervalIntegrable f volume 12 t := by
    rcases le_total 12 t with h' | h'
    · exact intervalIntegrable_f (by norm_num) h'
    · exact (intervalIntegrable_f ht h').symm
  unfold F
  rw [← sub_nonneg, intervalIntegral.integral_interval_sub_left (hi (hx.trans_le h)) (hi hx)]
  exact intervalIntegral.integral_nonneg h fun t _ ↦ f_nonneg t

private theorem base_le : F (exp (2*1.24)) ≤ 0 := by
  have h : exp (2*1.24) ≤ 12 := by
    rw [← le_log_iff_exp_le (by norm_num), show (12:ℝ) = 2 * 2 * 3 by norm_num,
      log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num)]
    linarith [log_two_gt_d9, log_three_gt_d9]
  simpa [F] using F_le_F (one_lt_exp_iff.mpr (by norm_num)) h

private theorem lower_exp_nat (n : ℕ) : 2.7182818283 ^ n ≤ exp n := by
  simpa only [← exp_nat_mul, mul_one] using
    pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le n

private theorem exp_three_ge : 15 ≤ exp 3 := by
  have h := lower_exp_nat 3
  norm_num at h
  linarith

private theorem initial_le : F (exp (2*4.5)) ≤ F (exp 12 / 10) := by
  refine F_le_F (one_lt_exp_iff.mpr (by norm_num)) ?_
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 10), show (12:ℝ) = 2*4.5 + 3 by norm_num, exp_add]
  exact mul_le_mul_of_nonneg_left (by linarith [exp_three_ge]) (exp_pos _).le

private theorem terminal_le : F (exp (2*8.5)) ≤ F 36917098 := by
  refine F_le_F (one_lt_exp_iff.mpr (by norm_num)) ?_
  have h := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 17
  rw [← exp_nat_mul, mul_one] at h
  norm_num at h ⊢
  linarith

private theorem anti_base : 0.083 ≤ anti 1.24 := by
  have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 1.24)
  norm_num at h
  unfold anti
  linarith [poly_base]

private theorem anti8 : anti 8 ≤ 34.092 := by
  have h : log 8 ≤ 2.0795 := by
    rw [show (8:ℝ) = 2^3 by norm_num, log_pow]
    norm_num
    linarith [log_two_lt_d9]
  unfold anti
  linarith [poly8]

private theorem anti11 : anti 11 ≤ 315 := by
  have h : log 11 ≤ 3 := (log_le_iff_le_exp (by norm_num)).mpr (by linarith [exp_three_ge])
  unfold anti
  linarith [poly11]

private theorem anti15 : anti 15 ≤ 8512 := by
  have h : log 15 ≤ 3 := (log_le_iff_le_exp (by norm_num)).mpr exp_three_ge
  unfold anti
  linarith [poly15]

private theorem anti9half : 3.7 ≤ anti 4.5 := by
  have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 4.5)
  norm_num at h
  unfold anti
  linarith [poly9half]

private theorem anti17half : 47 ≤ anti 8.5 := by
  have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 8.5)
  norm_num at h
  unfold anti
  linarith [poly17half]

private theorem gap_le {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) (hv : v ≤ 15) :
    D (2*v) ≤ F (exp (2*u)) + anti v - anti u + 0.001 -
      2 * exp v / (2*v)^2 * (1 + 5 / (2*v)) := by
  unfold D G
  rw [log_exp, ← exp_half, show 2*v/2 = v by ring]
  linarith only [anti_bound hu huv hv]

end Buthe.Weighted

open Buthe.Weighted in
/-- The four elementary integral checks in the weighted reduction. -/
theorem endpoints : Buthe.Weighted.Endpoints := by
  have h8 : 2980 ≤ exp 8 := by
    have h := lower_exp_nat 8
    norm_num at h
    linarith
  constructor
  · have h := gap_le (u := 1.24) (v := 8) (by norm_num) (by norm_num) (by norm_num)
    rw [show (2:ℝ)*8 = 16 by norm_num] at h
    rw [show (16:ℝ)/2 = 8 by norm_num]
    linarith [base_le, anti_base, anti8]
  · have h := gap_le (u := 1.24) (v := 11) (by norm_num) (by norm_num) (by norm_num)
    rw [show (2:ℝ)*11 = 22 by norm_num] at h
    rw [show (22:ℝ)/2 = 11 by norm_num]
    have he := lower_exp_nat 11
    norm_num at he
    linarith [base_le, anti_base, anti11]
  · have h := gap_le (u := 4.5) (v := 8) (by norm_num) (by norm_num) (by norm_num)
    rw [show (2:ℝ)*8 = 16 by norm_num] at h
    linarith [initial_le, anti9half, anti8]
  · have h := gap_le (u := 8.5) (v := 15) (by norm_num) (by norm_num) (by norm_num)
    rw [show (2:ℝ)*15 = 30 by norm_num] at h
    have he := lower_exp_nat 15
    norm_num at he
    linarith [terminal_le, anti17half, anti15]
