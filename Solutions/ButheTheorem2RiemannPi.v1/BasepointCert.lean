/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import Stieltjes
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv

/-!
# Certified basepoint bounds at `a = 100` and `G₃` integral bound for `ButheTheorem2RiemannPi.v1`

Establishes:
* `abs_C100_le_one`:
  `|li 100 - riemannPrimeCounting 100 - (100 - Chebyshev.psi 100) / Real.log 100| ≤ 1`,
  combining:
  - `0.94 ≤ ∫ t in Ioc 0 2, g t ≤ 1.28` from antitonicity of `g(t) = 1/log t - 1/(t - 1)`,
  - `28.95 ≤ Li 100 ≤ 29.30` from midpoint (lower) and trapezoid (upper) quadrature of `1 / log t`,
  - `riemannPrimeCounting 100 = 428 / 15` (exact),
  - `93.5 ≤ Chebyshev.psi 100 ≤ 94.5` (from `2^135 ≤ ∏_{p^k ≤ 100} p ≤ 2^136`).
* `integral_100_le_G3`:
  `∫ t in (100 : ℝ)..x, 1 / (Real.sqrt t * (Real.log t) ^ 2) ≤ G3 x` for all `x ≥ exp 16`,
  via substitution `t = exp u`, convexity of `u ↦ exp (u / 2) / u ^ 2`, and a 12-knot trapezoid
  upper bound `≤ 33.26 ≤ 33.47 ≤ G3 (exp 16)`.
-/

namespace ButheTheorem2RiemannPiSol

open Real MeasureTheory Set Filter Topology IEANTN

/-! ### Elementary `log` and `exp` Taylor bounds -/

theorem log_one_add_ge {r : ℝ} (hr : 0 ≤ r) :
    r - r ^ 2 / 2 + r ^ 3 / 3 - r ^ 4 / 4 ≤ log (1 + r) := by
  let h : ℝ → ℝ := fun s => log (1 + s) - (s - s ^ 2 / 2 + s ^ 3 / 3 - s ^ 4 / 4)
  have hderiv : ∀ s : ℝ, 0 ≤ s → HasDerivAt h (s ^ 4 / (1 + s)) s := by
    intro s hs
    have hpos : (0 : ℝ) < 1 + s := by linarith
    have h1 : HasDerivAt (fun t : ℝ => log (1 + t)) ((1 + s)⁻¹ * 1) s :=
      (Real.hasDerivAt_log hpos.ne').comp s ((hasDerivAt_id s).const_add 1)
    have h2 : HasDerivAt (fun t : ℝ => t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4)
        (1 - s + s ^ 2 - s ^ 3) s := by
      have := (((hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2)).add
        ((hasDerivAt_pow 3 s).div_const 3)).sub ((hasDerivAt_pow 4 s).div_const 4)
      refine this.congr_deriv ?_; ring
    refine (h1.sub h2).congr_deriv ?_
    field_simp; ring
  have hmono : MonotoneOn h (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · intro s hs
      have hpos : (0 : ℝ) < 1 + s := by linarith [mem_Ici.mp hs]
      exact ((continuousAt_log hpos.ne').comp (by fun_prop)).sub (by fun_prop) |>.continuousWithinAt
    · intro s hs
      exact (hderiv s (mem_Ici.mp (interior_subset hs))).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs0 : 0 ≤ s := mem_Ici.mp (interior_subset hs)
      rw [(hderiv s hs0).deriv]
      have : (0 : ℝ) < 1 + s := by linarith
      positivity
  have h0 := hmono (show (0 : ℝ) ∈ Ici 0 by simp) (mem_Ici.mpr hr) hr
  simp only [h, add_zero, log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at h0
  linarith

theorem log_one_add_le {r : ℝ} (hr : 0 ≤ r) :
    log (1 + r) ≤ r - r ^ 2 / 2 + r ^ 3 / 3 := by
  let h : ℝ → ℝ := fun s => (s - s ^ 2 / 2 + s ^ 3 / 3) - log (1 + s)
  have hderiv : ∀ s : ℝ, 0 ≤ s → HasDerivAt h (s ^ 3 / (1 + s)) s := by
    intro s hs
    have hpos : (0 : ℝ) < 1 + s := by linarith
    have h1 : HasDerivAt (fun t : ℝ => log (1 + t)) ((1 + s)⁻¹ * 1) s :=
      (Real.hasDerivAt_log hpos.ne').comp s ((hasDerivAt_id s).const_add 1)
    have h2 : HasDerivAt (fun t : ℝ => t - t ^ 2 / 2 + t ^ 3 / 3)
        (1 - s + s ^ 2) s := by
      have := ((hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2)).add
        ((hasDerivAt_pow 3 s).div_const 3)
      refine this.congr_deriv ?_; ring
    refine (h2.sub h1).congr_deriv ?_
    field_simp; ring
  have hmono : MonotoneOn h (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · intro s hs
      have hpos : (0 : ℝ) < 1 + s := by linarith [mem_Ici.mp hs]
      exact (ContinuousAt.sub (by fun_prop)
        ((continuousAt_log hpos.ne').comp (by fun_prop))).continuousWithinAt
    · intro s hs
      exact (hderiv s (mem_Ici.mp (interior_subset hs))).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs0 : 0 ≤ s := mem_Ici.mp (interior_subset hs)
      rw [(hderiv s hs0).deriv]
      have : (0 : ℝ) < 1 + s := by linarith
      positivity
  have h0 := hmono (show (0 : ℝ) ∈ Ici 0 by simp) (mem_Ici.mpr hr) hr
  simp only [h, add_zero, log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at h0
  linarith

theorem log_ge_of_dyadic_lo {t : ℝ} (m : ℕ) {r c : ℝ}
    (hr : 0 ≤ r) (ht : t = (2 : ℝ) ^ m * (1 + r))
    (hc : c ≤ (m : ℝ) * 0.6931471803 + (r - r ^ 2 / 2 + r ^ 3 / 3 - r ^ 4 / 4)) :
    c ≤ log t := by
  rw [ht, log_mul (by positivity) (by linarith), log_pow]
  have h1 : (m : ℝ) * 0.6931471803 ≤ (m : ℝ) * log 2 :=
    mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg m)
  linarith [log_one_add_ge hr]

theorem log_ge_of_dyadic_hi {t : ℝ} (m : ℕ) {s c : ℝ}
    (hs : 0 ≤ s) (ht : t = (2 : ℝ) ^ (m + 1) / (1 + s))
    (hc : c ≤ ((m + 1 : ℕ) : ℝ) * 0.6931471803 - (s - s ^ 2 / 2 + s ^ 3 / 3)) :
    c ≤ log t := by
  rw [ht, log_div (by positivity) (by linarith), log_pow]
  have h1 : ((m + 1 : ℕ) : ℝ) * 0.6931471803 ≤ ((m + 1 : ℕ) : ℝ) * log 2 :=
    mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg _)
  linarith [log_one_add_le hs]

theorem log_le_of_dyadic_lo {t : ℝ} (m : ℕ) {r c : ℝ}
    (hr : 0 ≤ r) (ht : t = (2 : ℝ) ^ m * (1 + r))
    (hc : (m : ℝ) * 0.6931471808 + (r - r ^ 2 / 2 + r ^ 3 / 3) ≤ c) :
    log t ≤ c := by
  rw [ht, log_mul (by positivity) (by linarith), log_pow]
  have h1 : (m : ℝ) * log 2 ≤ (m : ℝ) * 0.6931471808 :=
    mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg m)
  linarith [log_one_add_le hr]

theorem log_le_of_dyadic_hi {t : ℝ} (m : ℕ) {s c : ℝ}
    (hs : 0 ≤ s) (ht : t = (2 : ℝ) ^ (m + 1) / (1 + s))
    (hc : ((m + 1 : ℕ) : ℝ) * 0.6931471808 - (s - s ^ 2 / 2 + s ^ 3 / 3 - s ^ 4 / 4) ≤ c) :
    log t ≤ c := by
  rw [ht, log_div (by positivity) (by linarith), log_pow]
  have h1 : ((m + 1 : ℕ) : ℝ) * log 2 ≤ ((m + 1 : ℕ) : ℝ) * 0.6931471808 :=
    mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg _)
  linarith [log_one_add_ge hs]

theorem exp_le_pow_nat (n : ℕ) : Real.exp (n : ℝ) ≤ (2.7182818286 : ℝ) ^ n := by
  have heq : Real.exp (n : ℝ) = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
  rw [heq]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le n

theorem exp_ge_pow_nat (n : ℕ) : (2.7182818283 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
  have heq : Real.exp (n : ℝ) = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
  rw [heq]
  exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le n

theorem exp_le_taylor5_unit {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Real.exp r ≤ 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 100 := by
  have hbd := Real.exp_bound (x := r) (n := 5) (by rw [abs_of_nonneg hr0]; exact hr1) (by norm_num)
  have hle := (abs_sub_le_iff.mp hbd).1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hle
  simp only [Nat.factorial] at hle
  rw [abs_of_nonneg hr0] at hle
  norm_num at hle
  linarith

theorem exp_split_le {x c : ℝ} (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hx : x = (n : ℝ) + r)
    (hc : (2.7182818286 : ℝ) ^ n * (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 100) ≤ c) :
    Real.exp x ≤ c := by
  rw [hx, Real.exp_add]
  have h1 := exp_le_pow_nat n
  have h2 := exp_le_taylor5_unit hr0 hr1
  exact (mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)).trans hc

/-! ### Two-sided bound `0.94 ≤ ∫₀² g ≤ 1.28` -/

private lemma log_ge_rational_ge_one {t : ℝ} (ht : 1 ≤ t) :
    2 * (t - 1) / (t + 1) ≤ log t := by
  let h : ℝ → ℝ := fun u => log u - 2 * (u - 1) / (u + 1)
  have hderiv : ∀ u : ℝ, 1 ≤ u → HasDerivAt h ((u - 1) ^ 2 / (u * (u + 1) ^ 2)) u := by
    intro u hu
    have h1 := Real.hasDerivAt_log (show u ≠ 0 by linarith)
    have h2 : HasDerivAt (fun v : ℝ => 2 * (v - 1) / (v + 1)) (4 / (u + 1) ^ 2) u := by
      have := (((hasDerivAt_id u).sub_const 1).const_mul 2).div
        ((hasDerivAt_id u).add_const 1) (by change u + 1 ≠ 0; linarith)
      refine this.congr_deriv ?_; simp only [id_eq]; ring
    refine (h1.sub h2).congr_deriv ?_
    have : u + 1 ≠ 0 := by linarith
    have : u ≠ 0 := by linarith
    field_simp; ring
  have hmono : MonotoneOn h (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · intro u hu
      have hu1 : 1 ≤ u := mem_Ici.mp hu
      exact ((continuousAt_log (by linarith)).sub
        ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
          (continuousAt_id.add continuousAt_const) (by change u + 1 ≠ 0; linarith))).continuousWithinAt
    · intro u hu
      exact (hderiv u (mem_Ici.mp (interior_subset hu))).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu1 : 1 ≤ u := mem_Ici.mp (interior_subset hu)
      rw [(hderiv u hu1).deriv]
      have : (0 : ℝ) < u := by linarith
      have : (0 : ℝ) < u + 1 := by linarith
      positivity
  have h0 := hmono (show (1 : ℝ) ∈ Ici 1 by simp) (mem_Ici.mpr ht) ht
  simp only [h, log_one, sub_self, mul_zero, zero_div] at h0
  linarith

private lemma two_log_le_sub_inv {s : ℝ} (hs : 1 ≤ s) : 2 * log s ≤ s - s⁻¹ := by
  let q : ℝ → ℝ := fun t => t - t⁻¹ - 2 * log t
  have hderiv : ∀ t : ℝ, 1 ≤ t → HasDerivAt q ((1 - t⁻¹) ^ 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith
    have h1 := (hasDerivAt_id t).sub (hasDerivAt_inv ht0)
    have h2 := (Real.hasDerivAt_log ht0).const_mul 2
    refine (h1.sub h2).congr_deriv ?_
    field_simp; ring
  have hmono : MonotoneOn q (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · intro t ht
      have ht0 : (0 : ℝ) < t := by linarith [mem_Ici.mp ht]
      exact ((continuousAt_id.sub (continuousAt_inv₀ ht0.ne')).sub
        (continuousAt_const.mul (continuousAt_log ht0.ne'))).continuousWithinAt
    · intro t ht
      exact (hderiv t (mem_Ici.mp (interior_subset ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t (mem_Ici.mp (interior_subset ht))).deriv]
      positivity
  have h0 := hmono (show (1 : ℝ) ∈ Ici 1 by simp) (mem_Ici.mpr hs) hs
  simp only [q, inv_one, sub_self, log_one, mul_zero] at h0
  linarith

private lemma mul_sq_log_le_sq_sub {t : ℝ} (ht : 0 < t) : t * (log t) ^ 2 ≤ (t - 1) ^ 2 := by
  rcases le_or_gt 1 t with h1 | h1
  · set s := √t
    have hs1 : 1 ≤ s := by simpa [s] using Real.sqrt_le_sqrt h1
    have hs0 : 0 < s := by linarith
    have hsq : s ^ 2 = t := sq_sqrt ht.le
    have hlog : log t = 2 * log s := by rw [← hsq, log_pow]; norm_num
    have h2 := two_log_le_sub_inv hs1
    have hmul : s * (2 * log s) ≤ s * (s - s⁻¹) := mul_le_mul_of_nonneg_left h2 hs0.le
    have hsimp : s * (s - s⁻¹) = t - 1 := by
      have : s * (s - s⁻¹) = s ^ 2 - 1 := by field_simp
      rw [this, hsq]
    rw [hsimp] at hmul
    have hsq2 : (s * (2 * log s)) ^ 2 ≤ (t - 1) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hs0.le (mul_nonneg (by norm_num) (log_nonneg hs1))) hmul 2
    rw [hlog]
    calc t * (2 * log s) ^ 2 = (s * (2 * log s)) ^ 2 := by rw [← hsq]; ring
      _ ≤ (t - 1) ^ 2 := hsq2
  · have hinv : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr h1.le
    set s := √(t⁻¹)
    have hs1 : 1 ≤ s := by simpa [s] using Real.sqrt_le_sqrt hinv
    have hs0 : 0 < s := by linarith
    have hsq : s ^ 2 = t⁻¹ := sq_sqrt (inv_pos.mpr ht).le
    have hlog : log (t⁻¹) = 2 * log s := by rw [← hsq, log_pow]; norm_num
    have h2 := two_log_le_sub_inv hs1
    have hmul : s * (2 * log s) ≤ s * (s - s⁻¹) := mul_le_mul_of_nonneg_left h2 hs0.le
    have hsimp : s * (s - s⁻¹) = t⁻¹ - 1 := by
      have : s * (s - s⁻¹) = s ^ 2 - 1 := by field_simp
      rw [this, hsq]
    rw [hsimp] at hmul
    have hsq2 : (s * (2 * log s)) ^ 2 ≤ (t⁻¹ - 1) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hs0.le (mul_nonneg (by norm_num) (log_nonneg hs1))) hmul 2
    have hlogt : log t ^ 2 = (2 * log s) ^ 2 := by rw [← hlog, log_inv, neg_sq]
    have hmul_t : t ^ 2 * (t⁻¹ * (2 * log s) ^ 2) ≤ t ^ 2 * (t⁻¹ - 1) ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc t⁻¹ * (2 * log s) ^ 2 = (s * (2 * log s)) ^ 2 := by rw [← hsq]; ring
        _ ≤ (t⁻¹ - 1) ^ 2 := hsq2
    rw [hlogt]
    have hlhs : t ^ 2 * (t⁻¹ * (2 * log s) ^ 2) = t * (2 * log s) ^ 2 := by field_simp
    have hrhs : t ^ 2 * (t⁻¹ - 1) ^ 2 = (t - 1) ^ 2 := by field_simp; ring
    linarith

private lemma hasDerivAt_g {t : ℝ} (ht0 : 0 < t) (ht1 : t ≠ 1) :
    HasDerivAt g (1 / (t - 1) ^ 2 - 1 / (t * log t ^ 2)) t := by
  have hlog : log t ≠ 0 := by
    rcases lt_or_gt_of_ne ht1 with h | h
    · exact (log_neg ht0 h).ne
    · exact (log_pos h).ne'
  have hsub : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
  have h1 : HasDerivAt (fun u : ℝ => 1 / log u) (-1 / (t * log t ^ 2)) t := by
    have := (hasDerivAt_const t (1 : ℝ)).div (Real.hasDerivAt_log ht0.ne') hlog
    refine this.congr_deriv ?_; field_simp; ring
  have h2 : HasDerivAt (fun u : ℝ => 1 / (u - 1)) (-1 / (t - 1) ^ 2) t := by
    have := (hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id t).sub_const 1) hsub
    refine this.congr_deriv ?_; simp only [id_eq]; ring
  refine (h1.sub h2).congr_deriv ?_; ring

private lemma g_antitoneOn_Ioo : AntitoneOn g (Ioo 0 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 1) ?_ ?_ ?_
  · intro t ht
    exact (hasDerivAt_g ht.1 ht.2.ne).continuousAt.continuousWithinAt
  · intro t ht
    have ht' := interior_subset ht
    exact (hasDerivAt_g ht'.1 ht'.2.ne).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' := interior_subset ht
    rw [(hasDerivAt_g ht'.1 ht'.2.ne).deriv]
    have hmul := mul_sq_log_le_sq_sub ht'.1
    have hlog2 : 0 < t * log t ^ 2 := mul_pos ht'.1 (sq_pos_of_neg (log_neg ht'.1 ht'.2))
    have hsub2 : 0 < (t - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ht'.2.ne)
    have := one_div_le_one_div_of_le hlog2 hmul
    linarith

private lemma g_antitoneOn_Ioi : AntitoneOn g (Ioi 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 1) ?_ ?_ ?_
  · intro t ht
    exact (hasDerivAt_g (by linarith [mem_Ioi.mp ht]) (ne_of_gt ht)).continuousAt.continuousWithinAt
  · intro t ht
    have ht' : 1 < t := interior_subset ht
    exact (hasDerivAt_g (by linarith) (ne_of_gt ht')).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' : 1 < t := interior_subset ht
    rw [(hasDerivAt_g (by linarith) (ne_of_gt ht')).deriv]
    have hmul := mul_sq_log_le_sq_sub (by linarith : 0 < t)
    have hlog2 : 0 < t * log t ^ 2 := mul_pos (by linarith) (sq_pos_of_pos (log_pos ht'))
    have := one_div_le_one_div_of_le hlog2 hmul
    linarith

private lemma g_le_half_of_gt_one {t : ℝ} (ht : 1 < t) : g t ≤ 1 / 2 := by
  have hlog_ge := log_ge_rational_ge_one ht.le
  have hlog_pos : 0 < log t := log_pos ht
  have ht1 : 0 < t - 1 := by linarith
  have hmul : 2 * (t - 1) ≤ log t * (t + 1) :=
    (div_le_iff₀ (by linarith : (0 : ℝ) < t + 1)).mp hlog_ge
  unfold g
  rw [div_sub_div _ _ hlog_pos.ne' ht1.ne', div_le_div_iff₀ (mul_pos hlog_pos ht1) (by norm_num)]
  nlinarith

private lemma half_le_g_of_lt_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : 1 / 2 ≤ g t := by
  have hinv : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr ht1
  have hlog_ge := log_ge_rational_ge_one hinv.le
  have hlog_inv_pos : 0 < log t⁻¹ := log_pos hinv
  have hlog_neg : log t = -log t⁻¹ := by rw [log_inv, neg_neg]
  have hmul : 2 * (1 - t) ≤ log t⁻¹ * (1 + t) := by
    have h1 : 2 * (t⁻¹ - 1) / (t⁻¹ + 1) = 2 * (1 - t) / (1 + t) := by
      have : t ≠ 0 := ht0.ne'
      have : t⁻¹ + 1 ≠ 0 := by positivity
      have : 1 + t ≠ 0 := by linarith
      field_simp
    rw [h1] at hlog_ge
    exact (div_le_iff₀ (by linarith : (0 : ℝ) < 1 + t)).mp hlog_ge
  have hga : g t = 1 / (1 - t) - 1 / log t⁻¹ := by
    unfold g
    rw [hlog_neg]
    have : t - 1 ≠ 0 := by linarith
    have : 1 - t ≠ 0 := by linarith
    have : log t⁻¹ ≠ 0 := hlog_inv_pos.ne'
    field_simp; ring
  rw [hga, div_sub_div _ _ (by linarith : (1 - t) ≠ 0) hlog_inv_pos.ne',
    div_le_div_iff₀ (by norm_num) (mul_pos (by linarith) hlog_inv_pos)]
  nlinarith

private lemma integral_g_Ioc_bounds {a b m M : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hm : ∀ t ∈ Ioo a b, m ≤ g t) (hM : ∀ t ∈ Ioo a b, g t ≤ M) :
    (b - a) * m ≤ ∫ t in Ioc a b, g t ∧ ∫ t in Ioc a b, g t ≤ (b - a) * M := by
  have hint : IntegrableOn g (Ioc a b) :=
    (integrableOn_g b).mono_set (Ioc_subset_Ioc_left ha)
  have hcm : IntegrableOn (fun _ : ℝ => m) (Ioc a b) := integrableOn_const (by simp)
  have hcM : IntegrableOn (fun _ : ℝ => M) (Ioc a b) := integrableOn_const (by simp)
  have hmeas : volume.restrict (Ioc a b) {b} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton b)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  have hae_m : ∀ᵐ t ∂(volume.restrict (Ioc a b)), m ≤ g t := by
    filter_upwards [compl_mem_ae_iff.mpr hmeas, self_mem_ae_restrict measurableSet_Ioc] with t hne ht
    exact hm t ⟨ht.1, lt_of_le_of_ne ht.2 (by simpa using hne)⟩
  have hae_M : ∀ᵐ t ∂(volume.restrict (Ioc a b)), g t ≤ M := by
    filter_upwards [compl_mem_ae_iff.mpr hmeas, self_mem_ae_restrict measurableSet_Ioc] with t hne ht
    exact hM t ⟨ht.1, lt_of_le_of_ne ht.2 (by simpa using hne)⟩
  constructor
  · calc (b - a) * m = ∫ _ in Ioc a b, m := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab]
      _ ≤ ∫ t in Ioc a b, g t := setIntegral_mono_ae_restrict hcm hint hae_m
  · calc ∫ t in Ioc a b, g t ≤ ∫ _ in Ioc a b, M := setIntegral_mono_ae_restrict hint hcM hae_M
      _ = (b - a) * M := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab]

theorem li_2_bounds : 0.94 ≤ ∫ t in Ioc (0 : ℝ) 2, g t ∧ ∫ t in Ioc (0 : ℝ) 2, g t ≤ 1.28 := by
  have hsplit : ∀ {a b c : ℝ}, 0 ≤ a → a ≤ b → b ≤ c →
      ∫ t in Ioc a c, g t = (∫ t in Ioc a b, g t) + ∫ t in Ioc b c, g t := by
    intro a b c ha hab hbc
    rw [← Ioc_union_Ioc_eq_Ioc hab hbc,
      setIntegral_union (Set.disjoint_left.mpr fun t h1 h2 => by linarith [h1.2, h2.1])
        measurableSet_Ioc
        ((integrableOn_g c).mono_set (Ioc_subset_Ioc ha hbc))
        ((integrableOn_g c).mono_set (Ioc_subset_Ioc_left (ha.trans hab)))]
  have h1 := integral_g_Ioc_bounds (a := 0) (b := 1/2) (m := 1/2) (M := 1)
    (by norm_num) (by norm_num)
    (fun t ht => half_le_g_of_lt_one ht.1 (by linarith [ht.2]))
    (fun t ht => (g_mem_Icc ht.1).2)
  have hg_half : g (1 / 2 : ℝ) ≤ 0.56 := by
    have hlog : log (1 / 2 : ℝ) = -log 2 := by rw [one_div, log_inv]
    unfold g; rw [hlog]
    have hl2_pos : 0 < log 2 := log_pos (by norm_num)
    have hl2_ub : log 2 ≤ 0.6931471808 := log_two_lt_d9.le
    have hinv : 1 / (0.6931471808 : ℝ) ≤ 1 / log 2 := one_div_le_one_div_of_le hl2_pos hl2_ub
    have : 1 / (-log 2) - 1 / (1 / 2 - 1 : ℝ) = 2 - 1 / log 2 := by ring
    rw [this]; linarith
  have h2 := integral_g_Ioc_bounds (a := 1/2) (b := 1) (m := 1/2) (M := 0.56)
    (by norm_num) (by norm_num)
    (fun t ht => half_le_g_of_lt_one (by linarith [ht.1]) ht.2)
    (fun t ht => (g_antitoneOn_Ioo ⟨by norm_num, by norm_num⟩ ⟨by linarith [ht.1], ht.2⟩ ht.1.le).trans hg_half)
  have hg_two : (0.44 : ℝ) ≤ g 2 := by
    unfold g
    have hl2_pos : 0 < log 2 := log_pos (by norm_num)
    have hl2_ub : log 2 ≤ 0.6931471808 := log_two_lt_d9.le
    have hinv : 1 / (0.6931471808 : ℝ) ≤ 1 / log 2 := one_div_le_one_div_of_le hl2_pos hl2_ub
    have hnum : (1.44 : ℝ) ≤ 1 / 0.6931471808 := by norm_num
    have : 1 / (2 - 1 : ℝ) = 1 := by norm_num
    rw [this]; linarith
  have h3 := integral_g_Ioc_bounds (a := 1) (b := 2) (m := 0.44) (M := 1/2)
    (by norm_num) (by norm_num)
    (fun t ht => hg_two.trans (g_antitoneOn_Ioi ht.1 (by norm_num : (1 : ℝ) < 2) ht.2.le))
    (fun t ht => g_le_half_of_gt_one ht.1)
  have hall : ∫ t in Ioc (0 : ℝ) 2, g t =
      (∫ t in Ioc (0 : ℝ) (1/2), g t) + (∫ t in Ioc (1/2 : ℝ) 1, g t) +
        ∫ t in Ioc (1 : ℝ) 2, g t := by
    rw [hsplit (by norm_num) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num),
      hsplit (by norm_num) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)]
  rw [hall]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-! ### Two-sided quadrature `28.95 ≤ Li 100 ≤ 29.30` -/

private lemma convexOn_inv_log : ConvexOn ℝ (Ioi (1 : ℝ)) (fun t => 1 / log t) := by
  refine convexOn_of_deriv2_nonneg (convex_Ioi 1) ?_ ?_ ?_ ?_
  · intro t ht
    exact (continuousAt_const.div (continuousAt_log (by linarith [mem_Ioi.mp ht]))
      (log_pos (mem_Ioi.mp ht)).ne').continuousWithinAt
  · intro t ht
    have ht1 : 1 < t := mem_Ioi.mp (interior_subset ht)
    have h := (hasDerivAt_const t (1 : ℝ)).div (Real.hasDerivAt_log (by linarith)) (log_pos ht1).ne'
    exact h.differentiableAt.differentiableWithinAt
  · intro t ht
    have ht1 : 1 < t := mem_Ioi.mp (interior_subset ht)
    have heq : deriv (fun u : ℝ => 1 / log u) =ᶠ[𝓝 t] fun u => -1 / (u * log u ^ 2) := by
      filter_upwards [Ioi_mem_nhds ht1] with u hu
      have hu1 : 1 < u := mem_Ioi.mp hu
      have hd : HasDerivAt (fun v : ℝ => 1 / log v) (-1 / (u * log u ^ 2)) u := by
        have := (hasDerivAt_const u (1 : ℝ)).div (Real.hasDerivAt_log (by linarith)) (log_pos hu1).ne'
        refine this.congr_deriv ?_; field_simp; ring
      exact hd.deriv
    have hd2 : HasDerivAt (fun u : ℝ => -1 / (u * log u ^ 2))
        ((log t + 2) / (t ^ 2 * log t ^ 3)) t := by
      have hden : HasDerivAt (fun u : ℝ => u * log u ^ 2) (log t ^ 2 + 2 * log t) t := by
        have h := (hasDerivAt_id t).mul ((Real.hasDerivAt_log (by linarith)).pow 2)
        refine h.congr_deriv ?_; simp only [Pi.pow_apply, id_eq]
        have ht0 : t ≠ 0 := by linarith
        field_simp; ring
      have hlp : 0 < log t := log_pos ht1
      have hq := (hasDerivAt_const t (-1 : ℝ)).div hden (by positivity)
      refine hq.congr_deriv ?_
      have ht0 : t ≠ 0 := by linarith
      have hl0 : log t ≠ 0 := hlp.ne'
      field_simp; ring
    exact (hd2.congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht1 : 1 < t := mem_Ioi.mp (interior_subset ht)
    have heq : deriv (fun u : ℝ => 1 / log u) =ᶠ[𝓝 t] fun u => -1 / (u * log u ^ 2) := by
      filter_upwards [Ioi_mem_nhds ht1] with u hu
      have hu1 : 1 < u := mem_Ioi.mp hu
      have hd : HasDerivAt (fun v : ℝ => 1 / log v) (-1 / (u * log u ^ 2)) u := by
        have := (hasDerivAt_const u (1 : ℝ)).div (Real.hasDerivAt_log (by linarith)) (log_pos hu1).ne'
        refine this.congr_deriv ?_; field_simp; ring
      exact hd.deriv
    have hd2 : HasDerivAt (fun u : ℝ => -1 / (u * log u ^ 2))
        ((log t + 2) / (t ^ 2 * log t ^ 3)) t := by
      have hden : HasDerivAt (fun u : ℝ => u * log u ^ 2) (log t ^ 2 + 2 * log t) t := by
        have h := (hasDerivAt_id t).mul ((Real.hasDerivAt_log (by linarith)).pow 2)
        refine h.congr_deriv ?_; simp only [Pi.pow_apply, id_eq]
        have ht0 : t ≠ 0 := by linarith
        field_simp; ring
      have hlp : 0 < log t := log_pos ht1
      have hq := (hasDerivAt_const t (-1 : ℝ)).div hden (by positivity)
      refine hq.congr_deriv ?_
      have ht0 : t ≠ 0 := by linarith
      have hl0 : log t ≠ 0 := hlp.ne'
      field_simp; ring
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [(hd2.congr_of_eventuallyEq heq).deriv]
    have hlp : 0 < log t := log_pos ht1
    positivity

private lemma trapezoid_inv_log {a b la lb : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hla0 : 0 < la) (hlb0 : 0 < lb) (hla : la ≤ log a) (hlb : lb ≤ log b) :
    ∫ t in a..b, 1 / log t ≤ (b - a) / 2 * (1 / la + 1 / lb) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hcont : ContinuousOn (fun t => 1 / log t) (uIcc a b) := fun t ht => by
    rw [uIcc_of_le hab] at ht
    exact (continuousAt_const.div (continuousAt_log (by linarith [ht.1]))
      (log_pos (by linarith [ht.1])).ne').continuousWithinAt
  have hchord : ∀ t ∈ Icc a b,
      1 / log t ≤ 1 / log a + (1 / log b - 1 / log a) / (b - a) * (t - a) := by
    intro t ht
    have hba : 0 < b - a := by linarith
    set w := (t - a) / (b - a)
    have hw0 : 0 ≤ w := div_nonneg (by linarith [ht.1]) hba.le
    have hw1 : 0 ≤ 1 - w := by
      have : w ≤ 1 := (div_le_one hba).mpr (by linarith [ht.2])
      linarith
    have hcomb : (1 - w) • a + w • b = t := by simp only [smul_eq_mul, w]; field_simp; ring
    have hconv := convexOn_inv_log.2 (show a ∈ Ioi 1 from ha) (show b ∈ Ioi 1 from ha.trans hlt)
      hw1 hw0 (by ring)
    rw [hcomb] at hconv
    refine hconv.trans_eq ?_
    simp only [smul_eq_mul, w]; field_simp; ring
  have hlin : IntervalIntegrable (fun t => 1 / log a + (1 / log b - 1 / log a) / (b - a) * (t - a))
      volume a b := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint_mono := intervalIntegral.integral_mono_on hab hcont.intervalIntegrable hlin hchord
  have hint_lin : ∫ t in a..b, (1 / log a + (1 / log b - 1 / log a) / (b - a) * (t - a))
      = (b - a) / 2 * (1 / log a + 1 / log b) := by
    have h1 : ∫ t in a..b, (t - a) = (b - a) ^ 2 / 2 := by
      rw [intervalIntegral.integral_comp_sub_right (fun t => t), integral_id]; ring
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous fun t => (1 / log b - 1 / log a) / (b - a) * (t - a)).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, h1, smul_eq_mul]
    have hne : b - a ≠ 0 := by linarith
    field_simp; ring
  have hmono_ab : 1 / log a + 1 / log b ≤ 1 / la + 1 / lb :=
    add_le_add (one_div_le_one_div_of_le hla0 hla) (one_div_le_one_div_of_le hlb0 hlb)
  calc ∫ t in a..b, 1 / log t
      ≤ (b - a) / 2 * (1 / log a + 1 / log b) := hint_mono.trans_eq hint_lin
    _ ≤ (b - a) / 2 * (1 / la + 1 / lb) := mul_le_mul_of_nonneg_left hmono_ab (by linarith)

private lemma midpoint_inv_log {a b lm : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hlm : log ((a + b) / 2) ≤ lm) :
    (b - a) / lm ≤ ∫ t in a..b, 1 / log t := by
  set m := (a + b) / 2 with hm_def
  have hm1 : 1 < m := by linarith
  have hm0 : 0 < m := by linarith
  have hlogm : 0 < log m := log_pos hm1
  have hlm0 : 0 < lm := lt_of_lt_of_le hlogm hlm
  have hcont : ContinuousOn (fun t => 1 / log t) (uIcc a b) := fun t ht => by
    rw [uIcc_of_le hab] at ht
    exact (continuousAt_const.div (continuousAt_log (by linarith [ht.1]))
      (log_pos (by linarith [ht.1])).ne').continuousWithinAt
  have htan : ∀ t ∈ Icc a b,
      1 / log m - (t - m) / (m * log m ^ 2) ≤ 1 / log t := by
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le ha ht.1
    let φ : ℝ → ℝ := fun u => 1 / log u - (1 / log m - (u - m) / (m * log m ^ 2))
    have hφ_deriv : ∀ u : ℝ, 1 < u →
        HasDerivAt φ (1 / (m * log m ^ 2) - 1 / (u * log u ^ 2)) u := by
      intro u hu
      have h1 : HasDerivAt (fun v : ℝ => 1 / log v) (-1 / (u * log u ^ 2)) u := by
        have := (hasDerivAt_const u (1 : ℝ)).div (Real.hasDerivAt_log (by linarith)) (log_pos hu).ne'
        refine this.congr_deriv ?_; field_simp; ring
      have h2 : HasDerivAt (fun v : ℝ => 1 / log m - (v - m) / (m * log m ^ 2))
          (-(1 / (m * log m ^ 2))) u := by
        have := (hasDerivAt_const u (1 / log m)).sub (((hasDerivAt_id u).sub_const m).div_const (m * log m ^ 2))
        refine this.congr_deriv ?_; ring
      refine (h1.sub h2).congr_deriv ?_; ring
    have hφ_zero : φ m = 0 := by simp [φ]
    rcases le_or_gt m t with hmt | htm
    · have hmono : MonotoneOn φ (Icc m t) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc m t) ?_ ?_ ?_
        · intro u hu
          have hu1 : 1 < u := lt_of_lt_of_le hm1 hu.1
          exact (hφ_deriv u hu1).continuousAt.continuousWithinAt
        · intro u hu
          have hu1 : 1 < u := lt_of_lt_of_le hm1 (interior_subset hu).1
          exact (hφ_deriv u hu1).differentiableAt.differentiableWithinAt
        · intro u hu
          have hu_mem := interior_subset hu
          have hu1 : 1 < u := lt_of_lt_of_le hm1 hu_mem.1
          rw [(hφ_deriv u hu1).deriv]
          have hmul : m * log m ^ 2 ≤ u * log u ^ 2 :=
            mul_le_mul hu_mem.1 (pow_le_pow_left₀ hlogm.le (log_le_log hm0 hu_mem.1) 2)
              (sq_nonneg _) (by linarith)
          have := one_div_le_one_div_of_le (mul_pos hm0 (sq_pos_of_pos hlogm)) hmul
          linarith
      have hle := hmono ⟨le_rfl, hmt⟩ ⟨hmt, le_rfl⟩ hmt
      rw [hφ_zero] at hle; simp only [φ] at hle; linarith
    · have hanti : AntitoneOn φ (Icc t m) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc t m) ?_ ?_ ?_
        · intro u hu
          have hu1 : 1 < u := lt_of_lt_of_le ht1 hu.1
          exact (hφ_deriv u hu1).continuousAt.continuousWithinAt
        · intro u hu
          have hu1 : 1 < u := lt_of_lt_of_le ht1 (interior_subset hu).1
          exact (hφ_deriv u hu1).differentiableAt.differentiableWithinAt
        · intro u hu
          have hu_mem := interior_subset hu
          have hu1 : 1 < u := lt_of_lt_of_le ht1 hu_mem.1
          rw [(hφ_deriv u hu1).deriv]
          have hlog_u : 0 < log u := log_pos hu1
          have hmul : u * log u ^ 2 ≤ m * log m ^ 2 :=
            mul_le_mul hu_mem.2 (pow_le_pow_left₀ hlog_u.le (log_le_log (by linarith) hu_mem.2) 2)
              (sq_nonneg _) hm0.le
          have := one_div_le_one_div_of_le (mul_pos (by linarith) (sq_pos_of_pos hlog_u)) hmul
          linarith
      have hle := hanti ⟨le_rfl, htm.le⟩ ⟨htm.le, le_rfl⟩ htm.le
      rw [hφ_zero] at hle; simp only [φ] at hle; linarith
  have hlin : IntervalIntegrable (fun t => 1 / log m - (t - m) / (m * log m ^ 2)) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint_mono := intervalIntegral.integral_mono_on hab hlin hcont.intervalIntegrable htan
  have hint_lin : ∫ t in a..b, (1 / log m - (t - m) / (m * log m ^ 2)) = (b - a) / log m := by
    have h0 : ∫ t in a..b, (t - m) = 0 := by
      rw [intervalIntegral.integral_comp_sub_right (fun t => t), integral_id, hm_def]; ring
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun t => (t - m) / (m * log m ^ 2)).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_div, h0, zero_div, sub_zero,
      smul_eq_mul]
    ring
  calc (b - a) / lm ≤ (b - a) / log m := div_le_div_of_nonneg_left (by linarith) hlogm hlm
    _ = ∫ t in a..b, (1 / log m - (t - m) / (m * log m ^ 2)) := hint_lin.symm
    _ ≤ ∫ t in a..b, 1 / log t := hint_mono

private lemma Li_split {a b c : ℝ} (ha : 1 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    ∫ t in a..c, 1 / log t = (∫ t in a..b, 1 / log t) + ∫ t in b..c, 1 / log t := by
  have hint : ∀ {u v : ℝ}, 1 < u → u ≤ v → IntervalIntegrable (fun t => 1 / log t) volume u v := by
    intro u v hu huv
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    rw [uIcc_of_le huv] at ht
    exact (continuousAt_const.div (continuousAt_log (by linarith [ht.1]))
      (log_pos (by linarith [ht.1])).ne').continuousWithinAt
  exact (intervalIntegral.integral_add_adjacent_intervals (hint ha hab) (hint (ha.trans_le hab) hbc)).symm

theorem Li_100_bounds : 28.95 ≤ IEANTN.Li 100 ∧ IEANTN.Li 100 ≤ 29.30 := by
  -- Knot log lower bounds for [2, 3, 4, 5, 6, 8, 10, 14, 20, 28, 40, 56, 76, 100]
  have l2 : (0.693 : ℝ) ≤ log 2 := log_ge_of_dyadic_lo 1 (r := 0) (by norm_num) (by norm_num) (by norm_num)
  have l3 : (1.094 : ℝ) ≤ log 3 := log_ge_of_dyadic_hi 1 (s := 1/3) (by norm_num) (by norm_num) (by norm_num)
  have l4 : (1.386 : ℝ) ≤ log 4 := log_ge_of_dyadic_lo 2 (r := 0) (by norm_num) (by norm_num) (by norm_num)
  have l5 : (1.609 : ℝ) ≤ log 5 := log_ge_of_dyadic_lo 2 (r := 1/4) (by norm_num) (by norm_num) (by norm_num)
  have l6 : (1.787 : ℝ) ≤ log 6 := log_ge_of_dyadic_hi 2 (s := 1/3) (by norm_num) (by norm_num) (by norm_num)
  have l8 : (2.079 : ℝ) ≤ log 8 := log_ge_of_dyadic_lo 3 (r := 0) (by norm_num) (by norm_num) (by norm_num)
  have l10 : (2.301 : ℝ) ≤ log 10 := log_ge_of_dyadic_lo 3 (r := 1/4) (by norm_num) (by norm_num) (by norm_num)
  have l14 : (2.638 : ℝ) ≤ log 14 := log_ge_of_dyadic_hi 3 (s := 1/7) (by norm_num) (by norm_num) (by norm_num)
  have l20 : (2.994 : ℝ) ≤ log 20 := log_ge_of_dyadic_lo 4 (r := 1/4) (by norm_num) (by norm_num) (by norm_num)
  have l28 : (3.332 : ℝ) ≤ log 28 := log_ge_of_dyadic_hi 4 (s := 1/7) (by norm_num) (by norm_num) (by norm_num)
  have l40 : (3.687 : ℝ) ≤ log 40 := log_ge_of_dyadic_lo 5 (r := 1/4) (by norm_num) (by norm_num) (by norm_num)
  have l56 : (4.025 : ℝ) ≤ log 56 := log_ge_of_dyadic_hi 5 (s := 1/7) (by norm_num) (by norm_num) (by norm_num)
  have l76 : (4.330 : ℝ) ≤ log 76 := log_ge_of_dyadic_lo 6 (r := 3/16) (by norm_num) (by norm_num) (by norm_num)
  have l100 : (4.603 : ℝ) ≤ log 100 := log_ge_of_dyadic_hi 6 (s := 7/25) (by norm_num) (by norm_num) (by norm_num)
  -- Midpoint log upper bounds for [2.5, 3.5, 4.5, 5.5, 7, 9, 12, 17, 24, 34, 48, 66, 88]
  have u25 : log ((2 + 3) / 2 : ℝ) ≤ 0.918 := log_le_of_dyadic_lo 1 (r := 1/4) (by norm_num) (by norm_num) (by norm_num)
  have u35 : log ((3 + 4) / 2 : ℝ) ≤ 1.253 := log_le_of_dyadic_hi 1 (s := 1/7) (by norm_num) (by norm_num) (by norm_num)
  have u45 : log ((4 + 5) / 2 : ℝ) ≤ 1.505 := log_le_of_dyadic_lo 2 (r := 1/8) (by norm_num) (by norm_num) (by norm_num)
  have u55 : log ((5 + 6) / 2 : ℝ) ≤ 1.709 := log_le_of_dyadic_lo 2 (r := 3/8) (by norm_num) (by norm_num) (by norm_num)
  have u7 : log ((6 + 8) / 2 : ℝ) ≤ 1.946 := log_le_of_dyadic_hi 2 (s := 1/7) (by norm_num) (by norm_num) (by norm_num)
  have u9 : log ((8 + 10) / 2 : ℝ) ≤ 2.198 := log_le_of_dyadic_lo 3 (r := 1/8) (by norm_num) (by norm_num) (by norm_num)
  have u12 : log ((10 + 14) / 2 : ℝ) ≤ 2.487 := log_le_of_dyadic_hi 3 (s := 1/3) (by norm_num) (by norm_num) (by norm_num)
  have u17 : log ((14 + 20) / 2 : ℝ) ≤ 2.834 := log_le_of_dyadic_lo 4 (r := 1/16) (by norm_num) (by norm_num) (by norm_num)
  have u24 : log ((20 + 28) / 2 : ℝ) ≤ 3.180 := log_le_of_dyadic_hi 4 (s := 1/3) (by norm_num) (by norm_num) (by norm_num)
  have u34 : log ((28 + 40) / 2 : ℝ) ≤ 3.527 := log_le_of_dyadic_lo 5 (r := 1/16) (by norm_num) (by norm_num) (by norm_num)
  have u48 : log ((40 + 56) / 2 : ℝ) ≤ 3.873 := log_le_of_dyadic_hi 5 (s := 1/3) (by norm_num) (by norm_num) (by norm_num)
  have u66 : log ((56 + 76) / 2 : ℝ) ≤ 4.190 := log_le_of_dyadic_lo 6 (r := 1/32) (by norm_num) (by norm_num) (by norm_num)
  have u88 : log ((76 + 100) / 2 : ℝ) ≤ 4.482 := log_le_of_dyadic_lo 6 (r := 3/8) (by norm_num) (by norm_num) (by norm_num)
  have hsum : IEANTN.Li 100 =
      (∫ t in (2 : ℝ)..3, 1 / log t) + (∫ t in (3 : ℝ)..4, 1 / log t) +
      (∫ t in (4 : ℝ)..5, 1 / log t) + (∫ t in (5 : ℝ)..6, 1 / log t) +
      (∫ t in (6 : ℝ)..8, 1 / log t) + (∫ t in (8 : ℝ)..10, 1 / log t) +
      (∫ t in (10 : ℝ)..14, 1 / log t) + (∫ t in (14 : ℝ)..20, 1 / log t) +
      (∫ t in (20 : ℝ)..28, 1 / log t) + (∫ t in (28 : ℝ)..40, 1 / log t) +
      (∫ t in (40 : ℝ)..56, 1 / log t) + (∫ t in (56 : ℝ)..76, 1 / log t) +
      (∫ t in (76 : ℝ)..100, 1 / log t) := by
    unfold IEANTN.Li
    rw [Li_split (by norm_num) (by norm_num : (2 : ℝ) ≤ 76) (by norm_num),
      Li_split (by norm_num) (by norm_num : (2 : ℝ) ≤ 56) (by norm_num),
      Li_split (by norm_num) (by norm_num : (2 : ℝ) ≤ 40) (by norm_num),
      Li_split (by norm_num) (by norm_num : (2 : ℝ) ≤ 28) (by norm_num),
      Li_split (by norm_num) (by norm_num : (2 : ℝ) ≤ 20) (by norm_num),
      Li_split (by norm_num) (by norm_num : (2 : ℝ) ≤ 14) (by norm_num),
      Li_split (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) (by norm_num),
      Li_split (by norm_num) (by norm_num : (2 : ℝ) ≤ 8) (by norm_num),
      Li_split (by norm_num) (by norm_num : (2 : ℝ) ≤ 6) (by norm_num),
      Li_split (by norm_num) (by norm_num : (2 : ℝ) ≤ 5) (by norm_num),
      Li_split (by norm_num) (by norm_num : (2 : ℝ) ≤ 4) (by norm_num),
      Li_split (by norm_num) (by norm_num : (2 : ℝ) ≤ 3) (by norm_num)]
  rw [hsum]
  constructor
  · have m1 := midpoint_inv_log (by norm_num) (by norm_num : (2 : ℝ) ≤ 3) u25
    have m2 := midpoint_inv_log (by norm_num) (by norm_num : (3 : ℝ) ≤ 4) u35
    have m3 := midpoint_inv_log (by norm_num) (by norm_num : (4 : ℝ) ≤ 5) u45
    have m4 := midpoint_inv_log (by norm_num) (by norm_num : (5 : ℝ) ≤ 6) u55
    have m5 := midpoint_inv_log (by norm_num) (by norm_num : (6 : ℝ) ≤ 8) u7
    have m6 := midpoint_inv_log (by norm_num) (by norm_num : (8 : ℝ) ≤ 10) u9
    have m7 := midpoint_inv_log (by norm_num) (by norm_num : (10 : ℝ) ≤ 14) u12
    have m8 := midpoint_inv_log (by norm_num) (by norm_num : (14 : ℝ) ≤ 20) u17
    have m9 := midpoint_inv_log (by norm_num) (by norm_num : (20 : ℝ) ≤ 28) u24
    have m10 := midpoint_inv_log (by norm_num) (by norm_num : (28 : ℝ) ≤ 40) u34
    have m11 := midpoint_inv_log (by norm_num) (by norm_num : (40 : ℝ) ≤ 56) u48
    have m12 := midpoint_inv_log (by norm_num) (by norm_num : (56 : ℝ) ≤ 76) u66
    have m13 := midpoint_inv_log (by norm_num) (by norm_num : (76 : ℝ) ≤ 100) u88
    linarith
  · have t1 := trapezoid_inv_log (by norm_num) (by norm_num : (2 : ℝ) ≤ 3) (by norm_num) (by norm_num) l2 l3
    have t2 := trapezoid_inv_log (by norm_num) (by norm_num : (3 : ℝ) ≤ 4) (by norm_num) (by norm_num) l3 l4
    have t3 := trapezoid_inv_log (by norm_num) (by norm_num : (4 : ℝ) ≤ 5) (by norm_num) (by norm_num) l4 l5
    have t4 := trapezoid_inv_log (by norm_num) (by norm_num : (5 : ℝ) ≤ 6) (by norm_num) (by norm_num) l5 l6
    have t5 := trapezoid_inv_log (by norm_num) (by norm_num : (6 : ℝ) ≤ 8) (by norm_num) (by norm_num) l6 l8
    have t6 := trapezoid_inv_log (by norm_num) (by norm_num : (8 : ℝ) ≤ 10) (by norm_num) (by norm_num) l8 l10
    have t7 := trapezoid_inv_log (by norm_num) (by norm_num : (10 : ℝ) ≤ 14) (by norm_num) (by norm_num) l10 l14
    have t8 := trapezoid_inv_log (by norm_num) (by norm_num : (14 : ℝ) ≤ 20) (by norm_num) (by norm_num) l14 l20
    have t9 := trapezoid_inv_log (by norm_num) (by norm_num : (20 : ℝ) ≤ 28) (by norm_num) (by norm_num) l20 l28
    have t10 := trapezoid_inv_log (by norm_num) (by norm_num : (28 : ℝ) ≤ 40) (by norm_num) (by norm_num) l28 l40
    have t11 := trapezoid_inv_log (by norm_num) (by norm_num : (40 : ℝ) ≤ 56) (by norm_num) (by norm_num) l40 l56
    have t12 := trapezoid_inv_log (by norm_num) (by norm_num : (56 : ℝ) ≤ 76) (by norm_num) (by norm_num) l56 l76
    have t13 := trapezoid_inv_log (by norm_num) (by norm_num : (76 : ℝ) ≤ 100) (by norm_num) (by norm_num) l76 l100
    linarith

/-! ### Exact `π*(100) = 428 / 15`, `ψ(100) ∈ [93.5, 94.5]`, and `|C_100| ≤ 1` -/

private lemma floor_log_100_div_log_2 : ⌊Real.log 100 / Real.log 2⌋₊ = 6 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Nat.floor_eq_iff (div_nonneg (Real.log_nonneg (by norm_num)) hl2.le)]
  constructor
  · rw [le_div_iff₀ hl2]
    have : ((6 : ℕ) : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (6 : ℕ)) := by rw [Real.log_pow]
    rw [this]
    exact Real.log_le_log (by positivity) (by norm_num)
  · rw [div_lt_iff₀ hl2]
    have : (((6 : ℕ) : ℝ) + 1) * Real.log 2 = Real.log ((2 : ℝ) ^ (7 : ℕ)) := by
      rw [Real.log_pow]; norm_num
    rw [this]
    exact Real.log_lt_log (by norm_num) (by norm_num)

private lemma floor_rpow_100 {m k : ℕ} (hm : 1 ≤ m)
    (hlo : (k : ℝ) ^ m ≤ 100) (hhi : (100 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ m) :
    ⌊(100 : ℝ) ^ (1 / (m : ℝ))⌋₊ = k := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · calc (k : ℝ) = ((k : ℝ) ^ m) ^ (1 / (m : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k), mul_one_div_cancel hm_ne,
            Real.rpow_one]
      _ ≤ (100 : ℝ) ^ (1 / (m : ℝ)) := Real.rpow_le_rpow (by positivity) hlo (by positivity)
  · calc (100 : ℝ) ^ (1 / (m : ℝ)) < (((k + 1 : ℕ) : ℝ) ^ m) ^ (1 / (m : ℝ)) :=
          Real.rpow_lt_rpow (by norm_num) hhi (by positivity)
      _ = ((k + 1 : ℕ) : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hm_ne,
            Real.rpow_one]
      _ = (k : ℝ) + 1 := by push_cast; ring

theorem riemannPrimeCounting_100_eq : riemannPrimeCounting 100 = 428 / 15 := by
  rw [riemannPrimeCounting_eq_sum_Icc (by norm_num), floor_log_100_div_log_2]
  have hIcc : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  unfold primeCounting
  rw [floor_rpow_100 (m := 1) (k := 100) (by omega) (by norm_num) (by norm_num),
    floor_rpow_100 (m := 2) (k := 10) (by omega) (by norm_num) (by norm_num),
    floor_rpow_100 (m := 3) (k := 4) (by omega) (by norm_num) (by norm_num),
    floor_rpow_100 (m := 4) (k := 3) (by omega) (by norm_num) (by norm_num),
    floor_rpow_100 (m := 5) (k := 2) (by omega) (by norm_num) (by norm_num),
    floor_rpow_100 (m := 6) (k := 2) (by omega) (by norm_num) (by norm_num)]
  have p100 : Nat.primeCounting 100 = 25 := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    decide
  have p10 : Nat.primeCounting 10 = 4 := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    decide
  have p4 : Nat.primeCounting 4 = 2 := by decide
  have p3 : Nat.primeCounting 3 = 2 := by decide
  have p2 : Nat.primeCounting 2 = 1 := by decide
  rw [p100, p10, p4, p3, p2]
  norm_num

private lemma theta_eq_log_primorial (N : ℕ) :
    Chebyshev.theta (N : ℝ) = Real.log (((Finset.Icc 0 N).filter Nat.Prime).prod id : ℕ) := by
  rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, Nat.cast_prod, Real.log_prod]
  · simp only [id_eq]
  · intro p hp
    have hprime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    exact Nat.cast_ne_zero.mpr hprime.ne_zero

theorem psi_100_bounds : 93.5 ≤ Chebyshev.psi 100 ∧ Chebyshev.psi 100 ≤ 94.5 := by
  rw [Chebyshev.psi_eq_sum_theta (by norm_num), floor_log_100_div_log_2]
  have hIcc : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  have htheta_fl : ∀ {y : ℝ} {k : ℕ}, ⌊y⌋₊ = k → Chebyshev.theta y = Chebyshev.theta (k : ℝ) := by
    intro y k hk
    rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, hk, Nat.floor_natCast]
  rw [htheta_fl (floor_rpow_100 (m := 1) (k := 100) (by omega) (by norm_num) (by norm_num)),
    htheta_fl (floor_rpow_100 (m := 2) (k := 10) (by omega) (by norm_num) (by norm_num)),
    htheta_fl (floor_rpow_100 (m := 3) (k := 4) (by omega) (by norm_num) (by norm_num)),
    htheta_fl (floor_rpow_100 (m := 4) (k := 3) (by omega) (by norm_num) (by norm_num)),
    htheta_fl (floor_rpow_100 (m := 5) (k := 2) (by omega) (by norm_num) (by norm_num)),
    htheta_fl (floor_rpow_100 (m := 6) (k := 2) (by omega) (by norm_num) (by norm_num)),
    theta_eq_log_primorial 100, theta_eq_log_primorial 10, theta_eq_log_primorial 4,
    theta_eq_log_primorial 3, theta_eq_log_primorial 2]
  have q100 : ((Finset.Icc 0 100).filter Nat.Prime).prod id = 2305567963945518424753102147331756070 := by decide
  have q10 : ((Finset.Icc 0 10).filter Nat.Prime).prod id = 210 := by decide
  have q4 : ((Finset.Icc 0 4).filter Nat.Prime).prod id = 6 := by decide
  have q3 : ((Finset.Icc 0 3).filter Nat.Prime).prod id = 6 := by decide
  have q2 : ((Finset.Icc 0 2).filter Nat.Prime).prod id = 2 := by decide
  rw [q100, q10, q4, q3, q2]
  have hprod : Real.log (2305567963945518424753102147331756070 : ℝ) + Real.log 210 +
      Real.log 6 + Real.log 6 + Real.log 2 + Real.log 2 =
      Real.log (69720375229712477164533808935312303556800 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  simp only [Nat.cast_ofNat]
  have hlo : (135 : ℝ) * Real.log 2 ≤ Real.log (69720375229712477164533808935312303556800 : ℝ) := by
    have : (135 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (135 : ℕ)) := by rw [Real.log_pow]; norm_num
    rw [this]
    exact Real.log_le_log (by positivity) (by norm_num)
  have hhi : Real.log (69720375229712477164533808935312303556800 : ℝ) ≤ (136 : ℝ) * Real.log 2 := by
    have : (136 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (136 : ℕ)) := by rw [Real.log_pow]; norm_num
    rw [this]
    exact Real.log_le_log (by norm_num) (by norm_num)
  constructor
  · linarith [hprod, hlo, Real.log_two_gt_d9]
  · linarith [hprod, hhi, Real.log_two_lt_d9]

theorem abs_C100_le_one :
    |li 100 - riemannPrimeCounting 100 - (100 - Chebyshev.psi 100) / Real.log 100| ≤ 1 := by
  rw [li_eq_li2_add_Li (by norm_num), riemannPrimeCounting_100_eq]
  have hli2 := li_2_bounds
  have hLi := Li_100_bounds
  have hpsi := psi_100_bounds
  have hl100_lo : (4.603 : ℝ) ≤ Real.log 100 :=
    log_ge_of_dyadic_hi 6 (s := 7/25) (by norm_num) (by norm_num) (by norm_num)
  have hl100_hi : Real.log 100 ≤ (4.607 : ℝ) :=
    log_le_of_dyadic_hi 6 (s := 7/25) (by norm_num) (by norm_num) (by norm_num)
  have hfrac_lo : (100 - 94.5) / 4.607 ≤ (100 - Chebyshev.psi 100) / Real.log 100 := by
    have h1 : (100 - 94.5 : ℝ) / 4.607 ≤ (100 - 94.5) / Real.log 100 :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) hl100_hi
    have h2 : (100 - 94.5 : ℝ) / Real.log 100 ≤ (100 - Chebyshev.psi 100) / Real.log 100 :=
      div_le_div_of_nonneg_right (by linarith [hpsi.2]) (by linarith)
    exact h1.trans h2
  have hfrac_hi : (100 - Chebyshev.psi 100) / Real.log 100 ≤ (100 - 93.5) / 4.603 := by
    have h1 : (100 - Chebyshev.psi 100) / Real.log 100 ≤ (100 - 93.5) / Real.log 100 :=
      div_le_div_of_nonneg_right (by linarith [hpsi.1]) (by linarith)
    have h2 : (100 - 93.5 : ℝ) / Real.log 100 ≤ (100 - 93.5) / 4.603 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl100_lo
    exact h1.trans h2
  rw [abs_le]
  constructor <;> linarith [hli2.1, hli2.2, hLi.1, hLi.2, hfrac_lo, hfrac_hi]

/-! ### Certified integral bound `∫_{100}^x dt / (√t log² t) ≤ G₃(x)` for `x ≥ e¹⁶` -/

private lemma convexOn_exp_half_div_sq : ConvexOn ℝ (Ioi (0 : ℝ)) (fun u => exp (u / 2) / u ^ 2) := by
  have hd1 : ∀ u : ℝ, 0 < u →
      HasDerivAt (fun v : ℝ => exp (v / 2) / v ^ 2)
        (exp (u / 2) * (u - 4) / (2 * u ^ 3)) u := by
    intro u hu
    have he : HasDerivAt (fun v : ℝ => exp (v / 2)) (exp (u / 2) * (1 / 2)) u := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (u / 2)).comp u ((hasDerivAt_id u).div_const 2)
    have hp : HasDerivAt (fun v : ℝ => v ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    refine (he.div hp (pow_ne_zero 2 hu.ne')).congr_deriv ?_
    have hu0 : u ≠ 0 := hu.ne'
    field_simp; ring
  have hd2 : ∀ u : ℝ, 0 < u →
      HasDerivAt (fun v : ℝ => exp (v / 2) * (v - 4) / (2 * v ^ 3))
        (exp (u / 2) * ((u - 4) ^ 2 + 8) / (4 * u ^ 4)) u := by
    intro u hu
    have he : HasDerivAt (fun v : ℝ => exp (v / 2)) (exp (u / 2) * (1 / 2)) u := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (u / 2)).comp u ((hasDerivAt_id u).div_const 2)
    have hnum : HasDerivAt (fun v : ℝ => exp (v / 2) * (v - 4))
        (exp (u / 2) * (1 / 2) * (u - 4) + exp (u / 2) * 1) u :=
      he.mul ((hasDerivAt_id u).sub_const 4)
    have hden : HasDerivAt (fun v : ℝ => 2 * v ^ 3) (2 * (3 * u ^ 2)) u := by
      simpa using (hasDerivAt_pow 3 u).const_mul 2
    refine (hnum.div hden (by positivity)).congr_deriv ?_
    have hu0 : u ≠ 0 := hu.ne'
    field_simp; ring
  refine convexOn_of_deriv2_nonneg (convex_Ioi 0) ?_ ?_ ?_ ?_
  · intro u hu
    exact (hd1 u (mem_Ioi.mp hu)).continuousAt.continuousWithinAt
  · intro u hu
    exact (hd1 u (mem_Ioi.mp (interior_subset hu))).differentiableAt.differentiableWithinAt
  · intro u hu
    have hu0 : 0 < u := mem_Ioi.mp (interior_subset hu)
    have heq : deriv (fun v : ℝ => exp (v / 2) / v ^ 2) =ᶠ[𝓝 u]
        fun v => exp (v / 2) * (v - 4) / (2 * v ^ 3) := by
      filter_upwards [Ioi_mem_nhds hu0] with v hv
      exact (hd1 v (mem_Ioi.mp hv)).deriv
    exact ((hd2 u hu0).congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt
  · intro u hu
    have hu0 : 0 < u := mem_Ioi.mp (interior_subset hu)
    have heq : deriv (fun v : ℝ => exp (v / 2) / v ^ 2) =ᶠ[𝓝 u]
        fun v => exp (v / 2) * (v - 4) / (2 * v ^ 3) := by
      filter_upwards [Ioi_mem_nhds hu0] with v hv
      exact (hd1 v (mem_Ioi.mp hv)).deriv
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [((hd2 u hu0).congr_of_eventuallyEq heq).deriv]
    positivity

private lemma trapezoid_exp_half_div_sq {a b ya yb : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hya : exp (a / 2) / a ^ 2 ≤ ya) (hyb : exp (b / 2) / b ^ 2 ≤ yb) :
    ∫ u in a..b, exp (u / 2) / u ^ 2 ≤ (b - a) / 2 * (ya + yb) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hcont : ContinuousOn (fun u => exp (u / 2) / u ^ 2) (uIcc a b) := fun u hu => by
    rw [uIcc_of_le hab] at hu
    have hu0 : 0 < u := lt_of_lt_of_le ha hu.1
    exact ((Real.continuous_exp.comp (continuous_id.div_const 2)).continuousAt.div
      ((continuous_pow 2).continuousAt) (pow_ne_zero 2 hu0.ne')).continuousWithinAt
  have hchord : ∀ u ∈ Icc a b,
      exp (u / 2) / u ^ 2 ≤
        exp (a / 2) / a ^ 2 + (exp (b / 2) / b ^ 2 - exp (a / 2) / a ^ 2) / (b - a) * (u - a) := by
    intro u hu
    have hba : 0 < b - a := by linarith
    set w := (u - a) / (b - a)
    have hw0 : 0 ≤ w := div_nonneg (by linarith [hu.1]) hba.le
    have hw1 : 0 ≤ 1 - w := by
      have : w ≤ 1 := (div_le_one hba).mpr (by linarith [hu.2])
      linarith
    have hcomb : (1 - w) • a + w • b = u := by simp only [smul_eq_mul, w]; field_simp; ring
    have hconv := convexOn_exp_half_div_sq.2 (show a ∈ Ioi 0 from ha) (show b ∈ Ioi 0 from ha.trans hlt)
      hw1 hw0 (by ring)
    rw [hcomb] at hconv
    refine hconv.trans_eq ?_
    simp only [smul_eq_mul, w]; field_simp; ring
  have hlin : IntervalIntegrable
      (fun u => exp (a / 2) / a ^ 2 +
        (exp (b / 2) / b ^ 2 - exp (a / 2) / a ^ 2) / (b - a) * (u - a)) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint_mono := intervalIntegral.integral_mono_on hab hcont.intervalIntegrable hlin hchord
  have hint_lin : ∫ u in a..b,
      (exp (a / 2) / a ^ 2 + (exp (b / 2) / b ^ 2 - exp (a / 2) / a ^ 2) / (b - a) * (u - a)) =
      (b - a) / 2 * (exp (a / 2) / a ^ 2 + exp (b / 2) / b ^ 2) := by
    have h1 : ∫ u in a..b, (u - a) = (b - a) ^ 2 / 2 := by
      rw [intervalIntegral.integral_comp_sub_right (fun u => u), integral_id]; ring
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous fun u =>
        (exp (b / 2) / b ^ 2 - exp (a / 2) / a ^ 2) / (b - a) * (u - a)).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, h1, smul_eq_mul]
    have hne : b - a ≠ 0 := by linarith
    field_simp; ring
  calc ∫ u in a..b, exp (u / 2) / u ^ 2
      ≤ (b - a) / 2 * (exp (a / 2) / a ^ 2 + exp (b / 2) / b ^ 2) := hint_mono.trans_eq hint_lin
    _ ≤ (b - a) / 2 * (ya + yb) := mul_le_mul_of_nonneg_left (add_le_add hya hyb) (by linarith)

private lemma exp_half_div_sq_split {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    ∫ u in a..c, exp (u / 2) / u ^ 2 =
      (∫ u in a..b, exp (u / 2) / u ^ 2) + ∫ u in b..c, exp (u / 2) / u ^ 2 := by
  have hint : ∀ {p q : ℝ}, 0 < p → p ≤ q →
      IntervalIntegrable (fun u => exp (u / 2) / u ^ 2) volume p q := by
    intro p q hp hpq
    refine ContinuousOn.intervalIntegrable fun u hu => ?_
    rw [uIcc_of_le hpq] at hu
    have hu0 : 0 < u := lt_of_lt_of_le hp hu.1
    exact ((Real.continuous_exp.comp (continuous_id.div_const 2)).continuousAt.div
      ((continuous_pow 2).continuousAt) (pow_ne_zero 2 hu0.ne')).continuousWithinAt
  exact (intervalIntegral.integral_add_adjacent_intervals (hint ha hab) (hint (ha.trans_le hab) hbc)).symm

private lemma exp_half_div_sq_ub {u y : ℝ} (n : ℕ) {r : ℝ} (_hu : 0 < u)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hsplit : u / 2 = (n : ℝ) + r)
    (hy : (2.7182818286 : ℝ) ^ n *
      (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 100) / u ^ 2 ≤ y) :
    exp (u / 2) / u ^ 2 ≤ y := by
  have h1 := exp_split_le n hr0 hr1 hsplit le_rfl
  exact (div_le_div_of_nonneg_right h1 (sq_nonneg u)).trans hy

theorem integral_100_exp16_le_G3 :
    ∫ t in (100 : ℝ)..(Real.exp 16), 1 / (Real.sqrt t * (Real.log t) ^ 2) ≤ G3 (Real.exp 16) := by
  have hl100_lo : (4.603 : ℝ) ≤ Real.log 100 :=
    log_ge_of_dyadic_hi 6 (s := 7/25) (by norm_num) (by norm_num) (by norm_num)
  have hl100_hi : Real.log 100 ≤ 16 := by
    have : Real.log 100 ≤ 4.607 :=
      log_le_of_dyadic_hi 6 (s := 7/25) (by norm_num) (by norm_num) (by norm_num)
    linarith
  -- Substitution t = exp u on [log 100, 16]
  have hsub : ∫ t in (100 : ℝ)..(Real.exp 16), 1 / (Real.sqrt t * (Real.log t) ^ 2) =
      ∫ u in (Real.log 100)..16, exp (u / 2) / u ^ 2 := by
    have hc := intervalIntegral.integral_comp_mul_deriv'
      (a := Real.log 100) (b := 16) (f := Real.exp) (f' := Real.exp)
      (g := fun t => 1 / (Real.sqrt t * (Real.log t) ^ 2))
      (fun u _ => Real.hasDerivAt_exp u)
      Real.continuous_exp.continuousOn
      (by
        intro t ht
        rcases ht with ⟨u, hu, rfl⟩
        rw [uIcc_of_le hl100_hi] at hu
        have hu0 : 0 < u := by linarith [hu.1]
        have he1 : 1 < Real.exp u := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr hu0
        have hsq : 0 < Real.sqrt (Real.exp u) := Real.sqrt_pos.mpr (Real.exp_pos u)
        have hlog : Real.log (Real.exp u) = u := Real.log_exp u
        have hne : Real.sqrt (Real.exp u) * (Real.log (Real.exp u)) ^ 2 ≠ 0 := by
          rw [hlog]; positivity
        exact (continuousAt_const.div ((Real.continuous_sqrt.continuousAt).mul
          ((continuousAt_log (Real.exp_pos u).ne').pow 2)) hne).continuousWithinAt)
    rw [Real.exp_log (by norm_num)] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hl100_hi] at hu
    have hu0 : 0 < u := by linarith [hu.1]
    simp only [Function.comp_apply, Real.log_exp]
    have hsqrt : Real.sqrt (Real.exp u) = Real.exp (u / 2) := by
      rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, sq, ← Real.exp_add]
      congr 1; ring
    rw [hsqrt]
    have hexp_pos : Real.exp (u / 2) ≠ 0 := (Real.exp_pos _).ne'
    have hexp_eq : Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_eq]
    field_simp
  -- Extend lower limit from log 100 down to 4.603
  have hmono_lim : ∫ u in (Real.log 100)..16, exp (u / 2) / u ^ 2 ≤
      ∫ u in (4.603 : ℝ)..16, exp (u / 2) / u ^ 2 := by
    rw [exp_half_div_sq_split (by norm_num) hl100_lo hl100_hi]
    have hnn : 0 ≤ ∫ u in (4.603 : ℝ)..(Real.log 100), exp (u / 2) / u ^ 2 :=
      intervalIntegral.integral_nonneg hl100_lo fun u _ => by positivity
    linarith
  -- 12-knot trapezoid upper bound on [4.603, 16]
  have y0 : exp (4.603 / 2) / 4.603 ^ 2 ≤ 0.4716 :=
    exp_half_div_sq_ub 2 (r := 0.3015) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have y1 : exp (5.5 / 2) / 5.5 ^ 2 ≤ 0.5172 :=
    exp_half_div_sq_ub 2 (r := 0.75) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have y2 : exp (6.5 / 2) / 6.5 ^ 2 ≤ 0.6105 :=
    exp_half_div_sq_ub 3 (r := 0.25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have y3 : exp (7.5 / 2) / 7.5 ^ 2 ≤ 0.7560 :=
    exp_half_div_sq_ub 3 (r := 0.75) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have y4 : exp (8.5 / 2) / 8.5 ^ 2 ≤ 0.9704 :=
    exp_half_div_sq_ub 4 (r := 0.25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have y5 : exp (9.5 / 2) / 9.5 ^ 2 ≤ 1.2808 :=
    exp_half_div_sq_ub 4 (r := 0.75) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have y6 : exp (10.5 / 2) / 10.5 ^ 2 ≤ 1.7285 :=
    exp_half_div_sq_ub 5 (r := 0.25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have y7 : exp (11.5 / 2) / 11.5 ^ 2 ≤ 2.3759 :=
    exp_half_div_sq_ub 5 (r := 0.75) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have y8 : exp (12.5 / 2) / 12.5 ^ 2 ≤ 3.3153 :=
    exp_half_div_sq_ub 6 (r := 0.25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have y9 : exp (13.5 / 2) / 13.5 ^ 2 ≤ 4.6865 :=
    exp_half_div_sq_ub 6 (r := 0.75) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have y10 : exp (14.5 / 2) / 14.5 ^ 2 ≤ 6.6973 :=
    exp_half_div_sq_ub 7 (r := 0.25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have y11 : exp (15.25 / 2) / 15.25 ^ 2 ≤ 8.8100 :=
    exp_half_div_sq_ub 7 (r := 0.625) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have y12 : exp (16 / 2) / 16 ^ 2 ≤ 11.6444 :=
    exp_half_div_sq_ub 8 (r := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htrap : ∫ u in (4.603 : ℝ)..16, exp (u / 2) / u ^ 2 ≤ 33.30 := by
    rw [exp_half_div_sq_split (by norm_num) (by norm_num : (4.603 : ℝ) ≤ 15.25) (by norm_num),
      exp_half_div_sq_split (by norm_num) (by norm_num : (4.603 : ℝ) ≤ 14.5) (by norm_num),
      exp_half_div_sq_split (by norm_num) (by norm_num : (4.603 : ℝ) ≤ 13.5) (by norm_num),
      exp_half_div_sq_split (by norm_num) (by norm_num : (4.603 : ℝ) ≤ 12.5) (by norm_num),
      exp_half_div_sq_split (by norm_num) (by norm_num : (4.603 : ℝ) ≤ 11.5) (by norm_num),
      exp_half_div_sq_split (by norm_num) (by norm_num : (4.603 : ℝ) ≤ 10.5) (by norm_num),
      exp_half_div_sq_split (by norm_num) (by norm_num : (4.603 : ℝ) ≤ 9.5) (by norm_num),
      exp_half_div_sq_split (by norm_num) (by norm_num : (4.603 : ℝ) ≤ 8.5) (by norm_num),
      exp_half_div_sq_split (by norm_num) (by norm_num : (4.603 : ℝ) ≤ 7.5) (by norm_num),
      exp_half_div_sq_split (by norm_num) (by norm_num : (4.603 : ℝ) ≤ 6.5) (by norm_num),
      exp_half_div_sq_split (by norm_num) (by norm_num : (4.603 : ℝ) ≤ 5.5) (by norm_num)]
    have t1 := trapezoid_exp_half_div_sq (by norm_num) (by norm_num : (4.603 : ℝ) ≤ 5.5) y0 y1
    have t2 := trapezoid_exp_half_div_sq (by norm_num) (by norm_num : (5.5 : ℝ) ≤ 6.5) y1 y2
    have t3 := trapezoid_exp_half_div_sq (by norm_num) (by norm_num : (6.5 : ℝ) ≤ 7.5) y2 y3
    have t4 := trapezoid_exp_half_div_sq (by norm_num) (by norm_num : (7.5 : ℝ) ≤ 8.5) y3 y4
    have t5 := trapezoid_exp_half_div_sq (by norm_num) (by norm_num : (8.5 : ℝ) ≤ 9.5) y4 y5
    have t6 := trapezoid_exp_half_div_sq (by norm_num) (by norm_num : (9.5 : ℝ) ≤ 10.5) y5 y6
    have t7 := trapezoid_exp_half_div_sq (by norm_num) (by norm_num : (10.5 : ℝ) ≤ 11.5) y6 y7
    have t8 := trapezoid_exp_half_div_sq (by norm_num) (by norm_num : (11.5 : ℝ) ≤ 12.5) y7 y8
    have t9 := trapezoid_exp_half_div_sq (by norm_num) (by norm_num : (12.5 : ℝ) ≤ 13.5) y8 y9
    have t10 := trapezoid_exp_half_div_sq (by norm_num) (by norm_num : (13.5 : ℝ) ≤ 14.5) y9 y10
    have t11 := trapezoid_exp_half_div_sq (by norm_num) (by norm_num : (14.5 : ℝ) ≤ 15.25) y10 y11
    have t12 := trapezoid_exp_half_div_sq (by norm_num) (by norm_num : (15.25 : ℝ) ≤ 16) y11 y12
    linarith
  have hG3_lb : (33.30 : ℝ) ≤ G3 (Real.exp 16) := by
    unfold G3
    rw [Real.log_exp]
    have hsqrt : Real.sqrt (Real.exp 16) = Real.exp (8 : ℕ) := by
      rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, sq, ← Real.exp_add]
      norm_num
    rw [hsqrt]
    have he8 := exp_ge_pow_nat 8
    have hnum : (33.30 : ℝ) ≤ 2 * (2.7182818283 : ℝ) ^ 8 / 16 ^ 2 * (1 + 4 / 16 + 48 / 16 ^ 2) := by
      norm_num
    nlinarith
  linarith [hsub, hmono_lim, htrap, hG3_lb]

theorem integral_100_le_G3 {x : ℝ} (hx : Real.exp 16 ≤ x) :
    ∫ t in (100 : ℝ)..x, 1 / (Real.sqrt t * (Real.log t) ^ 2) ≤ G3 x := by
  have h100_le : (100 : ℝ) ≤ Real.exp 16 := by
    have he16 := exp_ge_pow_nat 16
    have : (100 : ℝ) ≤ (2.7182818283 : ℝ) ^ 16 := by norm_num
    exact this.trans (by simpa using he16)
  have he16_gt1 : (1 : ℝ) < Real.exp 16 := by linarith
  have hsplit : ∫ t in (100 : ℝ)..x, 1 / (Real.sqrt t * (Real.log t) ^ 2) =
      (∫ t in (100 : ℝ)..(Real.exp 16), 1 / (Real.sqrt t * (Real.log t) ^ 2)) +
      ∫ t in (Real.exp 16)..x, 1 / (Real.sqrt t * (Real.log t) ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (contOn_inv_sqrt_log_sq (by norm_num) h100_le).intervalIntegrable
      (contOn_inv_sqrt_log_sq he16_gt1 hx).intervalIntegrable).symm
  rw [hsplit]
  linarith [integral_100_exp16_le_G3, integral_inv_sqrt_log_sq_le_G3 hx]

end ButheTheorem2RiemannPiSol
