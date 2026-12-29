/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Stieltjes
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Partial summation from ψ to the Riemann prime counting function

Use Joshua Pinckard's Stieltjes identity and integrability lemmas from
`ButheNumericsRiemannPi.v1`. As in `Buthe2016Repair.v1/Transfer.lean`, retain
both endpoints of the antiderivative to absorb the initial error.
-/

open IEANTN Real MeasureTheory ButheNumericsRiemannPi.v1.Dev

namespace Johnston.v3

private lemma integral_bound {a b x : ℝ} (hb : 1 < b) (hx : b ≤ x)
    (h : ∀ t ∈ Set.Icc b x, |Chebyshev.psi t - t| ≤ 0.53 * (a * √t * log t ^ 2)) :
    |∫ t in b..x, (t - Chebyshev.psi t) / (t * log t ^ 2)| ≤
      1.06 * a * (√x - √b) := by
  let g : ℝ → ℝ := fun t ↦ 1.06 * a * (1 / (2 * √t))
  have hg : IntervalIntegrable g volume b x := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : 0 < t := zero_lt_one.trans (hb.trans_le ht.1)
    unfold g
    fun_prop (disch := positivity)
  have hc : ∫ t in b..x, g t = 1.06 * a * √x - 1.06 * a * √b := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ 1.06 * a * √t) ?_ hg
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : 0 < t := zero_lt_one.trans (hb.trans_le ht.1)
    exact (hasDerivAt_sqrt ht0.ne').const_mul (1.06 * a)
  rw [mul_sub, ← hc]
  refine (intervalIntegral.abs_integral_le_integral_abs hx).trans
    (intervalIntegral.integral_mono_on hx (intervalIntegrable_t_sub_psi_div hb hx).abs hg ?_)
  intro t ht
  have ht0 : 0 < t := zero_lt_one.trans (hb.trans_le ht.1)
  have hl : 0 < log t := log_pos (hb.trans_le ht.1)
  have hs : 0 < √t := sqrt_pos.mpr ht0
  rw [abs_div, abs_sub_comm, abs_of_pos (by positivity : 0 < t * log t ^ 2)]
  refine (div_le_div_of_nonneg_right (h t ht) (by positivity : 0 ≤ t * log t ^ 2)).trans_eq ?_
  unfold g
  field_simp
  rw [sq_sqrt ht0.le]
  ring

lemma summation {a x : ℝ} (ha : 1 ≤ a) (hx : 10 ^ (19 : ℕ) ≤ x)
    (hb : |li (10 ^ (19 : ℕ)) - riemannPrimeCounting (10 ^ (19 : ℕ))| <
      √(10 ^ (19 : ℕ)) / log (10 ^ (19 : ℕ)))
    (h : ∀ t ∈ Set.Icc (10 ^ (19 : ℕ) : ℝ) x,
      |Chebyshev.psi t - t| ≤ 0.53 * (a * √t * log t ^ 2))
    (h0 : |Chebyshev.psi (10 ^ (19 : ℕ)) - 10 ^ (19 : ℕ)| ≤ 16 * √(10 ^ (19 : ℕ))) :
    |riemannPrimeCounting x - li x| ≤ 0.8 * (a * √x * log x) := by
  set b := (10 : ℝ) ^ (19 : ℕ) with heq
  have hb2 : 2 ≤ b := by rw [heq]; norm_num
  have hl : 17 ≤ log b := by
    have hlog := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 30)
      (show (2 : ℝ) ^ 30 ≤ b by rw [heq]; norm_num)
    rw [log_pow] at hlog
    push_cast at hlog
    linarith only [hlog, log_two_gt_d9]
  have hlx := hl.trans (log_le_log (by linarith) hx)
  have hlb : 0 < log b := by linarith
  have hxlog : 0 < log x := by linarith
  have hc : |li b - riemannPrimeCounting b - (b - Chebyshev.psi b) / log b| ≤
      1.06 * a * √b := by
    have hp : |(b - Chebyshev.psi b) / log b| ≤ 16 * √b / log b := by
      rw [abs_div, abs_sub_comm, abs_of_pos hlb]
      exact div_le_div_of_nonneg_right h0 hlb.le
    rw [sub_eq_add_neg (li b - riemannPrimeCounting b)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    refine (add_le_add hb.le hp).trans ?_
    rw [← add_div]
    calc
      _ ≤ √b := by
        rw [div_le_iff₀ hlb]
        linarith only [mul_le_mul_of_nonneg_left hl (sqrt_nonneg b)]
      _ ≤ _ := le_mul_of_one_le_left (sqrt_nonneg b) (by linarith only [ha])
  have he : |(x - Chebyshev.psi x) / log x| ≤ 0.53 * (a * √x * log x) := by
    rw [abs_div, abs_sub_comm, abs_of_pos hxlog, div_le_iff₀ hxlog]
    exact (h x ⟨hx, le_rfl⟩).trans_eq (by ring)
  rw [abs_sub_comm, li_sub_riemannPrimeCounting_eq hb2 hx]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hc he))
    (integral_bound (one_lt_two.trans_le hb2) hx h)).trans ?_)
  have hax : 0 ≤ a * √x := mul_nonneg (by linarith) (sqrt_nonneg x)
  linarith only [hax, mul_le_mul_of_nonneg_left hlx hax]

end Johnston.v3
