/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant (AI-assisted)
-/
import Remainder

/-!
# A limitation of independent pointwise error bounds

At `log x = 3157.89`, two real surrogates in the respective error intervals
can reverse Ramanujan's inequality. This says nothing against the inequality
for actual prime counts or the bound on ψ used to estimate them.
-/

namespace Ramanujan

open Real IEANTN

-- Bound the exponential from below by expanding the small positive remainder.
private lemma expLower {a : ℝ} (ha : a ≤ 48) :
    (∑ i ∈ Finset.range 8, (48 - a) ^ i / (i.factorial : ℝ)) / 2.7182818286 ^ 48 ≤
      exp (-a) := by
  calc
    _ ≤ exp (48 - a) / exp 1 ^ 48 := by
      have hr := sub_nonneg.mpr ha
      exact div_le_div₀ (exp_pos _).le (sum_le_exp_of_nonneg hr _) (by positivity)
        (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le _)
    _ = exp (-a) := by rw [exp_one_pow, ← exp_sub]; norm_num

private lemma radius {L A r s : ℝ} (hr : 0 < r) (hrL : r ^ 2 ≤ L)
    (hs : 0 ≤ s) (hLs : L ≤ s ^ 2) (ha : 0.84768363 * s ≤ 48)
    (hc : (|A| + 100000) / L ^ 8 ≤ 9.22319 * r *
      ((∑ i ∈ Finset.range 8, (48 - 0.84768363 * s) ^ i / (i.factorial : ℝ)) /
        2.7182818286 ^ 48)) :
    (|A| + 100000) / L ^ 8 ≤ 9.22319 * √L * exp (-0.84768363 * √L) := by
  have hl := (le_sqrt' hr).mpr hrL
  have hu := (sqrt_le_iff.mpr ⟨hs, hLs⟩)
  refine hc.trans ((mul_le_mul_of_nonneg_left (expLower ha) (by positivity)).trans ?_)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num))
    (exp_le_exp.mpr (by linarith only [hu])) (exp_pos _).le (by positivity)

private lemma inBar {x L A : ℝ} (hx : exp 3156.89 ≤ x) (he : log x = L)
    (hc : (|A| + 100000) / L ^ 8 ≤ 9.22319 * √L * exp (-0.84768363 * √L)) :
    |x * series L A - Li x| ≤ 9.22319 * x * √(log x) * exp (-0.84768363 * √(log x)) := by
  have hl := liLower hx
  have hu := liUpper hx
  rw [he] at hl hu ⊢
  have hx0 := (exp_pos _).trans_le hx
  have h := mul_le_mul_of_nonneg_left hc hx0.le
  have hs : 0 ≤ x / L ^ 8 := by positivity
  unfold series at hl hu ⊢
  simp only [div_eq_mul_inv] at hs h hl hu ⊢
  rw [abs_le]
  constructor
  · linarith only [h, hu, mul_le_mul_of_nonneg_right (neg_le_abs A) hs]
  · linarith only [h, hl, mul_le_mul_of_nonneg_right (le_abs_self A) hs]

/-- The two independent error bars alone do not imply a positive gap at this point. -/
theorem independentBars :
    ∃ x p q : ℝ, x = exp 3157.89 ∧ 0 ≤ p ∧ 0 ≤ q ∧
      |p - Li x| ≤ 9.22319 * x * √(log x) * exp (-0.84768363 * √(log x)) ∧
      |q - Li (x / exp 1)| ≤ 9.22319 * (x / exp 1) * √(log (x / exp 1)) *
        exp (-0.84768363 * √(log (x / exp 1))) ∧
      exp 1 * x / log x * q < p ^ 2 := by
  let x := exp 3157.89
  have hx : 0 < x := exp_pos _
  have hxL : log x = 3157.89 := log_exp _
  have hy : x / exp 1 = exp 3156.89 := by unfold x; rw [← exp_sub]; norm_num
  have hyL : log (x / exp 1) = 3156.89 := by rw [hy, log_exp]
  refine ⟨x, x * series 3157.89 10515790000,
    (x / exp 1) * series 3156.89 (-10566920000), rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold series; positivity
  · exact mul_nonneg (by positivity) (by norm_num [series])
  · apply inBar (exp_le_exp.mpr (by norm_num : (3156.89 : ℝ) ≤ 3157.89)) hxL
    exact radius (r := 56.195106548) (s := 56.195106549) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  · apply inBar hy.ge hyL
    exact radius (r := 56.186208272) (s := 56.186208273) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  · rw [hxL, mul_pow]
    calc
      _ = x ^ 2 * (series 3156.89 (-10566920000) / 3157.89) := by
        have := exp_pos 1
        field_simp
      _ < _ := mul_lt_mul_of_pos_left (by norm_num [series]) (by positivity)

end Ramanujan
