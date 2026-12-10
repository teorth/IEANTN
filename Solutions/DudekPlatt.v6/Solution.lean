/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rahim Iqbal (AI-assisted)
-/
import IEANTN.Nodes.DudekPlatt.v3.Conclusions
import IEANTN.Nodes.DudekPlatt.v6.Conclusions
import IEANTN.Nodes.DudekPlattNumerics.v5.Conclusions

/-!
# Solution: `DudekPlatt.v6`

Instantiates the repaired `DudekPlatt.v3.criterion` for both routes of Issue #63:
1. `DudekPlatt.v6.challenge_ramanujan_inequality_9657_8` (Route A, `R = 6.455`,
   `xₐ = exp(9656.8)`, `mₐ = −3101`, `Mₐ = 3341`, clearing `log x = 9657.8` with `> 6.16`
   log-units of slack).
2. `DudekPlatt.v6.challenge_ramanujan_inequality_9393` (Route B1, `R = 6.315`,
   `xₐ = exp(9392)`, `mₐ = −3014.55`, `Mₐ = 3254.65`, clearing `log x = 9393` with `> 0.51`
   log-units of slack, beating both `DudekPlatt.v4`'s `exp(9401)` and Footnote 1's unrepaired
   `exp(9394)`).
-/

open Real IEANTN DudekPlatt.v3

namespace DudekPlattV6Sol

lemma threshold_routeA (x : ℝ) (hx : Real.exp (96578 / 10) < x) :
    εUpper 3341 x - εLower (-3101) (Real.exp (96568 / 10)) x < Real.log x := by
  have hL : (96578 / 10 : ℝ) < Real.log x := by
    have := Real.log_lt_log (by positivity) hx; simpa using this
  have hL0 : (0 : ℝ) < Real.log x := by linarith
  have hxa : Real.log (Real.exp (96568 / 10)) = 96568 / 10 := Real.log_exp _
  rw [show εLower (-3101) (Real.exp (96568 / 10)) x = εNeg (-3101) (Real.exp (96568 / 10)) x from
    by simp [εLower]]
  simp only [εUpper, εNeg, hxa]
  have key : ∀ c : ℝ, ∀ k : ℕ, 0 ≤ c → c / Real.log x ^ k ≤ c / (96578 / 10) ^ k := by
    intro c k hc
    exact div_le_div_of_nonneg_left hc (by positivity) (pow_le_pow_left₀ (by norm_num) hL.le k)
  have h1 : (2 * 3341 + 132 : ℝ) / Real.log x ≤ (2 * 3341 + 132) / (96578 / 10) := by
    simpa using key (2 * 3341 + 132) 1 (by norm_num)
  have h2 : (4 * 3341 + 288 : ℝ) / Real.log x ^ 2 ≤ (4 * 3341 + 288) / (96578 / 10) ^ 2 :=
    key _ 2 (by norm_num)
  have h3 : (12 * 3341 + 576 : ℝ) / Real.log x ^ 3 ≤ (12 * 3341 + 576) / (96578 / 10) ^ 3 :=
    key _ 3 (by norm_num)
  have h4 : (48 * 3341 : ℝ) / Real.log x ^ 4 ≤ (48 * 3341) / (96578 / 10) ^ 4 :=
    key _ 4 (by norm_num)
  have h5 : ((3341 : ℝ) ^ 2) / Real.log x ^ 5 ≤ ((3341 : ℝ) ^ 2) / (96578 / 10) ^ 5 :=
    key _ 5 (by norm_num)
  have n1 : (0 : ℝ) ≤ 364 / Real.log x := by positivity
  have n2 : (0 : ℝ) ≤ 381 / Real.log x ^ 2 := by positivity
  have n3 : (0 : ℝ) ≤ 238 / Real.log x ^ 3 := by positivity
  have n4 : (0 : ℝ) ≤ 97 / Real.log x ^ 4 := by positivity
  have n5 : (0 : ℝ) ≤ 30 / Real.log x ^ 5 := by positivity
  have n6 : (0 : ℝ) ≤ 8 / Real.log x ^ 6 := by positivity
  have hc : ((1 : ℝ) + 1 / (96568 / 10)) ^ 6 * (-3101) ≥ -3102.93 := by norm_num
  linarith [hL, h1, h2, h3, h4, h5, n1, n2, n3, n4, n5, n6, hc]

lemma threshold_9393 (x : ℝ) (hx : Real.exp 9393 < x) :
    εUpper (65093 / 20) x - εLower (-60291 / 20) (Real.exp 9392) x < Real.log x := by
  have hL : (9393 : ℝ) < Real.log x := by
    have := Real.log_lt_log (by positivity) hx; simpa using this
  have hL0 : (0 : ℝ) < Real.log x := by linarith
  have hxa : Real.log (Real.exp 9392) = 9392 := Real.log_exp _
  rw [show εLower (-60291 / 20) (Real.exp 9392) x = εNeg (-60291 / 20) (Real.exp 9392) x from by
    unfold εLower
    split_ifs with h
    · norm_num at h
    · rfl]
  simp only [εUpper, εNeg, hxa]
  have key : ∀ c : ℝ, ∀ k : ℕ, 0 ≤ c → c / Real.log x ^ k ≤ c / 9393 ^ k := by
    intro c k hc
    exact div_le_div_of_nonneg_left hc (by positivity) (pow_le_pow_left₀ (by norm_num) hL.le k)
  have h1 : (2 * (65093 / 20) + 132 : ℝ) / Real.log x ≤ (2 * (65093 / 20) + 132) / 9393 := by
    simpa using key (2 * (65093 / 20) + 132) 1 (by norm_num)
  have h2 : (4 * (65093 / 20) + 288 : ℝ) / Real.log x ^ 2 ≤
      (4 * (65093 / 20) + 288) / 9393 ^ 2 := key _ 2 (by norm_num)
  have h3 : (12 * (65093 / 20) + 576 : ℝ) / Real.log x ^ 3 ≤
      (12 * (65093 / 20) + 576) / 9393 ^ 3 := key _ 3 (by norm_num)
  have h4 : (48 * (65093 / 20) : ℝ) / Real.log x ^ 4 ≤ (48 * (65093 / 20)) / 9393 ^ 4 :=
    key _ 4 (by norm_num)
  have h5 : ((65093 / 20 : ℝ) ^ 2) / Real.log x ^ 5 ≤ ((65093 / 20 : ℝ) ^ 2) / 9393 ^ 5 :=
    key _ 5 (by norm_num)
  have n1 : (0 : ℝ) ≤ 364 / Real.log x := by positivity
  have n2 : (0 : ℝ) ≤ 381 / Real.log x ^ 2 := by positivity
  have n3 : (0 : ℝ) ≤ 238 / Real.log x ^ 3 := by positivity
  have n4 : (0 : ℝ) ≤ 97 / Real.log x ^ 4 := by positivity
  have n5 : (0 : ℝ) ≤ 30 / Real.log x ^ 5 := by positivity
  have n6 : (0 : ℝ) ≤ 8 / Real.log x ^ 6 := by positivity
  have hc : ((1 : ℝ) + 1 / 9392) ^ 6 * (-60291 / 20) ≥ -3016.48 := by norm_num
  linarith [hL, h1, h2, h3, h4, h5, n1, n2, n3, n4, n5, n6, hc]

end DudekPlattV6Sol

theorem DudekPlatt.v6.challenge_ramanujan_inequality_9657_8
    (dudekplatt_v3_criterion : DudekPlatt.v3.criterion)
    (dudekplattnumerics_v5_pi_two_sided_route_a : DudekPlattNumerics.v5.pi_two_sided_route_a) :
    DudekPlatt.v6.ramanujan_inequality_9657_8 := by
  intro x hx
  have h9657 : (9657.8 : ℝ) = 96578 / 10 := by norm_num
  have h9656 : (9656.8 : ℝ) = 96568 / 10 := by norm_num
  rw [h9657] at hx
  have hxa1 : (1 : ℝ) < Real.exp (96568 / 10) := by
    linarith [Real.add_one_le_exp (96568 / 10 : ℝ)]
  have hexa : Real.exp 1 * Real.exp (96568 / 10) = Real.exp (96578 / 10) := by
    rw [← Real.exp_add]; norm_num
  have hnum := dudekplattnumerics_v5_pi_two_sided_route_a
  simp only [DudekPlattNumerics.v5.pi_two_sided_route_a, IEANTN.margin, pow_zero, one_mul,
    h9656] at hnum
  refine dudekplatt_v3_criterion (-3101) 3341 (Real.exp (96568 / 10)) (Real.exp (96578 / 10))
    hxa1 ?_ ?_ (le_of_eq hexa) DudekPlattV6Sol.threshold_routeA x hx
  · intro y hy
    have e : DudekPlatt.v3.mainTerm y + (-3101) * y / Real.log y ^ (6 : ℕ) =
        DudekPlattNumerics.v5.mainTerm y - 3101 * (y / Real.log y ^ (6 : ℕ)) := by
      simp only [DudekPlatt.v3.mainTerm, DudekPlattNumerics.v5.mainTerm]; ring
    rw [e]; exact (hnum y hy).1
  · intro y hy
    rw [hexa] at hy
    have e : DudekPlatt.v3.mainTerm y + 3341 * y / Real.log y ^ (6 : ℕ) =
        DudekPlattNumerics.v5.mainTerm y + 3341 * (y / Real.log y ^ (6 : ℕ)) := by
      simp only [DudekPlatt.v3.mainTerm, DudekPlattNumerics.v5.mainTerm]; ring
    rw [e]; exact (hnum y (lt_trans (Real.exp_lt_exp.mpr (by norm_num)) hy)).2

theorem DudekPlatt.v6.challenge_ramanujan_inequality_9393
    (dudekplatt_v3_criterion : DudekPlatt.v3.criterion)
    (dudekplattnumerics_v5_pi_two_sided_footnote_9392 : DudekPlattNumerics.v5.pi_two_sided_footnote_9392) :
    DudekPlatt.v6.ramanujan_inequality_9393 := by
  intro x hx
  have hxa1 : (1 : ℝ) < Real.exp 9392 := by linarith [Real.add_one_le_exp (9392 : ℝ)]
  have hexa : Real.exp 1 * Real.exp 9392 = Real.exp 9393 := by rw [← Real.exp_add]; norm_num
  have hnum := dudekplattnumerics_v5_pi_two_sided_footnote_9392
  simp only [DudekPlattNumerics.v5.pi_two_sided_footnote_9392, IEANTN.margin, pow_zero,
    one_mul] at hnum
  refine dudekplatt_v3_criterion (-60291 / 20) (65093 / 20) (Real.exp 9392) (Real.exp 9393)
    hxa1 ?_ ?_ (le_of_eq hexa) DudekPlattV6Sol.threshold_9393 x hx
  · intro y hy
    have e : DudekPlatt.v3.mainTerm y + (-60291 / 20) * y / Real.log y ^ (6 : ℕ) =
        DudekPlattNumerics.v5.mainTerm y - 3014.55 * (y / Real.log y ^ (6 : ℕ)) := by
      simp only [DudekPlatt.v3.mainTerm, DudekPlattNumerics.v5.mainTerm]; ring
    rw [e]; exact (hnum y hy).1
  · intro y hy
    rw [hexa] at hy
    have e : DudekPlatt.v3.mainTerm y + (65093 / 20) * y / Real.log y ^ (6 : ℕ) =
        DudekPlattNumerics.v5.mainTerm y + 3254.65 * (y / Real.log y ^ (6 : ℕ)) := by
      simp only [DudekPlatt.v3.mainTerm, DudekPlattNumerics.v5.mainTerm]; ring
    rw [e]; exact (hnum y (lt_trans (Real.exp_lt_exp.mpr (by norm_num)) hy)).2
