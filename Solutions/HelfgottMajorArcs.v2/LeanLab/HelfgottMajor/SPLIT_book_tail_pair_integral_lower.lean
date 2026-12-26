module

public import LeanLab.HelfgottMajor.S16GaussTail
public import LeanLab.HelfgottMajor.SPLIT_book_tail_ratio_mul_cutoff

/-!
A simple lower comparison for the two tail integrals.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor
open Real

/-- LEAF. Class EASY. P0014 pages 41 and 42, displays 4.36 and 4.40.
The two branch integrals exceed the corresponding cutoff weights times
the density logarithm, with coefficients 4.2 and 3.04 over the ratio.
The small side keeps its separate allowance in the exponential term. -/
theorem book_tail_pair_integral_lower (q : ℕ) [NeZero q] (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    4.2 * exp (-0.1598 * T) * log (q * T / (2 * π)) +
      (3.04 / (T / (π * δ) ^ 2)) * exp (-0.1065 * (T / (π * δ) ^ 2) * T) *
        log (q * T / (2 * π)) ≤
    (4.226 - 1 / 10 ^ 6) * TailIntegral123.expTailIntegral q T +
      4.226 * TailIntegral123.gaussianTailIntegral q δ T := by
  have h100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hqT : T ≤ (q : ℝ) * T := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hq hT0.le
  let L := log ((q : ℝ) * T / (2 * π))
  have hL : 0 ≤ L := log_nonneg (by
    rw [le_div_iff₀ (by positivity), one_mul]
    linarith [pi_lt_four])
  let p := (π * δ) ^ 2
  let r := T / p
  let a := 0.1065 / p
  have hp : 0 < p := sq_pos_of_ne_zero (mul_ne_zero pi_ne_zero hδ)
  have hr : 0 < r := div_pos hT0 hp
  have hz : 157 ≤ r * T :=
    (show (157 : ℝ) ≤ 16 * π ^ 2 by nlinarith [pi_gt_d2, sq_nonneg (π - 3.14)]).trans
      (book_tail_ratio_mul_cutoff δ T hδ ((le_max_left _ _).trans hT))
  let F := 1 - 1 / (0.213 * r * T)
  have hF : (29 : ℝ) / 30 ≤ F := by
    have hDen : (30 : ℝ) ≤ 0.213 * r * T := by linarith only [hz]
    have hInv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 30) hDen
    dsimp [F]
    linarith only [hInv]
  have he := S16LargeNumeric.expTail_lower q T h100
  have hg := S16GaussTail.gaussTail_lower_proved q δ T hδ hT
  have he' : 4.2 * exp (-0.1598 * T) * L ≤
      (4.226 - 1 / 10 ^ 6) * TailIntegral123.expTailIntegral q T := by
    have hC : (4.2 : ℝ) ≤ (4.226 - 1 / 10 ^ 6) / (2 * π * 0.1598) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [pi_lt_d4]
    calc
      _ ≤ ((4.226 - 1 / 10 ^ 6) / (2 * π * 0.1598)) * exp (-0.1598 * T) * L := by gcongr
      _ = (4.226 - 1 / 10 ^ 6) * (exp (-0.1598 * T) * L / (2 * π * 0.1598)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by norm_num)
  let G := exp (-a * T ^ 2) * (L / (2 * π)) *
    ((1 - 1 / (2 * a * T ^ 2)) / (2 * a * T))
  change G ≤ _ at hg
  have hGform : G = exp (-0.1065 * r * T) * (L / r) * (F / (2 * π * 0.213)) := by
    have h1 : -a * T ^ 2 = -0.1065 * r * T := by dsimp [a, r]; ring
    have h2 : 2 * a * T ^ 2 = 0.213 * r * T := by dsimp [a, r]; ring
    have h3 : 2 * a * T = 0.213 * r := by dsimp [a, r]; ring
    dsimp only [G, F]
    rw [h1, h2, h3]
    field_simp [pi_ne_zero, hr.ne']
  have hg' : (3.04 / r) * exp (-0.1065 * r * T) * L ≤
      4.226 * TailIntegral123.gaussianTailIntegral q δ T := by
    have hC : (3.04 : ℝ) ≤ 4.226 * (F / (2 * π * 0.213)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      linarith only [hF, pi_lt_d4]
    have hw : 0 ≤ exp (-0.1065 * r * T) * (L / r) := by positivity
    calc
      _ = 3.04 * (exp (-0.1065 * r * T) * (L / r)) := by ring
      _ ≤ (4.226 * (F / (2 * π * 0.213))) * (exp (-0.1065 * r * T) * (L / r)) :=
        mul_le_mul_of_nonneg_right hC hw
      _ = 4.226 * G := by rw [hGform]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg (by norm_num)
  exact add_le_add he' hg'

end LeanLab.HelfgottMajor
