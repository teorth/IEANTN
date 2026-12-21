module

public import LeanLab.HelfgottMajor.S11TailSplit
public import LeanLab.HelfgottMajor.Prep1121TailRepair

/-!
S11 fourth pass on the tail unit, built on S11TailSplit. Calculus on the decreasing majorant
`smallEnv` of display 3.3, P0014 Lemma 4.3, page 38, displays 4.26 to 4.28, with no zeros and
no characters:

* `smallEnvDeriv`: the weight - f' of displays 4.27 and 4.28.
* PROVED `smallEnvDeriv_nonneg`: - f' is nonnegative for t at least 1, so f decreases.

AI wrote this Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor.S11TailSmallLayer
open Real MeasureTheory LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.SplitGaussian123 LeanLab.HelfgottMajor.S11TailSplit

/-- Minus the derivative of `S11TailSplit.smallEnv`, the weight - f' of displays 4.27 and 4.28,
P0014 page 38, for f the majorant of display 3.3, page 10. For t above 0,
smallEnv δ t = e^(π/2)/2 (sqrt t + 2 π^(3/2) |δ|) e^(- π t / 4). -/
noncomputable def smallEnvDeriv (δ t : ℝ) : ℝ :=
  exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) *
    exp (-(π / 4) * t)

/-- PROVED. P0014 page 38, the hypothesis of Lemma 4.3 that f decreases: - f' is nonnegative
for t at least 1, since π/4 times sqrt t is at least π/4, above 1/2. -/
theorem smallEnvDeriv_nonneg (δ : ℝ) {t : ℝ} (ht : 1 ≤ t) : 0 ≤ smallEnvDeriv δ t := by
  unfold smallEnvDeriv
  have hs : 1 ≤ sqrt t := by rw [show (1 : ℝ) = sqrt 1 by simp]; exact sqrt_le_sqrt ht
  have hc : 0 ≤ 2 * π ^ ((3 : ℝ) / 2) * |δ| := by positivity
  have hinv : 1 / (2 * sqrt t) ≤ 1 / 2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hpi : (1 : ℝ) / 2 ≤ π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) := by
    have h3 := pi_gt_three
    nlinarith
  have hk : 0 ≤ π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t) := by
    linarith
  positivity

end LeanLab.HelfgottMajor.S11TailSmallLayer

