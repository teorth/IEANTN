module

public import LeanLab.HelfgottMajor.Landau123

/-!
The open disk estimate used in Helfgott's residue bound.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor
open Filter
open scoped Topology

/-- LEAF. Class EASY. P0014 page 36, displays 4.16 and 4.17.
For the residue disk of radius five eighths, the limiting Landau factor is five.
The hypotheses require nonvanishing and a norm bound only on the open disk. -/
theorem landau_residue_open_disk (f : ℂ → ℂ) (hf : Differentiable ℂ f) (B : ℝ)
    (hzero : ∀ z ∈ Metric.ball (9 / 8 : ℂ) (5 / 8), f z ≠ 0)
    (hbound : ∀ z ∈ Metric.ball (9 / 8 : ℂ) (5 / 8), ‖f z‖ ≤ B) :
    ‖deriv f 1 / f 1‖ ≤ 5 * Real.log (B / ‖f (9 / 8)‖) := by
  let budget := Real.log (B / ‖f (9 / 8)‖)
  have hone : (1 : ℂ) ∈ Metric.closedBall (9 / 8 : ℂ) (1 / 8) := by
    rw [Metric.mem_closedBall, Complex.dist_eq,
      show (1 : ℂ) - 9 / 8 = ((-1 / 8 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hlim : Tendsto (fun R : ℝ => 2 * R * budget / (R - 1 / 8) ^ 2)
      (𝓝[<] (5 / 8)) (𝓝 (5 * budget)) := by
    have hc : ContinuousAt (fun R : ℝ => 2 * R * budget / (R - 1 / 8) ^ 2) (5 / 8) :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have hv : 2 * (5 / 8 : ℝ) * budget / (5 / 8 - 1 / 8) ^ 2 = 5 * budget := by ring
    simpa only [hv] using hc.tendsto.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT (show (1 / 8 : ℝ) < 5 / 8 by norm_num)] with R hR
  have hsub := Metric.closedBall_subset_ball (x := (9 / 8 : ℂ)) hR.2
  exact Landau123.landau_lemma f hf (9 / 8) (1 / 8) R B (by norm_num) hR.1
    (fun z hz => hzero z (hsub hz)) (fun z hz => hbound z (hsub hz)) 1 hone

example :
    ‖deriv (fun _ : ℂ => (1 : ℂ)) 1 / 1‖ ≤ 5 * Real.log (1 / ‖(1 : ℂ)‖) :=
  landau_residue_open_disk (fun _ => 1) (differentiable_const 1) 1
    (by simp) (by simp)

end LeanLab.HelfgottMajor
