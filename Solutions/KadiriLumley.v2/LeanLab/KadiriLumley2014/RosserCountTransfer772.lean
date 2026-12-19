/-
P0059 arXiv 1407.7902v1, pages 5 and 6, display 2.32, and page 11, Theorem 3.2 part d.
Count of zeta zeros with the two endpoint conventions.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.CountEndpoint399
import LeanLab.PNTPort.ZetaZeros.Sym

namespace LeanLab.KadiriLumley2014.Task399

open Filter Real Set Task259
open scoped Topology

/-- Section 2.5, the inclusive count as a sum of orders over the complex plane. -/
theorem inclusiveCount_eq_tsum_zeta_order (T : ℝ) :
    inclusiveCount T = ∑' z : ℂ, if 0 < z.im ∧ z.im ≤ T then
      ((analyticOrderAt riemannZeta z).toNat : ℝ) else 0 := by
  classical
  let S : Set ℂ := {z | riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}
  let f : ℂ → ℝ := fun z => if 0 < z.im ∧ z.im ≤ T then
    ((analyticOrderAt riemannZeta z).toNat : ℝ) else 0
  have hsum : inclusiveCount T = ∑' z : S, f z := by
    unfold inclusiveCount positiveZeroSum
    apply tsum_congr
    intro z
    change (if 0 < z.1.im then (analyticOrderNatAt riemannZeta z.1 : ℝ) *
      (if z.1.im ≤ T then 1 else 0) else 0) = f z
    by_cases h : 0 < z.1.im <;> by_cases hT : z.1.im ≤ T <;>
      simp [f, h, hT, analyticOrderNatAt]
  rw [hsum, tsum_subtype]
  apply tsum_congr
  intro z
  by_cases hz : z ∈ S
  · exact Set.indicator_of_mem hz f
  · rw [Set.indicator_of_notMem hz]
    by_cases h : 0 < z.im ∧ z.im ≤ T
    · have hnz : riemannZeta z ≠ 0 := by
        intro hzero
        apply hz
        refine ⟨hzero, ?_, lt_of_not_ge (fun hre => riemannZeta_ne_zero_of_one_le_re hre hzero)⟩
        by_contra! hre
        exact LeanLab.PNTPort.ZetaZeros.zeta_ne_zero_of_re_nonpos hre h.1.ne' hzero
      simp [h, analyticOrderAt_eq_zero.mpr (Or.inr hnz)]
    · simp [h]

/-- The strict zero count satisfies display 2.32 whenever its inclusive form does.
CONDITIONAL ON the inclusive form of Rosser's bound. -/
theorem rosserCountBound_of_inclusive
    (hCount : ∀ T : ℝ, 2 ≤ T → |inclusiveCount T - countMain T| ≤ countRemainder T) :
    RosserCountBound := by
  intro T hT
  have hupper := (abs_le.mp (hCount T hT)).2
  have hmono := zeroCount_le_inclusive T
  refine abs_le.mpr ⟨?_, by linarith⟩
  suffices countMain T - countRemainder T ≤ zeroCount T by linarith
  rcases hT.eq_or_lt with rfl | hT'
  · have hπ : 1 ≤ π := by linarith [Real.pi_gt_three]
    have hlog : Real.log (2 / (2 * π)) ≤ 0 :=
      Real.log_nonpos (by positivity) ((div_le_one₀ (by positivity)).mpr (by linarith))
    have hmain : countMain 2 ≤ 7 / 8 := by
      unfold countMain
      linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 2 / (2 * π)) hlog,
        show (0 : ℝ) ≤ 2 / (2 * π) by positivity]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hloglog : (-1 : ℝ) ≤ Real.log (Real.log 2) := by
      rw [Real.le_log_iff_exp_le (by linarith), Real.exp_neg]
      have he : 2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      exact (inv_anti₀ (by norm_num : (0 : ℝ) < 2) he).trans (by simpa using hlog2)
    unfold countRemainder
    linarith [zeroCount_nonneg 2]
  · have hT0 : 0 < T := by linarith
    have hlog : 0 < Real.log T := Real.log_pos (by linarith)
    have hcont : ContinuousAt (fun U => countMain U - countRemainder U) T := by
      unfold countMain countRemainder
      fun_prop (disch := positivity)
    apply le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun U => countMain U - countRemainder U) (𝓝[<] T) (𝓝 _))
    filter_upwards [Ioo_mem_nhdsLT hT'] with U hU
    have hle := inclusiveCount_le_zeroCount hU.2
    have herr := (abs_le.mp (hCount U hU.1.le)).1
    linarith

/-- The literal polynomial with the printed v2 on page 12 lies below the count envelope. -/
theorem printed_count_polynomial_lt {T : ℝ} (hT : 0 < T) :
    T / (2 * π) * Real.log T + (-Real.log (2 * π) / (2 * π) - 1) * T +
      0.137 * Real.log T + 0.443 * Real.log (Real.log T) + 2.463 <
      countMain T + countRemainder T := by
  have hπ : (1 : ℝ) < 2 * π := by linarith [Real.pi_gt_three]
  have hgap : 0 < (1 - 1 / (2 * π)) * T := by
    exact mul_pos (sub_pos.mpr ((div_lt_one₀ (by positivity)).mpr hπ)) hT
  have heq : countMain T + countRemainder T =
      T / (2 * π) * Real.log T + (-Real.log (2 * π) / (2 * π) - 1) * T +
        0.137 * Real.log T + 0.443 * Real.log (Real.log T) + 2.463 +
        (1 - 1 / (2 * π)) * T := by
    unfold countMain countRemainder
    rw [Real.log_div hT.ne' (by positivity)]
    ring
  rw [heq]
  exact lt_add_of_pos_right _ hgap

end LeanLab.KadiriLumley2014.Task399
