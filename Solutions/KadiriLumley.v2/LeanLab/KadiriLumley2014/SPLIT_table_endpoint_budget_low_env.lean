/-
P0059, Kadiri and Lumley 2014, arXiv 1407.7902v1, pages 8 and 9 Lemma 2.6 displays 2.50 to 2.58,
page 9 Theorem 2.7 display 2.64 and Table 2 on page 13. Second SPLIT of table_endpoint_budget_low
from SPLIT_table_endpoint_budget.lean, ROUTE BURST S1 burst-20261127, unit S1-05 p3, the analogue
for the sixteen rows of log index at most 57 of step tablehighd of burst-20261124.
The first split bounds the zeros up to H = 3.061e10 by their actual sum, a step the paper does
not take. This file uses instead the paper's own envelope for that range, Sigma0 + Sigma1 +
Sigma2 of Lemma 2.6 bounded by (B0 + B1 + B2) X^(-1/2), and the zeros above H through the
Platt and Trudgian height 3e12 as in SPLIT_endpoint_high_height_zero_tail_low.lean. The numeric
check of display 2.64 with these budgets is PROVED here for all sixteen rows, with certified
rational margins 0.0026 at row 45 up to 0.0211 at row 57, in units of (e^u - 1) X.
Uncertified inputs: the envelope values envelope_low at point iii of
notes/burst-20261115/scripts/actualzeros_rows/row_00.json to row_15.json.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.SPLIT_endpoint_high_height_zero_tail_low
import LeanLab.HelfgottMajor.Feed1122ZetaLowBox

namespace LeanLab.KadiriLumley2014.Task92
open Real Set MeasureTheory Finset
open Task64

/-- Per row budget for the Lemma 2.6 envelope (B0 + B1 + B2) X^(-1/2) of the zeros of ordinate
at most H = 3.061e10, the sixteen rows of log index at most 57 of Table 2 on page 13; data only,
the uncertified falsifier values envelope_low at point iii in
notes/burst-20261115/scripts/actualzeros_rows/row_00.json to row_15.json, rounded up at the fifth
decimal and raised by 1e-5. -/
noncomputable def lowRowEnvelopeBudgetS1k : ℕ → ℝ
  | 0 => 0.87365 | 43 => 0.86243 | 44 => 0.87728 | 45 => 0.87370
  | 46 => 0.86170 | 47 => 0.82114 | 48 => 0.80417 | 49 => 0.82689
  | 50 => 0.78883 | 51 => 0.70380 | 52 => 0.55704 | 53 => 0.38332
  | 54 => 0.24688 | 55 => 0.15243 | 56 => 0.09459 | 57 => 0.05741
  | _ => 0

/-- The envelope budget is nonnegative on every Table 2 row of log index at most 57. -/
theorem lowRowEnvelopeBudgetS1k_nonneg {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57) : 0 ≤ lowRowEnvelopeBudgetS1k r.logIndex := by
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hlow <;> try omega
  all_goals
    simp only [lowRowEnvelopeBudgetS1k]
    norm_num


end LeanLab.KadiriLumley2014.Task92

namespace LeanLab.KadiriLumley2014.Task399

open Real Set MeasureTheory
open Task259

/-- LEAF. Page 7 display 2.46. Source 4, arXiv 1310.6374 pages 8 and 9,
Corollary 2.6 and display 2.23, applies the Rosser count bound to the reciprocal
power on the finite interval. No verified RH height or density input is needed. -/
theorem power_interval_S1k {m : ℕ} {T1 : ℝ}
    (hm : 2 ≤ m) (hT0 : 1132491 ≤ T1) (hTH : T1 ≤ 30610000000)
    (hCount : RosserCountBound) :
    positiveZeroSum (fun ρ => if T1 < ρ.im ∧ ρ.im ≤ 30610000000 then
      1 / ρ.im ^ (m + 1) else 0) ≤ zeroS2 m T1 := by
  have hm1 : 0 < m := by omega
  have hT1 : (0 : ℝ) < T1 := by linarith
  have hcont : ContinuousOn (fun t : ℝ => 1 / t ^ (m + 1)) (Icc T1 30610000000) := by
    apply ContinuousOn.div continuousOn_const
    · exact continuousOn_id.pow (m + 1)
    · intro t ht
      exact pow_ne_zero _ (hT1.trans_le ht.1).ne'
  have hcont' : ContinuousOn (fun t : ℝ => -((m : ℝ) + 1) / t ^ (m + 2))
      (Icc T1 30610000000) := by
    apply ContinuousOn.div continuousOn_const
    · exact continuousOn_id.pow (m + 2)
    · intro t ht
      exact pow_ne_zero _ (hT1.trans_le ht.1).ne'
  have hi : IntervalIntegrable (fun t : ℝ => -((m : ℝ) + 1) / t ^ (m + 2))
      volume T1 30610000000 := hcont'.intervalIntegrable_of_Icc hTH
  have hderiv : ∀ t ∈ Icc T1 30610000000,
      HasDerivAt (fun t : ℝ => 1 / t ^ (m + 1)) (-((m : ℝ) + 1) / t ^ (m + 2)) t :=
    fun t ht => reciprocal_power_derivative m (hT1.trans_le ht.1)
  have hnn : ∀ t ∈ Icc T1 30610000000, 0 ≤ 1 / t ^ (m + 1) := by
    intro t ht
    have h : (0 : ℝ) < t := hT1.trans_le ht.1
    positivity
  have hnp : ∀ t ∈ Icc T1 30610000000, -((m : ℝ) + 1) / t ^ (m + 2) ≤ 0 := by
    intro t ht
    have h : (0 : ℝ) < t := hT1.trans_le ht.1
    have h2 : (0 : ℝ) < t ^ (m + 2) := by positivity
    have h3 : (-((m : ℝ) + 1)) ≤ 0 := by
      have : (0 : ℝ) ≤ (m : ℝ) := by positivity
      linarith
    exact div_nonpos_of_nonpos_of_nonneg h3 h2.le
  have hmaster := rosser_window_bound_S1k (U := T1) (V := 30610000000)
    (φ := fun t : ℝ => 1 / t ^ (m + 1)) (φ' := fun t : ℝ => -((m : ℝ) + 1) / t ^ (m + 2))
    hT0 hTH hcont hderiv hi hnn hnp hCount
  have hint : (∫ t in T1..(30610000000 : ℝ), Real.log (t / (2 * π)) * (1 / t ^ (m + 1))) =
      (1 + (m : ℝ) * Real.log (T1 / (2 * π))) / ((m : ℝ) ^ 2 * T1 ^ m) -
        (1 + (m : ℝ) * Real.log ((30610000000 : ℝ) / (2 * π))) /
          ((m : ℝ) ^ 2 * (30610000000 : ℝ) ^ m) := by
    have h := integral_log_div_power_S1k hm1 (c := 2 * π) (U := T1) (V := 30610000000)
      (by positivity) hT1 hTH
    rw [← h]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  have hS2 : zeroS2 m T1 = (1 / (2 * π) + countQ T1) *
      (∫ t in T1..(30610000000 : ℝ), Real.log (t / (2 * π)) * (1 / t ^ (m + 1))) +
        2 * countRemainder T1 / T1 ^ (m + 1) := by
    rw [hint]
    unfold zeroS2
    ring
  rw [hS2]
  simpa only [mul_one_div] using hmaster

end LeanLab.KadiriLumley2014.Task399

namespace LeanLab.KadiriLumley2014.Task92

open Real Set MeasureTheory Finset
open Task64

section S1kPieces

open Real Complex
open Set MeasureTheory intervalIntegral
open Finset Task64 Task259 Task399
open scoped ComplexConjugate

/-- `ζ(1/2) ≠ 0`: the second order Euler–Maclaurin formula with two Bernoulli terms,
`ζ(s) = (s+2)(s+3)/(12(s-1)) - s(s+1)/2 ∫_1^∞ B₂({u}) u^(-s-2) du` for `Re s > 0`
(`HelfgottMajor/Feed1122ZetaLowBox.riemannZeta_eq_EM2`), reads at `s = 1/2` as
`ζ(1/2) = -35/24 - (3/8) I` with `‖I‖ ≤ 1/9`, hence `‖ζ(1/2) + 35/24‖ ≤ 1/24 < 35/24`. -/
private theorem zeta_half_ne_zero_S1k : riemannZeta (((1 : ℝ) / 2 : ℝ) : ℂ) ≠ 0 := by
  set I : ℂ := ∫ u in Set.Ioi (1 : ℝ),
      (((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ) : ℂ) *
        (u : ℂ) ^ (-(((1 : ℝ) / 2 : ℝ) : ℂ) - 2) with hIdef
  have hform := LeanLab.HelfgottMajor.Feed1122ZetaLowBox.riemannZeta_eq_EM2
    (s := (((1 : ℝ) / 2 : ℝ) : ℂ)) (by norm_num) (by norm_num)
  have hI : ‖I‖ ≤ 1 / 9 := by
    have h := LeanLab.HelfgottMajor.Feed1122ZetaLowBox.norm_EM2_int_le
      (s := (((1 : ℝ) / 2 : ℝ) : ℂ)) (by norm_num)
    rw [hIdef]
    convert h using 2
    all_goals try with_reducible_and_instances rfl
    norm_num
  have hEq : riemannZeta (((1 : ℝ) / 2 : ℝ) : ℂ) =
      -(((35 : ℝ) / 24 : ℝ) : ℂ) - ((((3 : ℝ) / 8 : ℝ)) : ℂ) * I := by
    rw [hform, ← hIdef]
    norm_num
  intro h0
  have hsplit : -(((35 : ℝ) / 24 : ℝ) : ℂ) - ((((3 : ℝ) / 8 : ℝ)) : ℂ) * I = 0 := by
    rw [← hEq]
    exact h0
  have h0' : -(((35 : ℝ) / 24 : ℝ) : ℂ) = ((((3 : ℝ) / 8 : ℝ)) : ℂ) * I :=
    sub_eq_zero.mp hsplit
  have h1 : (((35 : ℝ) / 24 : ℝ) : ℂ) = -((((3 : ℝ) / 8 : ℝ)) * I) := by
    rw [← h0', neg_neg]
  have h2 : ‖(((35 : ℝ) / 24 : ℝ) : ℂ)‖ ≤ (3 / 8) * ‖I‖ := by
    rw [h1, norm_neg, norm_mul]
    have h3 : ‖(((3 : ℝ) / 8 : ℝ) : ℂ)‖ = 3 / 8 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    rw [h3]
  have h4 : ‖(((35 : ℝ) / 24 : ℝ) : ℂ)‖ = 35 / 24 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  rw [h4] at h2
  nlinarith [hI, norm_nonneg I]

/-- Both conjugate zeros have the same summand in display 2.19. -/
theorem zeroSummand_conj_lowEnv {m : ℕ} {δ u X : ℝ} (hδ : 0 ≤ δ)
    (ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    zeroSummand m δ u X (stripZeroConjS1k ρ) = zeroSummand m δ u X ρ := by
  have hne : (ρ : ℂ) ≠ 1 := fun h => (ne_of_lt ρ.2.2.2) (by rw [h]; simp)
  unfold zeroSummand
  change (analyticOrderNatAt riemannZeta (conj (ρ : ℂ)) : ℝ) *
      ‖smoothingG m δ u (conj (ρ : ℂ))‖ * X ^ ((conj (ρ : ℂ)).re - 1) = _
  rw [analyticOrderNatAt_zeta_conj_S1k hne, Complex.conj_re,
    Task301.smoothingG_norm_conj m hδ u (ρ : ℂ)]

/-- A rational upper bound for the inverse square root of Euler's number. -/
private theorem exp_neg_half_le : Real.exp (-(1 / 2 : ℝ)) ≤ 0.60653065975 := by
  have he : (0.60653065975 : ℝ)⁻¹ ^ 2 ≤ Real.exp 1 := by
    have h : (0.60653065975 : ℝ)⁻¹ ^ 2 ≤ 2.7182818283 := by norm_num
    exact h.trans Real.exp_one_gt_d9.le
  rw [Real.exp_neg, Real.exp_half]
  have h := Real.le_sqrt_of_sq_le he
  exact inv_le_comm₀ (Real.sqrt_pos.2 (Real.exp_pos 1)) (by norm_num) |>.mpr h

/-- A rational upper bound for the endpoint inverse square root on the Table 2 rows. -/
theorem endpoint_inverse_sqrt_le_lowEnv {r : PrintedRow} (hr : r ∈ tableTwo) :
    rowEndpointX r ^ (-(1 / 2) : ℝ) ≤
      ((1 + (r.deltaQ : ℝ) / 2) / (1 - (r.uQ : ℝ) / 2)) *
        (if r.logIndex = 0 then 1 / 2000000000 else (0.60653065975 : ℝ) ^ r.logIndex) := by
  obtain ⟨hδ, hu, hu2⟩ := row_reals_S10f hr
  have hden : 0 < Real.exp (r.uQ : ℝ) * (1 + (r.deltaQ : ℝ)) := by positivity
  have hthr : 0 < r.threshold := by
    unfold PrintedRow.threshold
    split_ifs
    · norm_num [evenBase]
    · positivity
  have hscale : rowEndpointX r ^ (-(1 / 2) : ℝ) = r.threshold ^ (-(1 / 2) : ℝ) *
      (Real.exp ((r.uQ : ℝ) / 2) * Real.sqrt (1 + (r.deltaQ : ℝ))) := by
    unfold rowEndpointX
    rw [Real.div_rpow hthr.le hden.le, Real.rpow_neg hden.le, div_inv_eq_mul, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (Real.exp_nonneg _), ← Real.exp_half]
  have he : Real.exp ((r.uQ : ℝ) / 2) ≤ 1 / (1 - (r.uQ : ℝ) / 2) :=
    Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)
  have hs : Real.sqrt (1 + (r.deltaQ : ℝ)) ≤ 1 + (r.deltaQ : ℝ) / 2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [sq_nonneg (r.deltaQ : ℝ)]
  have hscalar : r.threshold ^ (-(1 / 2) : ℝ) ≤
      (if r.logIndex = 0 then 1 / 2000000000 else (0.60653065975 : ℝ) ^ r.logIndex) := by
    unfold PrintedRow.threshold
    split_ifs
    · have h : (evenBase : ℝ) = (2000000000 : ℝ) ^ 2 := by norm_num [evenBase]
      rw [h, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq (by norm_num)]
      simp
    · rw [← Real.exp_mul, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_half_le _
  have hE0 : 0 ≤ 1 / (1 - (r.uQ : ℝ) / 2) := one_div_nonneg.mpr (by linarith)
  rw [hscale]
  calc
    _ ≤ (if r.logIndex = 0 then 1 / 2000000000 else (0.60653065975 : ℝ) ^ r.logIndex) *
        ((1 / (1 - (r.uQ : ℝ) / 2)) * (1 + (r.deltaQ : ℝ) / 2)) := by gcongr
    _ = _ := by ring

/-- A rational coefficient bound at the Table 2 endpoints for the count estimates in displays 2.53 and 2.54. -/
private theorem endpoint_count_factor_le {r : PrintedRow} (hr : r ∈ tableTwo) :
    4 * (1 + (r.deltaQ : ℝ) / 2) / (Real.exp ((r.uQ : ℝ) / 2) + 1) *
      rowEndpointX r ^ (-(1 / 2) : ℝ) ≤
      2 * (1 + (r.deltaQ : ℝ) / 2) ^ 2 / (1 - (r.uQ : ℝ) / 2) *
        (if r.logIndex = 0 then 1 / 2000000000 else (0.60653065975 : ℝ) ^ r.logIndex) := by
  obtain ⟨hδ, hu, _⟩ := row_reals_S10f hr
  have hX : 0 ≤ rowEndpointX r := by
    unfold rowEndpointX PrintedRow.threshold
    split_ifs
    · have hbase : (0 : ℝ) ≤ evenBase := by norm_num [evenBase]
      positivity
    · positivity
  have hG : 4 * (1 + (r.deltaQ : ℝ) / 2) / (Real.exp ((r.uQ : ℝ) / 2) + 1) ≤
      2 * (1 + (r.deltaQ : ℝ) / 2) := by
    have h := Real.one_le_exp (by positivity : 0 ≤ (r.uQ : ℝ) / 2)
    have hd : 0 ≤ 1 + (r.deltaQ : ℝ) / 2 := by positivity
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hd]
  calc
    _ ≤ 2 * (1 + (r.deltaQ : ℝ) / 2) * rowEndpointX r ^ (-(1 / 2) : ℝ) :=
      mul_le_mul_of_nonneg_right hG (Real.rpow_nonneg hX _)
    _ ≤ 2 * (1 + (r.deltaQ : ℝ) / 2) *
        (((1 + (r.deltaQ : ℝ) / 2) / (1 - (r.uQ : ℝ) / 2)) *
          (if r.logIndex = 0 then 1 / 2000000000 else (0.60653065975 : ℝ) ^ r.logIndex)) :=
      mul_le_mul_of_nonneg_left (endpoint_inverse_sqrt_le_lowEnv hr) (by positivity)
    _ = _ := by ring

/-- Exponential certificates bound the logarithm in the Rosser main term for the middle band. -/
theorem log_ratio_le_of_exp_series_lowEnv {T f : ℝ} {k : ℕ} (hT : 0 < T) (hf : 0 ≤ f)
    (hcert : T / (2 * 3.14159265358979323846) ≤ (2.7182818283 : ℝ) ^ k *
      (∑ j ∈ Finset.range 12, f ^ j / (j.factorial : ℝ))) :
    Real.log (T / (2 * π)) ≤ (k : ℝ) + f := by
  have hπ := Real.pi_gt_d20.le
  have hs := Real.sum_le_exp_of_nonneg hf 12
  have hk : (2.7182818283 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
  calc
    _ ≤ T / (2 * 3.14159265358979323846) :=
      div_le_div_of_nonneg_left hT.le (by norm_num) (by linarith)
    _ ≤ _ := hcert
    _ ≤ _ := mul_le_mul hk hs (Finset.sum_nonneg fun _ _ => by positivity) (Real.exp_pos _).le

/-- The Rosser upper count at a middle-band endpoint from a logarithm certificate. -/
private theorem countMain_add_remainder_le_of_log {T c : ℝ} (hT : 2 ≤ T)
    (hH : T ≤ 30610000000) (hc : 1 ≤ c) (hlog : Real.log (T / (2 * π)) ≤ c) :
    countMain T + countRemainder T ≤ T / (2 * 3.14159265358979323846) * (c - 1) + 7 / 8 + 8 := by
  have hL : Real.log T ≤ 25 := by
    rw [Real.log_le_iff_le_exp (by linarith), show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num,
      ← Real.exp_one_pow]
    exact hH.trans ((by norm_num : (30610000000 : ℝ) ≤ 2.7 ^ 25).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _))
  have hLL : Real.log (Real.log T) ≤ 4 := by
    rw [Real.log_le_iff_le_exp (Real.log_pos (by linarith)),
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
    exact hL.trans ((by norm_num : (25 : ℝ) ≤ 2.7 ^ 4).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _))
  have hratio : T / (2 * π) ≤ T / (2 * 3.14159265358979323846) :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith [Real.pi_gt_d20])
  have hm : T / (2 * π) * (Real.log (T / (2 * π)) - 1) ≤
      T / (2 * 3.14159265358979323846) * (c - 1) :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hlog 1) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hratio (by linarith))
  unfold countMain countRemainder
  linarith

set_option maxHeartbeats 1500000 in
/-- The count-based first-band upper bound fits the recorded budget on every Table 2 row. -/
theorem low_height_count_bound_le_budget_lowEnv {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57) :
    4 * (1 + (r.deltaQ : ℝ) / 2) / (Real.exp ((r.uQ : ℝ) / 2) + 1) * 2001100 *
        rowEndpointX r ^ (-(1 / 2) : ℝ) ≤
      if r.logIndex = 0 then (2002 / 1000000 : ℝ) else if r.logIndex = 43 then (1841 / 1000000 : ℝ) else if r.logIndex = 44 then (1117 / 1000000 : ℝ) else if r.logIndex = 45 then (678 / 1000000 : ℝ) else if r.logIndex = 46 then (411 / 1000000 : ℝ) else if r.logIndex = 47 then (250 / 1000000 : ℝ) else if r.logIndex = 48 then (152 / 1000000 : ℝ) else if r.logIndex = 49 then (92 / 1000000 : ℝ) else if r.logIndex = 50 then (56 / 1000000 : ℝ) else if r.logIndex = 51 then (34 / 1000000 : ℝ) else if r.logIndex = 52 then (21 / 1000000 : ℝ) else if r.logIndex = 53 then (13 / 1000000 : ℝ) else if r.logIndex = 54 then (8 / 1000000 : ℝ) else if r.logIndex = 55 then (5 / 1000000 : ℝ) else if r.logIndex = 56 then (3 / 1000000 : ℝ) else if r.logIndex = 57 then (2 / 1000000 : ℝ) else 0 := by
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right (endpoint_count_factor_le hr) (show 0 ≤ (2001100 : ℝ) by norm_num)).trans ?_
  have hr' := hr
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hlow <;> try omega
  all_goals norm_num [PrintedRow.deltaQ, PrintedRow.uQ]

/-- Rosser's upper count at T0, with rational room for the first-band row budgets. -/
private theorem countMain_add_remainder_at_T0_le :
    countMain 1132491 + countRemainder 1132491 ≤ 2001100 := by
  have hlog := log_ratio_le_of_exp_series_lowEnv (T := 1132491) (k := 12) (f := 0.1021)
    (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  exact (countMain_add_remainder_le_of_log (by norm_num) (by norm_num) (by norm_num) hlog).trans (by norm_num)

/-- A quadratic discount for the sine quotient in the transform of display 2.17. -/
private theorem norm_exp_phase_le {y : ℝ} (hy : 0 ≤ y) (hy2 : y ≤ 2) :
    ‖Complex.exp (Complex.I * (y : ℂ)) - 1‖ ≤ y * (1 - y ^ 2 / 26) := by
  let x := y / 2
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hx1 : x ≤ 1 := by dsimp [x]; linarith
  have hsin0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [Real.pi_gt_three])
  have hsin := (abs_le.mp (Real.sin_bound (show |x| ≤ 1 by rw [abs_of_nonneg hx]; exact hx1))).2
  rw [abs_of_nonneg hx] at hsin
  have hpow : x ^ 5 ≤ x ^ 3 := by
    calc
      _ = x ^ 3 * x ^ 2 := by ring
      _ ≤ x ^ 3 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx hx1) (by positivity)
      _ = _ := by ring
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.norm_eq_abs]
  change 2 * |Real.sin x| ≤ _
  rw [abs_of_nonneg hsin0]
  have hsub : 2 * Real.sin x ≤ 2 * x * (1 - (2 * x) ^ 2 / 26) := by
    linarith [show 0 ≤ x ^ 3 by positivity]
  convert hsub using 1
  all_goals try with_reducible_and_instances rfl
  dsimp [x]
  ring

/-- A phase-sensitive version of the critical-line smoothing bound in display 2.25. -/
theorem smoothingG_norm_half_phase_lowEnv (m : ℕ) {δ u : ℝ} (hδ : 0 ≤ δ) (hu : 0 < u)
    (hu₁ : u ≤ 0.00000001) {s : ℂ} (hσ : s.re = 1 / 2)
    (hγ : 1132491 ≤ s.im) (hy : u * s.im ≤ 2) :
    ‖smoothingG m δ u s‖ ≤ (1 + δ / 2) * (1.000001 - (u * s.im) ^ 2 / 26) := by
  let y : ℝ := u * s.im
  let W := 1 - y ^ 2 / 26
  have hγ₀ : 0 < s.im := by linarith
  have hy₀ : 0 < y := mul_pos hu hγ₀
  have hysq : y ^ 2 ≤ 4 := by nlinarith [mul_nonneg hy₀.le (sub_nonneg.mpr hy)]
  have hW₀ : 0 ≤ W := by dsimp [W]; linarith
  have hW₁ : W ≤ 1 := sub_le_self _ (by positivity)
  have hsplit : s * (u : ℂ) = ((u / 2 : ℝ) : ℂ) + Complex.I * (y : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hσ, y] <;> ring
  have hE₀ : 0 ≤ Real.exp (u / 2) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hE : Real.exp (u / 2) - 1 ≤ u := by
    have he := Real.exp_bound_div_one_sub_of_interval (x := u / 2) (by positivity) (by linarith)
    have haux : 1 / (1 - u / 2) ≤ 1 + u := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg hu.le (show 0 ≤ 1 - u by linarith)]
    linarith
  have hnorm : ‖Complex.exp (s * (u : ℂ)) - 1‖ ≤ Real.exp (u / 2) * (y * W) + u := by
    rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp]
    calc
      _ = ‖(Real.exp (u / 2) : ℂ) * (Complex.exp (Complex.I * (y : ℂ)) - 1) +
          ((Real.exp (u / 2) : ℂ) - 1)‖ := by congr 1; ring
      _ ≤ ‖(Real.exp (u / 2) : ℂ) * (Complex.exp (Complex.I * (y : ℂ)) - 1)‖ +
          ‖(Real.exp (u / 2) : ℂ) - 1‖ := norm_add_le _ _
      _ = Real.exp (u / 2) * ‖Complex.exp (Complex.I * (y : ℂ)) - 1‖ + (Real.exp (u / 2) - 1) := by
        rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_nonneg hE₀]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (norm_exp_phase_le hy₀.le hy) (Real.exp_nonneg _)) hE
  have hγnorm : s.im ≤ ‖s‖ := (le_abs_self _).trans (Complex.abs_im_le_norm s)
  have hden : 0 < Real.exp u - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  have hyden : y ≤ ‖s‖ * (Real.exp u - 1) := by
    calc
      _ ≤ ‖s‖ * u := by dsimp [y]; rw [mul_comm u]; exact mul_le_mul_of_nonneg_right hγnorm hu.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp u]) (norm_nonneg _)
  have hnum : 0 ≤ Real.exp (u / 2) * (y * W) + u := by positivity
  have hφ : 0 ≤ (1.000001 : ℝ) - y ^ 2 / 26 := by linarith
  have hquot : ‖((Complex.exp (s * (u : ℂ)) - 1) / s) / ((Real.exp u - 1 : ℝ) : ℂ)‖ ≤
      1.000001 - y ^ 2 / 26 := by
    rw [norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden, div_div]
    calc
      _ ≤ (Real.exp (u / 2) * (y * W) + u) / y := div_le_div₀ hnum hnorm hy₀ hyden
      _ = Real.exp (u / 2) * W + 1 / s.im := by
        dsimp [y]
        field_simp [hu.ne', hγ₀.ne']
      _ ≤ (1 + u) * W + 1 / 1132491 := by
        exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) hW₀)
          (div_le_div_of_nonneg_left zero_le_one (by norm_num) hγ)
      _ ≤ _ := by dsimp only [W]; nlinarith [mul_nonneg hu.le (sub_nonneg.mpr hW₁)]
  have hw := weightTransform_norm_le m hδ (s := s) (by rw [hσ]; norm_num) (by rw [hσ]; norm_num)
  unfold smoothingG
  rw [norm_mul]
  calc
    _ ≤ (1.000001 - y ^ 2 / 26) * (1 + δ / 2) :=
      (mul_le_mul_of_nonneg_right hquot (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left hw hφ)
    _ = _ := by dsimp [y]; ring


open Set MeasureTheory intervalIntegral

/-- The phase discount lowers the Rosser integral in the middle band of display 2.54. -/
theorem middle_phase_integral_le_lowEnv {V u c : ℝ} (hV : 272519712 ≤ V)
    (hc : Real.log (V / (2 * π)) ≤ c) :
    (∫ t in (1132491 : ℝ)..V, Real.log (t / (2 * π)) * (1.000001 - (u * t) ^ 2 / 26)) ≤
      1.000001 * V * (c - 1) - u ^ 2 / 26 * (7 * V ^ 3 / 24 * 16) := by
  let U : ℝ := 1132491
  let K : ℝ := 2 * π
  let L (t : ℝ) := Real.log (t / K)
  have hK : 0 < K := by dsimp [K]; positivity
  have hU : 0 < U := by norm_num [U]
  have hUV : U ≤ V / 2 := by dsimp [U]; linarith
  have hV₀ : 0 < V := by linarith
  have hVh : V / 2 ≤ V := by linarith
  have hUV' : U ≤ V := hUV.trans hVh
  have hcont : ContinuousOn L (Ici U) := by
    apply (continuousOn_id.div_const K).log
    intro t ht
    exact (div_pos (hU.trans_le ht) hK).ne'
  have hL (t : ℝ) (ht : U ≤ t) : 0 ≤ L t := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hK]
    dsimp [U, K] at *
    linarith [Real.pi_lt_four]
  have h1 : 1 ≤ L U := by
    dsimp [L]
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hK]
    exact (mul_le_mul Real.exp_one_lt_three.le (show K ≤ 8 by dsimp [K]; linarith [Real.pi_lt_four])
      hK.le (by norm_num)).trans (by norm_num [U])
  have hSpan : ∀ a b : ℝ, U ≤ a → a ≤ b → IntervalIntegrable L volume a b := by
    intro a b ha hab
    exact (hcont.mono fun _ hx => ha.trans hx.1).intervalIntegrable_of_Icc hab
  have hSqInt : ∀ a b : ℝ, U ≤ a → a ≤ b → IntervalIntegrable (fun t => L t * t ^ 2) volume a b := by
    intro a b ha hab
    exact ((hcont.mono (fun _ hx => ha.trans hx.1)).mul (continuousOn_id.pow 2)).intervalIntegrable_of_Icc hab
  have hlog : (∫ t in U..V, L t) = V * (L V - 1) - U * (L U - 1) := by
    change (∫ t in U..V, Real.log (t / K)) = _
    rw [intervalIntegral.integral_comp_div Real.log hK.ne', integral_log]
    simp only [smul_eq_mul, L]
    field_simp [hK.ne']
    ring
  have hiLog : (∫ t in U..V, L t) ≤ V * (c - 1) :=
    hlog.le.trans ((sub_le_self _ (mul_nonneg hU.le (by linarith))).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hc _) hV₀.le))
  have hL16 : 16 ≤ L (V / 2) := by
    dsimp [L]
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hK]
    have he16 : Real.exp 16 ≤ (2.72 : ℝ) ^ 16 := by
      rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
    calc
      _ ≤ (2.72 : ℝ) ^ 16 * 8 := mul_le_mul he16 (by dsimp [K]; linarith [Real.pi_lt_four]) hK.le (by norm_num)
      _ ≤ V / 2 := by
        have h : (2.72 : ℝ) ^ 16 * 8 ≤ 272519712 / 2 := by norm_num
        linarith
  have hsq : 7 * V ^ 3 / 24 * 16 ≤ (∫ t in U..V, L t * t ^ 2) := by
    have hmono : (∫ t in (V / 2)..V, 16 * t ^ 2) ≤ ∫ t in (V / 2)..V, L t * t ^ 2 := by
      apply integral_mono_on hVh ((by fun_prop : Continuous fun t : ℝ => 16 * t ^ 2).intervalIntegrable _ _)
        (hSqInt _ _ hUV hVh)
      intro t ht
      have hLt : L (V / 2) ≤ L t := Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right ht.1 hK.le)
      exact mul_le_mul_of_nonneg_right (hL16.trans hLt) (sq_nonneg _)
    have hlo : 0 ≤ ∫ t in U..(V / 2), L t * t ^ 2 :=
      intervalIntegral.integral_nonneg hUV (fun t ht => mul_nonneg (hL t ht.1) (sq_nonneg _))
    calc
      _ = ∫ t in (V / 2)..V, 16 * t ^ 2 := by rw [intervalIntegral.integral_const_mul, integral_pow]; ring
      _ ≤ _ := hmono
      _ ≤ _ := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hSqInt U _ le_rfl hUV) (hSqInt _ _ hUV hVh)]
        linarith
  have hfun (t : ℝ) : L t * (1.000001 - (u * t) ^ 2 / 26) =
      (1.000001 : ℝ) * L t - (u ^ 2 / 26) * (L t * t ^ 2) := by ring
  change (∫ t in U..V, L t * (1.000001 - (u * t) ^ 2 / 26)) ≤ _
  simp_rw [hfun]
  rw [intervalIntegral.integral_sub ((hSpan U V le_rfl hUV').const_mul _) ((hSqInt U V le_rfl hUV').const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hp := mul_le_mul_of_nonneg_left hiLog (show 0 ≤ (1.000001 : ℝ) by norm_num)
  have hq := mul_le_mul_of_nonneg_left hsq (show 0 ≤ u ^ 2 / 26 by positivity)
  nlinarith


open Finset Task64 Task259 Task399

/-- Upper bounds for the Rosser error and its derivative factor over the zero bands. -/
private theorem count_corrections_bounds {T : ℝ} (hT : 1132491 ≤ T) (hH : T ≤ 30610000000) :
    0 ≤ countQ T ∧ countQ T ≤ 0.000002 ∧ 0 ≤ countRemainder T ∧ countRemainder T ≤ 8 := by
  have hT₀ : 0 < T := by linarith
  have hlog1 : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT₀).mpr
    (Real.exp_one_lt_three.le.trans (by linarith))
  have hshift : 3 ≤ Real.log (T / (2 * π)) := by
    have hπ : 0 < 2 * π := by positivity
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hπ]
    have he : Real.exp 3 ≤ (3 : ℝ) ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le _
    exact (mul_le_mul he (show 2 * π ≤ 8 by linarith [Real.pi_lt_four]) hπ.le (by norm_num)).trans (by linarith)
  have hlog : Real.log T ≤ 25 := by
    rw [Real.log_le_iff_le_exp hT₀, show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
    exact hH.trans ((by norm_num : (30610000000 : ℝ) ≤ 2.7 ^ 25).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _))
  have hloglog : Real.log (Real.log T) ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by linarith), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
    exact hlog.trans ((by norm_num : (25 : ℝ) ≤ 2.7 ^ 4).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _))
  have hlog₀ : 0 < Real.log T := by linarith
  have hshift₀ : 0 < Real.log (T / (2 * π)) := by linarith
  have hll : 0 ≤ Real.log (Real.log T) := Real.log_nonneg hlog1
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold countQ; positivity
  · unfold countQ
    rw [div_le_iff₀ (by positivity)]
    have hp : (3 : ℝ) ≤ Real.log T * Real.log (T / (2 * π)) := by
      simpa using mul_le_mul hlog1 hshift (by norm_num : (0 : ℝ) ≤ 3) hlog₀.le
    have hx := mul_le_mul_of_nonneg_left hp (show 0 ≤ 0.000002 * T by positivity)
    nlinarith
  · unfold countRemainder; positivity
  · unfold countRemainder; linarith

/-- A rational upper expression for the inverse-power coefficient of display 2.41. -/
private theorem zeroS2_le_of_log {m : ℕ} {T c : ℝ} (hT : 1132491 ≤ T) (hH : T ≤ 30610000000)
    (hc : 0 ≤ c) (hlog : Real.log (T / (2 * π)) ≤ c) :
    zeroS2 m T ≤ (1 / (2 * 3.141592) + 0.000002) * ((1 + (m : ℝ) * c) / ((m : ℝ) ^ 2 * T ^ m)) +
      16 / T ^ (m + 1) := by
  obtain ⟨hq₀, hq, _, hR⟩ := count_corrections_bounds hT hH
  have hπ : (3.141592 : ℝ) ≤ π := Real.pi_gt_d6.le
  have hT₀ : 0 < T := by linarith
  have hHlog : 0 ≤ Real.log (30610000000 / (2 * π)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    linarith [Real.pi_lt_four]
  have hA₀ : 0 ≤ 1 / (2 * π) + countQ T := by positivity
  have hA : 1 / (2 * π) + countQ T ≤ 1 / (2 * 3.141592) + 0.000002 :=
    add_le_add (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)) hq
  have hB : (1 + (m : ℝ) * Real.log (T / (2 * π))) / ((m : ℝ) ^ 2 * T ^ m) -
      (1 + (m : ℝ) * Real.log (30610000000 / (2 * π))) / ((m : ℝ) ^ 2 * 30610000000 ^ m) ≤
      (1 + (m : ℝ) * c) / ((m : ℝ) ^ 2 * T ^ m) :=
    (sub_le_self _ (by positivity)).trans (div_le_div_of_nonneg_right
      (by gcongr) (by positivity))
  have htail : 2 * countRemainder T / T ^ (m + 1) ≤ 16 / T ^ (m + 1) := by gcongr; linarith
  unfold zeroS2
  exact add_le_add ((mul_le_mul_of_nonneg_left hB hA₀).trans (mul_le_mul_of_nonneg_right hA (by positivity))) htail

end S1kPieces


/-- budget_from_facts_S10e of PROVE_table_numeric_env_high.lean with u at least 2^(-k) for a
per row k in place of 2^(-34). -/
theorem budget_from_facts_k_S1k {δ u X L s c B R K : ℝ} {n k : ℕ} (hLn : L = n)
    (hXeq : X = Real.exp L / (Real.exp u * (1 + δ))) (hδ0 : 0 ≤ δ) (hu34 : 1 / 2 ^ k ≤ u)
    (hu1 : u < 1) (hs0 : 0 < s) (hsX : s ^ 2 * (1 + δ) ≤ (2718 / 1000) ^ n * (1 - u))
    (hell : 0 < L - u - δ - (k : ℝ) * (6931471808 / 10 ^ 10)) (hR0 : 0 ≤ R) (hR : R ≤ c)
    (hK : 0 ≤ K)
    (hnum : K / (u * s) + 2 * (1 + δ) * L * c / (L - u - δ - (k : ℝ) * (6931471808 / 10 ^ 10)) +
        1 / (2 * s ^ 4) < 1 + δ / 2 - B) :
    K * Real.sqrt X + tailCoefficient δ u X * R + u / (2 * X) <
      (Real.exp u - 1) * X * (1 + δ / 2 - B) := by
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu34
  have hden : 0 < Real.exp u * (1 + δ) := by positivity
  have hthr : Real.exp u * X * (1 + δ) = Real.exp L := by
    rw [hXeq]
    field_simp
  have hX0 : 0 < X := by rw [hXeq]; positivity
  have hE : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
  have hlogX : Real.log X = L - u - Real.log (1 + δ) := by
    rw [hXeq, Real.log_div (Real.exp_pos L).ne' hden.ne', Real.log_mul (Real.exp_pos u).ne'
      (by positivity), Real.log_exp, Real.log_exp]
    ring
  have hlog1 : Real.log (1 + δ) ≤ δ := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + δ)
    linarith
  have hlogu : -((k : ℝ) * Real.log 2) ≤ Real.log u := by
    have h1 : Real.log ((1 : ℝ) / 2 ^ k) ≤ Real.log u := Real.log_le_log (by positivity) hu34
    rw [one_div, Real.log_inv, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hlogE : Real.log u ≤ Real.log (Real.exp u - 1) := Real.log_le_log hu0 hE
  have hl2 := Real.log_two_lt_d9
  have hk2 : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * (6931471808 / 10 ^ 10) :=
    mul_le_mul_of_nonneg_left (by norm_num at hl2 ⊢; linarith) (Nat.cast_nonneg k)
  have hlog : L - u - δ - (k : ℝ) * (6931471808 / 10 ^ 10) ≤ Real.log (X * (Real.exp u - 1)) := by
    rw [Real.log_mul hX0.ne' (by linarith), hlogX]
    norm_num at hl2 hk2 ⊢
    linarith
  have hsX' : s ^ 2 ≤ X := by
    have he1 : Real.exp u ≤ 1 / (1 - u) :=
      Real.exp_bound_div_one_sub_of_interval hu0.le hu1
    have he2 : (2718 / 1000 : ℝ) ^ n ≤ Real.exp L := by
      rw [hLn, ← Real.exp_one_pow]
      apply pow_le_pow_left₀ (by norm_num)
      have := Real.exp_one_gt_d9
      norm_num at this ⊢
      linarith
    have h1u : 0 < 1 - u := by linarith
    have hs2 : (0 : ℝ) ≤ s ^ 2 * (1 + δ) := by positivity
    have h3 : s ^ 2 * (1 + δ) * Real.exp u ≤ s ^ 2 * (1 + δ) * (1 / (1 - u)) :=
      mul_le_mul_of_nonneg_left he1 hs2
    have h2 : s ^ 2 * (1 + δ) * (1 / (1 - u)) ≤ Real.exp L := by
      rw [mul_one_div, div_le_iff₀ h1u]
      nlinarith [mul_le_mul_of_nonneg_right he2 h1u.le]
    have hfin : s ^ 2 * (Real.exp u * (1 + δ)) ≤ X * (Real.exp u * (1 + δ)) := by
      nlinarith
    exact le_of_mul_le_mul_right hfin hden
  exact budget_generic_S10e hK hu0 hδ0 hs0 hsX' hthr hell hlog
    (by rw [hLn]; positivity) hR0 hR hnum



/-- Per row form of the envelope numeric check for rows of log index 43 to 57, from rational facts about
one row of Table 2 on page 13; the zero budget is lowRowEnvelopeBudgetS1k plus 4e-5. -/
theorem numeric_env_low_of_row_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hL0 : r.logIndex ≠ 0)
    (k : ℕ) (c s bQ : ℚ) (hs0 : 0 < s)
    (hratio : 2 * (∑ k ∈ range (r.m + 1), (-1 : ℚ) ^ k *
        ((r.m.factorial / (k.factorial * (r.m - k).factorial) : ℕ) : ℚ) *
        ((r.aQ + 1 / 10000) ^ (r.m + k + 1) / ((r.m + k + 1 : ℕ) : ℚ))) *
        ((2 * r.m + 1).factorial : ℚ) ≤ c * (r.m.factorial : ℚ) ^ 2)
    (hu34 : 1 / 2 ^ k ≤ r.uQ) (hu1 : r.uQ < 1)
    (hsX : s ^ 2 * (1 + r.deltaQ) ≤ (2718 / 1000) ^ r.logIndex * (1 - r.uQ))
    (hell : 0 < (r.logIndex : ℚ) - r.uQ - r.deltaQ - (k : ℚ) * (6931471808 / 10 ^ 10))
    (hB : lowRowEnvelopeBudgetS1k r.logIndex + 4 / 100000 = (bQ : ℝ))
    (hnum : (205022 / 10 ^ 8 : ℚ) / (r.uQ * s) +
        2 * (1 + r.deltaQ) * r.logIndex * c /
          ((r.logIndex : ℚ) - r.uQ - r.deltaQ - (k : ℚ) * (6931471808 / 10 ^ 10)) +
        1 / (2 * s ^ 4) < 1 + r.deltaQ / 2 - bQ) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 -
          (lowRowEnvelopeBudgetS1k r.logIndex + 4 / 100000)) := by
  have hs := table_small_steps r hr
  have hrt := tableTwo_rounding_arithmetic r hr
  have hrat := tail_ratio_le_of_rat_S10e r.m (r.aQ + 1 / 10000) c hratio
  push_cast at hrat
  have hR0 : 0 ≤ tailMass r.m ((r.aQ : ℝ) + 1 / 10000) / (∫ t in (0 : ℝ)..1, weight r.m t) := by
    have ha0 : (0 : ℝ) ≤ (r.aQ : ℝ) + 1 / 10000 := by
      have : (0 : ℝ) ≤ ((r.aQ : ℚ) : ℝ) := by exact_mod_cast hrt.1.2.2.2.1
      linarith
    have ha2 : (r.aQ : ℝ) + 1 / 10000 ≤ 1 / 2 := by
      have := (Rat.cast_le (K := ℝ)).mpr hrt.1.2.2.2.2.1
      push_cast at this
      exact this
    exact (tailMass_ratio_bounds r.m ha0 ha2).1
  have hXeq : rowEndpointX r =
      Real.exp (r.logIndex : ℝ) / (Real.exp (r.uQ : ℝ) * (1 + (r.deltaQ : ℝ))) := by
    unfold rowEndpointX PrintedRow.threshold
    rw [if_neg hL0]
  have hKeq : (2.05022 * 10 ^ (-3 : ℤ) : ℝ) = ((205022 / 10 ^ 8 : ℚ) : ℝ) := by norm_num
  rw [mul_div_assoc, hKeq]
  have f1 : (1 : ℝ) / 2 ^ k ≤ (r.uQ : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr hu34
    push_cast at this
    exact this
  have f2 : (r.uQ : ℝ) < 1 := by
    have := (Rat.cast_lt (K := ℝ)).mpr hu1
    push_cast at this
    exact this
  have f3 : (s : ℝ) ^ 2 * (1 + (r.deltaQ : ℝ)) ≤
      (2718 / 1000 : ℝ) ^ r.logIndex * (1 - (r.uQ : ℝ)) := by
    have := (Rat.cast_le (K := ℝ)).mpr hsX
    push_cast at this
    exact this
  have f4 : 0 < (r.logIndex : ℝ) - (r.uQ : ℝ) - (r.deltaQ : ℝ) -
      (k : ℝ) * (6931471808 / 10 ^ 10) := by
    have := (Rat.cast_lt (K := ℝ)).mpr hell
    push_cast at this
    exact this
  have f5 : (0 : ℝ) ≤ (r.deltaQ : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr hs.1.le
    push_cast at this
    exact this
  have f6 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs0
  refine budget_from_facts_k_S1k (k := k) (δ := (r.deltaQ : ℝ)) (u := (r.uQ : ℝ)) (s := (s : ℝ))
    (c := (c : ℝ)) (L := (r.logIndex : ℝ)) (n := r.logIndex) rfl hXeq
    f5 f1 f2 f6 f3 f4 hR0 hrat (by norm_num) ?_
  rw [hB]
  have h := (Rat.cast_lt (K := ℝ)).mpr hnum
  push_cast at h ⊢
  linarith

/-- Per row form of the envelope numeric check for the first row of Table 2 on page 13, threshold 4 10^18,
from rational facts about the row; L = log (4 10^18) enters through log_evenBase_bounds_S1k. -/
theorem numeric_env_row0_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hL0 : r.logIndex = 0)
    (k : ℕ) (c s bQ : ℚ) (hs0 : 0 < s)
    (hratio : 2 * (∑ k ∈ range (r.m + 1), (-1 : ℚ) ^ k *
        ((r.m.factorial / (k.factorial * (r.m - k).factorial) : ℕ) : ℚ) *
        ((r.aQ + 1 / 10000) ^ (r.m + k + 1) / ((r.m + k + 1 : ℕ) : ℚ))) *
        ((2 * r.m + 1).factorial : ℚ) ≤ c * (r.m.factorial : ℚ) ^ 2)
    (hu34 : 1 / 2 ^ k ≤ r.uQ) (hu1 : r.uQ < 1)
    (hsX : s ^ 2 * (1 + r.deltaQ) ≤ 4 * 10 ^ 18 * (1 - r.uQ))
    (hell : 0 < 61 * (6931471803 / 10 ^ 10 : ℚ) - r.uQ - r.deltaQ - (k : ℚ) * (6931471808 / 10 ^ 10))
    (hB : lowRowEnvelopeBudgetS1k r.logIndex + 4 / 100000 = (bQ : ℝ))
    (hnum : (205022 / 10 ^ 8 : ℚ) / (r.uQ * s) +
        2 * (1 + r.deltaQ) * (62 * (6931471808 / 10 ^ 10)) * c /
          (61 * (6931471803 / 10 ^ 10 : ℚ) - r.uQ - r.deltaQ - (k : ℚ) * (6931471808 / 10 ^ 10)) +
        1 / (2 * s ^ 4) < 1 + r.deltaQ / 2 - bQ) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 -
          (lowRowEnvelopeBudgetS1k r.logIndex + 4 / 100000)) := by
  have hs := table_small_steps r hr
  have hrt := tableTwo_rounding_arithmetic r hr
  have hrat := tail_ratio_le_of_rat_S10e r.m (r.aQ + 1 / 10000) c hratio
  push_cast at hrat
  have hR0 : 0 ≤ tailMass r.m ((r.aQ : ℝ) + 1 / 10000) / (∫ t in (0 : ℝ)..1, weight r.m t) := by
    have ha0 : (0 : ℝ) ≤ (r.aQ : ℝ) + 1 / 10000 := by
      have : (0 : ℝ) ≤ ((r.aQ : ℚ) : ℝ) := by exact_mod_cast hrt.1.2.2.2.1
      linarith
    have ha2 : (r.aQ : ℝ) + 1 / 10000 ≤ 1 / 2 := by
      have := (Rat.cast_le (K := ℝ)).mpr hrt.1.2.2.2.2.1
      push_cast at this
      exact this
    exact (tailMass_ratio_bounds r.m ha0 ha2).1
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := hR0.trans hrat
  set δ : ℝ := (r.deltaQ : ℝ) with hδdef
  set u : ℝ := (r.uQ : ℝ) with hudef
  set L : ℝ := Real.log ((evenBase : ℕ) : ℝ) with hLdef
  have hEB : (0 : ℝ) < ((evenBase : ℕ) : ℝ) := by norm_num [evenBase]
  have hXeq : rowEndpointX r = Real.exp L / (Real.exp u * (1 + δ)) := by
    unfold rowEndpointX PrintedRow.threshold
    rw [if_pos hL0, hLdef, Real.exp_log hEB]
  have f1 : (1 : ℝ) / 2 ^ k ≤ u := by
    have := (Rat.cast_le (K := ℝ)).mpr hu34
    push_cast at this
    exact this
  have f2 : u < 1 := by
    have := (Rat.cast_lt (K := ℝ)).mpr hu1
    push_cast at this
    exact this
  have f3 : (s : ℝ) ^ 2 * (1 + δ) ≤ 4 * 10 ^ 18 * (1 - u) := by
    have := (Rat.cast_le (K := ℝ)).mpr hsX
    push_cast at this
    exact this
  have f4 : 0 < 61 * (6931471803 / 10 ^ 10 : ℝ) - u - δ - (k : ℝ) * (6931471808 / 10 ^ 10) := by
    have := (Rat.cast_lt (K := ℝ)).mpr hell
    push_cast at this
    exact this
  have f5 : (0 : ℝ) ≤ δ := by
    have := (Rat.cast_le (K := ℝ)).mpr hs.1.le
    push_cast at this
    exact this
  have f6 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs0
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) f1
  have hden : 0 < Real.exp u * (1 + δ) := by positivity
  set X := rowEndpointX r with hXdef
  have hthr : Real.exp u * X * (1 + δ) = Real.exp L := by
    rw [hXeq]
    field_simp
  have hX0 : 0 < X := by rw [hXeq]; positivity
  have hE : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
  have hlogX : Real.log X = L - u - Real.log (1 + δ) := by
    rw [hXeq, Real.log_div (Real.exp_pos L).ne' hden.ne', Real.log_mul (Real.exp_pos u).ne'
      (by positivity), Real.log_exp, Real.log_exp]
    ring
  have hlog1 : Real.log (1 + δ) ≤ δ := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + δ)
    linarith
  have hlogu : -((k : ℝ) * Real.log 2) ≤ Real.log u := by
    have h1 : Real.log ((1 : ℝ) / 2 ^ k) ≤ Real.log u := Real.log_le_log (by positivity) f1
    rw [one_div, Real.log_inv, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hlogE : Real.log u ≤ Real.log (Real.exp u - 1) := Real.log_le_log hu0 hE
  have hl2 := Real.log_two_lt_d9
  have hk2 : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * (6931471808 / 10 ^ 10) :=
    mul_le_mul_of_nonneg_left (by norm_num at hl2 ⊢; linarith) (Nat.cast_nonneg k)
  have hLb := log_evenBase_bounds_S1k
  rw [← hLdef] at hLb
  have hlog : 61 * (6931471803 / 10 ^ 10 : ℝ) - u - δ - (k : ℝ) * (6931471808 / 10 ^ 10) ≤
      Real.log (X * (Real.exp u - 1)) := by
    rw [Real.log_mul hX0.ne' (by linarith), hlogX]
    norm_num at hl2 hLb hk2 ⊢
    linarith
  have hsX' : (s : ℝ) ^ 2 ≤ X := by
    have he1 : Real.exp u ≤ 1 / (1 - u) :=
      Real.exp_bound_div_one_sub_of_interval hu0.le f2
    have he2 : (4 * 10 ^ 18 : ℝ) = Real.exp L := by
      rw [hLdef, Real.exp_log hEB]; norm_num [evenBase]
    have h1u : 0 < 1 - u := by linarith
    have hs2 : (0 : ℝ) ≤ (s : ℝ) ^ 2 * (1 + δ) := by positivity
    have h3 : (s : ℝ) ^ 2 * (1 + δ) * Real.exp u ≤ (s : ℝ) ^ 2 * (1 + δ) * (1 / (1 - u)) :=
      mul_le_mul_of_nonneg_left he1 hs2
    have h2 : (s : ℝ) ^ 2 * (1 + δ) * (1 / (1 - u)) ≤ Real.exp L := by
      rw [mul_one_div, div_le_iff₀ h1u, ← he2]
      linarith
    have hfin : (s : ℝ) ^ 2 * (Real.exp u * (1 + δ)) ≤ X * (Real.exp u * (1 + δ)) := by
      nlinarith
    exact le_of_mul_le_mul_right hfin hden
  have hKeq : (2.05022 * 10 ^ (-3 : ℤ) : ℝ) = ((205022 / 10 ^ 8 : ℚ) : ℝ) := by norm_num
  rw [mul_div_assoc, hKeq]
  refine budget_generic_S10e (K := ((205022 / 10 ^ 8 : ℚ) : ℝ)) (by norm_num) hu0 f5 f6 hsX'
    hthr f4 hlog (by linarith) hR0 hrat ?_
  rw [hB]
  have h := (Rat.cast_lt (K := ℝ)).mpr hnum
  push_cast at h
  have hmono : 2 * (1 + δ) * L * (c : ℝ) /
        (61 * (6931471803 / 10 ^ 10 : ℝ) - u - δ - (k : ℝ) * (6931471808 / 10 ^ 10)) ≤
      2 * (1 + δ) * (62 * (6931471808 / 10 ^ 10)) * (c : ℝ) /
        (61 * (6931471803 / 10 ^ 10 : ℝ) - u - δ - (k : ℝ) * (6931471808 / 10 ^ 10)) := by
    apply div_le_div_of_nonneg_right _ f4.le
    have : L ≤ 62 * (6931471808 / 10 ^ 10 : ℝ) := hLb.2.le
    have h1d : (0 : ℝ) ≤ 2 * (1 + δ) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h1d) hc0
  norm_num at h hmono ⊢
  linarith

/-- Page 9 display 2.64 at the row endpoint with the zero sum replaced by the envelope budget and
4e-5 for the zeros above H, for the sixteen rows of log index at most 57 of Table 2 on page 13.
PROVED, certified margins 0.0026 to 0.0211 in units of (e^u - 1) X. -/
theorem endpoint_budget_numeric_env_low_S1k {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 - (lowRowEnvelopeBudgetS1k r.logIndex + 4 / 100000)) := by
  have hr' := hr
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hlow <;> try omega
  · exact numeric_env_row0_S1k hr' rfl 28 (15917 / 500000) 1999000000 (87369 / 100000)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by simp [lowRowEnvelopeBudgetS1k]; norm_num) (by decide +kernel)
  · exact numeric_env_low_of_row_S1k hr' (by decide) 28 (1327 / 40000) 2169000000
      (86247 / 100000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [lowRowEnvelopeBudgetS1k]; norm_num) (by decide +kernel)
  · exact numeric_env_low_of_row_S1k hr' (by decide) 28 (3273 / 100000) 3576000000
      (21933 / 25000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [lowRowEnvelopeBudgetS1k]; norm_num) (by decide +kernel)
  · exact numeric_env_low_of_row_S1k hr' (by decide) 29 (34183 / 1000000) 5896000000
      (43687 / 50000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [lowRowEnvelopeBudgetS1k]; norm_num) (by decide +kernel)
  · exact numeric_env_low_of_row_S1k hr' (by decide) 30 (18351 / 500000) 9721000000
      (43087 / 50000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [lowRowEnvelopeBudgetS1k]; norm_num) (by decide +kernel)
  · exact numeric_env_low_of_row_S1k hr' (by decide) 31 (22171 / 500000) 16020000000
      (41059 / 50000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [lowRowEnvelopeBudgetS1k]; norm_num) (by decide +kernel)
  · exact numeric_env_low_of_row_S1k hr' (by decide) 31 (49011 / 1000000) 26420000000
      (80421 / 100000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [lowRowEnvelopeBudgetS1k]; norm_num) (by decide +kernel)
  · exact numeric_env_low_of_row_S1k hr' (by decide) 32 (45823 / 1000000) 43560000000
      (82693 / 100000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [lowRowEnvelopeBudgetS1k]; norm_num) (by decide +kernel)
  · exact numeric_env_low_of_row_S1k hr' (by decide) 33 (55139 / 1000000) 71810000000
      (78887 / 100000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [lowRowEnvelopeBudgetS1k]; norm_num) (by decide +kernel)
  · exact numeric_env_low_of_row_S1k hr' (by decide) 33 (77081 / 1000000) 118400000000
      (4399 / 6250) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [lowRowEnvelopeBudgetS1k]; norm_num) (by decide +kernel)
  · exact numeric_env_low_of_row_S1k hr' (by decide) 34 (7319 / 62500) 195200000000
      (13927 / 25000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [lowRowEnvelopeBudgetS1k]; norm_num) (by decide +kernel)
  · exact numeric_env_low_of_row_S1k hr' (by decide) 34 (165979 / 1000000) 321800000000
      (1198 / 3125) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [lowRowEnvelopeBudgetS1k]; norm_num) (by decide +kernel)
  · exact numeric_env_low_of_row_S1k hr' (by decide) 34 (206809 / 1000000) 530500000000
      (6173 / 25000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [lowRowEnvelopeBudgetS1k]; norm_num) (by decide +kernel)
  · exact numeric_env_low_of_row_S1k hr' (by decide) 34 (118191 / 500000) 874700000000
      (15247 / 100000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [lowRowEnvelopeBudgetS1k]; norm_num) (by decide +kernel)
  · exact numeric_env_low_of_row_S1k hr' (by decide) 34 (128067 / 500000) 1442000000000
      (9463 / 100000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [lowRowEnvelopeBudgetS1k]; norm_num) (by decide +kernel)
  · exact numeric_env_low_of_row_S1k hr' (by decide) 34 (135117 / 500000) 2377000000000
      (1149 / 20000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [lowRowEnvelopeBudgetS1k]; norm_num) (by decide +kernel)

#print axioms budget_from_facts_k_S1k
#print axioms numeric_env_low_of_row_S1k
#print axioms numeric_env_row0_S1k
#print axioms endpoint_budget_numeric_env_low_S1k

end LeanLab.KadiriLumley2014.Task92
