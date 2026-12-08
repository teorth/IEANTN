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

/-- The strip zeros in the ordinate decomposition of Lemma 2.6 have nonzero ordinate: the verified
height sends such a zero to `s = 1/2`, where `zeta_half_ne_zero_S1k` forbids it. -/
theorem stripZero_im_ne_zero_lowEnv
    (ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) : (ρ : ℂ).im ≠ 0 := by
  intro h
  have hre : (ρ : ℂ).re = 1 / 2 := verified_height_three_e12_S10 ρ (by rw [h]; norm_num)
  have hval : (ρ : ℂ) = (((1 : ℝ) / 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simpa using hre
    · simpa using h
  exact zeta_half_ne_zero_S1k (by rw [← hval]; exact ρ.2.1)

/-- Pairing the signs in the finite ordinate decomposition of Lemma 2.6. -/
theorem sum_abs_ordinate_le_lowEnv (p : ℝ → Prop) [DecidablePred p]
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
    (f : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} → ℝ)
    (hconj : ∀ ρ, f (stripZeroConjS1k ρ) = f ρ) {B : ℝ}
    (hbound : ∀ w : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1},
      (∀ ρ ∈ w, 0 < (ρ : ℂ).im ∧ p (ρ : ℂ).im) → ∑ ρ ∈ w, f ρ ≤ B) :
    ∑ ρ ∈ s.filter (fun ρ => p |ρ.1.im|), f ρ ≤ 2 * B := by
  classical
  let t := s.filter (fun ρ => p |ρ.1.im|)
  change ∑ ρ ∈ t, f ρ ≤ 2 * B
  rw [← Finset.sum_filter_add_sum_filter_not t (fun ρ => 0 < ρ.1.im)]
  have hpos : ∑ ρ ∈ t.filter (fun ρ => 0 < ρ.1.im), f ρ ≤ B := by
    apply hbound
    intro ρ hρ
    obtain ⟨ht, hp⟩ := Finset.mem_filter.mp hρ
    exact ⟨hp, by simpa only [abs_of_pos hp] using (Finset.mem_filter.mp ht).2⟩
  have hneg : ∑ ρ ∈ t.filter (fun ρ => ¬ 0 < ρ.1.im), f ρ ≤ B := by
    have himage := hbound ((t.filter (fun ρ => ¬ 0 < ρ.1.im)).image stripZeroConjS1k) (by
      intro z hz
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨ht, hp⟩ := Finset.mem_filter.mp hρ
      have hlt : (ρ : ℂ).im < 0 := lt_of_le_of_ne (le_of_not_gt hp) (stripZero_im_ne_zero_lowEnv ρ)
      have hT := (Finset.mem_filter.mp ht).2
      rw [abs_of_neg hlt] at hT
      simpa [stripZeroConjS1k] using And.intro (neg_pos.mpr hlt) hT)
    rw [Finset.sum_image stripZeroConjS1k_injective.injOn] at himage
    simpa only [hconj] using himage
  linarith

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

/-- The count-only bound for the first band, display 2.53 with the second choice in 2.52.
CONDITIONAL ON the verified height and an upper zero count. -/
theorem low_height_smoothing_sum_le_lowEnv {m : ℕ} {δ u X N : ℝ}
    (hδ : 0 ≤ δ) (hu : 0 < u) (hX : 0 ≤ X)
    (hRH : VerifiedHeight 1132491) (hN : Task399.inclusiveCount 1132491 ≤ N)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 1132491), zeroSummand m δ u X ρ ≤
      4 * (1 + δ / 2) / (Real.exp (u / 2) + 1) * N * X ^ (-(1 / 2) : ℝ) := by
  classical
  let c := 2 * (1 + δ / 2) / (Real.exp (u / 2) + 1) * X ^ (-(1 / 2) : ℝ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hcount (w : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
      (hw : ∀ ρ ∈ w, 0 < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ 1132491) :
      ∑ ρ ∈ w, zeroSummand m δ u X ρ ≤ c * N := by
    have hre (ρ) (hρ : ρ ∈ w) : (ρ : ℂ).re = 1 / 2 :=
      hRH ρ ρ.2.1 ρ.2.2.1.le ρ.2.2.2.le (hw ρ hρ).1.le (hw ρ hρ).2
    let g : ℂ → ℝ := fun z => if z.im ≤ 1132491 then 1 else 0
    let F := fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
      if 0 < (ρ : ℂ).im then (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * g ρ else 0
    have hF : Summable F := Task399.inclusiveCount_summable 1132491
    have hsum : ∑ ρ ∈ w, F ρ ≤ N :=
      (hF.sum_le_tsum w (fun ρ _ => by dsimp [F, g]; split_ifs <;> positivity)).trans hN
    calc
      _ ≤ ∑ ρ ∈ w, c * F ρ := by
        apply Finset.sum_le_sum
        intro ρ hρ
        have hG := smoothingG_norm_half m hδ hu (hre ρ hρ)
        have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2) := by norm_num
        simp only [zeroSummand, F, g, (hw ρ hρ).1, hre ρ hρ, (hw ρ hρ).2,
          ite_true, mul_one, hexp]
        calc
          _ ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
              (2 * (1 + δ / 2) / (Real.exp (u / 2) + 1)) * X ^ (-(1 / 2) : ℝ) := by gcongr
          _ = _ := by dsimp only [c]; ring
      _ = c * ∑ ρ ∈ w, F ρ := by rw [Finset.mul_sum]
      _ ≤ c * N := mul_le_mul_of_nonneg_left hsum hc
  calc
    _ ≤ 2 * (c * N) := sum_abs_ordinate_le_lowEnv (· ≤ 1132491) s _ (zeroSummand_conj_lowEnv hδ) hcount
    _ = _ := by dsimp only [c]; ring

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

/-- The two first-band leaves from the same count bound on all twenty rows.
CONDITIONAL ON the verified height and Rosser count in Theorem 3.2. -/
theorem endpoint_sigma0_le_budget_lowEnv {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57)
    (hRH : VerifiedHeight 1132491) (hCount : RosserCountBound)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 1132491),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤
      if r.logIndex = 0 then (2002 / 1000000 : ℝ) else if r.logIndex = 43 then (1841 / 1000000 : ℝ) else if r.logIndex = 44 then (1117 / 1000000 : ℝ) else if r.logIndex = 45 then (678 / 1000000 : ℝ) else if r.logIndex = 46 then (411 / 1000000 : ℝ) else if r.logIndex = 47 then (250 / 1000000 : ℝ) else if r.logIndex = 48 then (152 / 1000000 : ℝ) else if r.logIndex = 49 then (92 / 1000000 : ℝ) else if r.logIndex = 50 then (56 / 1000000 : ℝ) else if r.logIndex = 51 then (34 / 1000000 : ℝ) else if r.logIndex = 52 then (21 / 1000000 : ℝ) else if r.logIndex = 53 then (13 / 1000000 : ℝ) else if r.logIndex = 54 then (8 / 1000000 : ℝ) else if r.logIndex = 55 then (5 / 1000000 : ℝ) else if r.logIndex = 56 then (3 / 1000000 : ℝ) else if r.logIndex = 57 then (2 / 1000000 : ℝ) else 0 := by
  obtain ⟨hδ, hu, _⟩ := row_reals_S10f hr
  have hX : 0 ≤ rowEndpointX r := by
    unfold rowEndpointX PrintedRow.threshold
    split_ifs
    · have hbase : (0 : ℝ) ≤ evenBase := by norm_num [evenBase]
      positivity
    · positivity
  have hN := (abs_le.mp (Task399.inclusive_rosser_bound hCount (T := 1132491) (by norm_num))).2
  have hc : Task399.inclusiveCount 1132491 ≤ 2001100 := by
    linarith [countMain_add_remainder_at_T0_le]
  exact (low_height_smoothing_sum_le_lowEnv hδ.le hu hX hRH hc s).trans (low_height_count_bound_le_budget_lowEnv hr hlow)

/-- The third band bound of displays 2.57 and 2.58, with the actual derivative factor.
CONDITIONAL ON the verified height and Rosser count in Theorem 3.2. -/
theorem sigma2_smoothing_sum_le_lowEnv {m : ℕ} {δ u X T : ℝ}
    (hm : 2 ≤ m) (hδ : 0 < δ) (hu : 0 < u) (hX : 0 ≤ X)
    (hT : 1132491 ≤ T) (hTH : T ≤ 30610000000)
    (hRH : VerifiedHeight 30610000000) (hCount : RosserCountBound)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => T < |ρ.1.im| ∧ |ρ.1.im| ≤ 30610000000),
        zeroSummand m δ u X ρ ≤
      2 * higherFactor m δ / ((Real.exp (u / 2) - 1) * δ ^ m) * zeroS2 m T *
        X ^ (-(1 / 2) : ℝ) := by
  classical
  let c := higherFactor m δ / ((Real.exp (u / 2) - 1) * δ ^ m) * X ^ (-(1 / 2) : ℝ)
  have he : 0 < Real.exp (u / 2) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hc : 0 ≤ c := by
    dsimp [c]
    exact mul_nonneg (div_nonneg (higherFactor_nonneg_S10 m hδ.le) (by positivity)) (by positivity)
  have hcount (w : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
      (hw : ∀ ρ ∈ w, 0 < (ρ : ℂ).im ∧ T < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ 30610000000) :
      ∑ ρ ∈ w, zeroSummand m δ u X ρ ≤ c * zeroS2 m T := by
    let g : ℂ → ℝ := fun z => if T < z.im ∧ z.im ≤ 30610000000 then 1 / z.im ^ (m + 1) else 0
    let F := fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
      if 0 < (ρ : ℂ).im then (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * g ρ else 0
    have hF : Summable F := summable_bounded_positive_zero_family 30610000000 g (by
      intro ρ hρ
      simp [g, not_le_of_gt hρ])
    have hsum : ∑ ρ ∈ w, F ρ ≤ zeroS2 m T :=
      (hF.sum_le_tsum w (fun ρ _ => by
        by_cases hp : 0 < (ρ : ℂ).im
        · dsimp [F, g]
          split_ifs <;> positivity
        · simp [F, hp])).trans (Task399.power_interval_S1k hm hT hTH hCount)
    calc
      _ ≤ ∑ ρ ∈ w, c * F ρ := by
        apply Finset.sum_le_sum
        intro ρ hρ
        obtain ⟨hpos, hlo, hhi⟩ := hw ρ hρ
        have hre := hRH ρ ρ.2.1 ρ.2.2.1.le ρ.2.2.2.le hpos.le hhi
        have hG := smoothingG_norm_higher_im m hδ hu ρ.2.2.1 ρ.2.2.2.le hpos
        rw [hre, show u * (1 / 2) = u / 2 by ring] at hG
        have hprod : Real.exp u - 1 = (Real.exp (u / 2) - 1) * (Real.exp (u / 2) + 1) := by
          have hsq : Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) := by
            rw [← Real.exp_add, show u / 2 + u / 2 = u by ring]
          nlinarith only [hsq]
        have hG' : ‖smoothingG m δ u ρ‖ ≤ higherFactor m δ /
            ((Real.exp (u / 2) - 1) * δ ^ m) * (1 / ρ.1.im ^ (m + 1)) := by
          refine hG.trans_eq ?_
          rw [hprod]
          field_simp [he.ne', hδ.ne', hpos.ne']
        have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2) := by norm_num
        simp only [zeroSummand, F, g, hpos, hlo, hhi, hre, true_and, ite_true, hexp]
        calc
          _ ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
              (higherFactor m δ / ((Real.exp (u / 2) - 1) * δ ^ m) *
                (1 / ρ.1.im ^ (m + 1))) * X ^ (-(1 / 2) : ℝ) := by gcongr
          _ = _ := by dsimp only [c]; ring
      _ = c * ∑ ρ ∈ w, F ρ := by rw [Finset.mul_sum]
      _ ≤ c * zeroS2 m T := mul_le_mul_of_nonneg_left hsum hc
  calc
    _ ≤ 2 * (c * zeroS2 m T) := sum_abs_ordinate_le_lowEnv (fun y => T < y ∧ y ≤ 30610000000) s _
      (zeroSummand_conj_lowEnv hδ.le) hcount
    _ = _ := by dsimp only [c]; ring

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

/-- The phase discount and Rosser partial summation give a tighter middle-band bound.
CONDITIONAL ON the verified height and Rosser count. -/
theorem middle_phase_sum_le_lowEnv {m : ℕ} {δ u X V c : ℝ} (hδ : 0 ≤ δ) (hu : 0 < u)
    (hu₁ : u ≤ 0.00000001) (hX : 0 ≤ X) (hV : 272519712 ≤ V) (hy : u * V ≤ 2)
    (hlog : Real.log (V / (2 * π)) ≤ c) (hRH : VerifiedHeight V) (hCount : RosserCountBound)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => 1132491 < |ρ.1.im| ∧ |ρ.1.im| ≤ V), zeroSummand m δ u X ρ ≤
      2 * (1 + δ / 2) * X ^ (-(1 / 2) : ℝ) *
        ((1 / (2 * π) + countQ 1132491) *
          (1.000001 * V * (c - 1) - u ^ 2 / 26 * (7 * V ^ 3 / 24 * 16)) +
          2 * countRemainder 1132491 * (1.000001 - (u * 1132491) ^ 2 / 26)) := by
  classical
  let U : ℝ := 1132491
  let φ (t : ℝ) := (1.000001 : ℝ) - (u * t) ^ 2 / 26
  let dφ (t : ℝ) := -(u ^ 2 * t / 13)
  let B := (1 / (2 * π) + countQ U) *
    (1.000001 * V * (c - 1) - u ^ 2 / 26 * (7 * V ^ 3 / 24 * 16)) + 2 * countRemainder U * φ U
  let C := (1 + δ / 2) * X ^ (-(1 / 2) : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hU : 0 < U := by norm_num [U]
  have hUV : U ≤ V := by dsimp [U]; linarith
  have hcon : Continuous φ := by dsimp [φ]; fun_prop
  have hdcon : Continuous dφ := by dsimp [dφ]; fun_prop
  have hd (t : ℝ) (_ : t ∈ Icc U V) : HasDerivAt φ (dφ t) t := by
    have h := (((hasDerivAt_id t).const_mul u).pow 2).div_const 26
    refine (h.const_sub 1.000001).congr_deriv (Eq.symm ?_)
    · dsimp [dφ]
      ring
  have hp (t : ℝ) (ht : t ∈ Icc U V) : 0 ≤ φ t := by
    have ht0 := hU.trans_le ht.1
    have hprod : u * t ≤ 2 := (mul_le_mul_of_nonneg_left ht.2 hu.le).trans hy
    have hsq := pow_le_pow_left₀ (mul_nonneg hu.le ht0.le) hprod 2
    dsimp [φ]
    linarith
  have hn (t : ℝ) (ht : t ∈ Icc U V) : dφ t ≤ 0 := by
    have ht0 := hU.trans_le ht.1
    exact neg_nonpos.mpr (by positivity)
  let g (z : ℂ) := if U < z.im ∧ z.im ≤ V then φ z.im else 0
  have hcount := rosser_window_bound_S1k (U := U) (V := V) le_rfl hUV hcon.continuousOn hd
    (hdcon.intervalIntegrable _ _) hp hn hCount
  have hq : 0 ≤ countQ U := by
    have hL : 0 < Real.log U := Real.log_pos (by norm_num [U])
    have hL' : 0 < Real.log (U / (2 * π)) := by
      apply Real.log_pos
      rw [lt_div_iff₀ (by positivity)]
      dsimp [U]
      linarith [Real.pi_lt_four]
    unfold countQ
    positivity
  have hi := middle_phase_integral_le_lowEnv hV hlog (u := u)
  have hcount' : positiveZeroSum g ≤ B := hcount.trans
    (add_le_add (mul_le_mul_of_nonneg_left hi (by positivity)) le_rfl)
  have hB (w : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
      (hw : ∀ ρ ∈ w, 0 < (ρ : ℂ).im ∧ U < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ V) :
      ∑ ρ ∈ w, zeroSummand m δ u X ρ ≤ C * B := by
    let F (ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) : ℝ :=
      if 0 < (ρ : ℂ).im then (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * g ρ else 0
    have hF : Summable F := summable_bounded_positive_zero_family V g (by
      intro ρ hv
      simp [g, not_le_of_gt hv])
    have hF₀ (ρ) : 0 ≤ F ρ := by
      by_cases hband : U < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ V
      · have h₀ := hp (ρ : ℂ).im ⟨hband.1.le, hband.2⟩
        dsimp [F, g]
        split_ifs <;> positivity
      · simp [F, g, hband]
    have hsum := (hF.sum_le_tsum w (fun ρ _ => hF₀ ρ)).trans hcount'
    calc
      _ ≤ ∑ ρ ∈ w, C * F ρ := by
        apply Finset.sum_le_sum
        intro ρ hρ
        obtain ⟨hγ, hUρ, hVρ⟩ := hw ρ hρ
        have hre := hRH ρ ρ.2.1 ρ.2.2.1.le ρ.2.2.2.le hγ.le hVρ
        have hpoint := smoothingG_norm_half_phase_lowEnv m hδ hu hu₁ hre hUρ.le
          ((mul_le_mul_of_nonneg_left hVρ hu.le).trans hy)
        have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2) := by norm_num
        simp only [F, g, hγ, hUρ, hVρ, true_and, ite_true, zeroSummand, hre, hexp]
        calc
          _ ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
              ((1 + δ / 2) * φ ρ.1.im) * X ^ (-(1 / 2) : ℝ) := by gcongr
          _ = _ := by dsimp only [C]; ring
      _ = C * ∑ ρ ∈ w, F ρ := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum hC
  calc
    _ ≤ 2 * (C * B) := sum_abs_ordinate_le_lowEnv (fun t => U < t ∧ t ≤ V) s _ (zeroSummand_conj_lowEnv hδ) hB
    _ = _ := by dsimp only [C, B, φ, U]; ring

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

set_option maxHeartbeats 8000000 in
/-- The joint middle and third band budget fits every Table 2 endpoint.
The middle band uses the phase of display 2.17. The third uses Lemma 3.1.
CONDITIONAL ON the verified height and Rosser count. -/
theorem endpoint_sigma12_phase_le_budget_lowEnv {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57)
    (hRH : VerifiedHeight 30610000000) (hCount : RosserCountBound)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    (∑ ρ ∈ s.filter (fun ρ => 1132491 < |ρ.1.im| ∧ |ρ.1.im| ≤ (r.height : ℝ)),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ) +
      (∑ ρ ∈ s.filter (fun ρ => (r.height : ℝ) < |ρ.1.im| ∧ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ) ≤
      (if r.logIndex = 0 then (717353 / 1000000 : ℝ) else if r.logIndex = 43 then (708313 / 1000000 : ℝ) else if r.logIndex = 44 then (743599 / 1000000 : ℝ) else if r.logIndex = 45 then (757666 / 1000000 : ℝ) else if r.logIndex = 46 then (760286 / 1000000 : ℝ) else if r.logIndex = 47 then (734370 / 1000000 : ℝ) else if r.logIndex = 48 then (733495 / 1000000 : ℝ) else if r.logIndex = 49 then (772476 / 1000000 : ℝ) else if r.logIndex = 50 then (749329 / 1000000 : ℝ) else if r.logIndex = 51 then (678293 / 1000000 : ℝ) else if r.logIndex = 52 then (542405 / 1000000 : ℝ) else if r.logIndex = 53 then (375099 / 1000000 : ℝ) else if r.logIndex = 54 then (242154 / 1000000 : ℝ) else if r.logIndex = 55 then (149611 / 1000000 : ℝ) else if r.logIndex = 56 then (92925 / 1000000 : ℝ) else if r.logIndex = 57 then (56388 / 1000000 : ℝ) else 0) + (if r.logIndex = 0 then (154281 / 1000000 : ℝ) else if r.logIndex = 43 then (152266 / 1000000 : ℝ) else if r.logIndex = 44 then (132554 / 1000000 : ℝ) else if r.logIndex = 45 then (115346 / 1000000 : ℝ) else if r.logIndex = 46 then (100986 / 1000000 : ℝ) else if r.logIndex = 47 then (86507 / 1000000 : ℝ) else if r.logIndex = 48 then (70515 / 1000000 : ℝ) else if r.logIndex = 49 then (54312 / 1000000 : ℝ) else if r.logIndex = 50 then (39435 / 1000000 : ℝ) else if r.logIndex = 51 then (25456 / 1000000 : ℝ) else if r.logIndex = 52 then (14599 / 1000000 : ℝ) else if r.logIndex = 53 then (8199 / 1000000 : ℝ) else if r.logIndex = 54 then (4704 / 1000000 : ℝ) else if r.logIndex = 55 then (2803 / 1000000 : ℝ) else if r.logIndex = 56 then (1652 / 1000000 : ℝ) else if r.logIndex = 57 then (1003 / 1000000 : ℝ) else 0) := by
  let δ : ℝ := r.deltaQ
  let u : ℝ := r.uQ
  let T : ℝ := r.height
  let A := (1 / (2 * 3.141592) + 0.000002 : ℝ)
  let η : ℝ := 1.000001
  let K := ((1 + δ / 2) / (1 - u / 2)) *
    (if r.logIndex = 0 then 1 / 2000000000 else (0.60653065975 : ℝ) ^ r.logIndex)
  let I (c : ℝ) := η * T * (c - 1) - u ^ 2 / 26 * (7 * T ^ 3 / 24 * 16)
  let S (c : ℝ) := A * ((1 + (r.m : ℝ) * c) / ((r.m : ℝ) ^ 2 * T ^ r.m)) + 16 / T ^ (r.m + 1)
  let F (j : ℝ) := η * ((2 * r.m + 1).factorial : ℝ) / ((r.m.factorial : ℝ) * j)
  have hpar : ∀ t ∈ tableTwo, 272519712 ≤ t.height ∧ t.uQ ≤ 1 / 10 ^ 8 ∧
      t.uQ * (t.height : ℚ) ≤ 2 := by decide +kernel
  obtain ⟨hTLo, huQ, hyQ⟩ := hpar r hr
  have hT : 272519712 ≤ T := by dsimp [T]; exact_mod_cast hTLo
  have hT₀ : 0 < T := by linarith
  have hu₁ : u ≤ (0.00000001 : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr huQ
    norm_num at h ⊢
    exact h
  have hy : u * T ≤ 2 := by dsimp [u, T]; exact_mod_cast hyQ
  have ⟨hm, _, _, _, _, _, hLo, hHi, _⟩ := tableTwo_parameters r hr
  have hL : 1132491 ≤ T := by linarith
  have hH : T ≤ 30610000000 := by dsimp [T]; exact_mod_cast hHi.le
  have hRhT : VerifiedHeight T := fun z hz ha hb hp ht => hRH z hz ha hb hp (ht.trans hH)
  obtain ⟨hδ, hu, hu2⟩ := row_reals_S10f hr
  have hδ' : 0 < δ := hδ
  have hu' : 0 < u := hu
  have hx : 0 ≤ rowEndpointX r := by
    unfold rowEndpointX PrintedRow.threshold
    split_ifs
    · have hbase : (0 : ℝ) ≤ evenBase := by norm_num [evenBase]
      positivity
    · positivity
  have hXp : 0 ≤ rowEndpointX r ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hx _
  have hK := endpoint_inverse_sqrt_le_lowEnv hr
  suffices ∃ c j : ℝ, 17 ≤ c ∧ 0 < j ∧ j ^ 2 ≤ 2 * (r.m : ℝ) + 1 ∧
      Real.log (T / (2 * π)) ≤ c ∧
      ((1 + δ) ^ (2 * r.m + 3) - 1) / (δ * (2 * (r.m : ℝ) + 3)) ≤ η ^ 2 ∧
      2 * (1 + δ / 2) * K * (A * I c + 16 * η) +
        (4 * F j / (u * δ ^ r.m)) * S c * K ≤
          (if r.logIndex = 0 then (717353 / 1000000 : ℝ) else if r.logIndex = 43 then (708313 / 1000000 : ℝ) else if r.logIndex = 44 then (743599 / 1000000 : ℝ) else if r.logIndex = 45 then (757666 / 1000000 : ℝ) else if r.logIndex = 46 then (760286 / 1000000 : ℝ) else if r.logIndex = 47 then (734370 / 1000000 : ℝ) else if r.logIndex = 48 then (733495 / 1000000 : ℝ) else if r.logIndex = 49 then (772476 / 1000000 : ℝ) else if r.logIndex = 50 then (749329 / 1000000 : ℝ) else if r.logIndex = 51 then (678293 / 1000000 : ℝ) else if r.logIndex = 52 then (542405 / 1000000 : ℝ) else if r.logIndex = 53 then (375099 / 1000000 : ℝ) else if r.logIndex = 54 then (242154 / 1000000 : ℝ) else if r.logIndex = 55 then (149611 / 1000000 : ℝ) else if r.logIndex = 56 then (92925 / 1000000 : ℝ) else if r.logIndex = 57 then (56388 / 1000000 : ℝ) else 0) + (if r.logIndex = 0 then (154281 / 1000000 : ℝ) else if r.logIndex = 43 then (152266 / 1000000 : ℝ) else if r.logIndex = 44 then (132554 / 1000000 : ℝ) else if r.logIndex = 45 then (115346 / 1000000 : ℝ) else if r.logIndex = 46 then (100986 / 1000000 : ℝ) else if r.logIndex = 47 then (86507 / 1000000 : ℝ) else if r.logIndex = 48 then (70515 / 1000000 : ℝ) else if r.logIndex = 49 then (54312 / 1000000 : ℝ) else if r.logIndex = 50 then (39435 / 1000000 : ℝ) else if r.logIndex = 51 then (25456 / 1000000 : ℝ) else if r.logIndex = 52 then (14599 / 1000000 : ℝ) else if r.logIndex = 53 then (8199 / 1000000 : ℝ) else if r.logIndex = 54 then (4704 / 1000000 : ℝ) else if r.logIndex = 55 then (2803 / 1000000 : ℝ) else if r.logIndex = 56 then (1652 / 1000000 : ℝ) else if r.logIndex = 57 then (1003 / 1000000 : ℝ) else 0) by
    obtain ⟨c, j, hc, hj, hj2, hlog, hq, hnum⟩ := this
    have hA : 0 ≤ A := by norm_num [A]
    have hI : 0 ≤ I c := by
      have hprod := pow_le_pow_left₀ (show 0 ≤ u * T by positivity) hy 2
      have heq : I c = T * (η * (c - 1) - (u * T) ^ 2 / 26 * (7 / 24 * 16)) := by
        dsimp [I]
        ring
      rw [heq]
      apply mul_nonneg hT₀.le
      dsimp [η]
      linarith
    have hS : 0 ≤ S c := by
      have : 0 ≤ c := by linarith
      dsimp [S, A]
      positivity
    have hPhase := middle_phase_sum_le_lowEnv (m := r.m) hδ'.le hu' hu₁ hx hT hy hlog hRhT hCount s
    have ⟨_, hQ₀, hR₀, hR₁⟩ := count_corrections_bounds (T := 1132491) (by norm_num) (by norm_num)
    have hQ : 1 / (2 * π) + countQ 1132491 ≤ A := by
      dsimp [A]
      exact add_le_add (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith [Real.pi_gt_d6])) hQ₀
    have hR : 2 * countRemainder 1132491 * (η - (u * 1132491) ^ 2 / 26) ≤ 16 * η := by
      calc
        _ ≤ 2 * countRemainder 1132491 * η :=
          mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
        _ ≤ _ := by gcongr; linarith
    have hCoef : (1 / (2 * π) + countQ 1132491) * I c +
        2 * countRemainder 1132491 * (η - (u * 1132491) ^ 2 / 26) ≤ A * I c + 16 * η :=
      add_le_add (mul_le_mul_of_nonneg_right hQ hI) hR
    have hBound1 : (∑ ρ ∈ s.filter (fun ρ => 1132491 < |ρ.1.im| ∧ |ρ.1.im| ≤ (r.height : ℝ)),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ) ≤ 2 * (1 + δ / 2) * K * (A * I c + 16 * η) := by
      refine hPhase.trans ?_
      have hbase := mul_le_mul_of_nonneg_left hCoef (show 0 ≤ 2 * (1 + δ / 2) *
        rowEndpointX r ^ (-(1 / 2) : ℝ) by positivity)
      exact hbase.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by positivity)) (by positivity))
    have hHigher : higherFactor r.m δ ≤ F j := by
      refine (higher_factor_bound r.m hδ').trans ?_
      have hγ : 0 ≤ η := by norm_num [η]
      have hroot := Real.sqrt_le_iff.mpr ⟨hγ, hq⟩
      have hjs := Real.le_sqrt_of_sq_le hj2
      unfold lambdaHigher F
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hroot (by positivity))
        (by positivity) (mul_le_mul_of_nonneg_left hjs (by positivity))
    have hDen : u / 2 * δ ^ r.m ≤ (Real.exp (u / 2) - 1) * δ ^ r.m := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith [Real.add_one_le_exp (u / 2)]
    have hF : 0 ≤ F j := by dsimp [F, η]; positivity
    have hFact : 2 * higherFactor r.m δ / ((Real.exp (u / 2) - 1) * δ ^ r.m) ≤
        4 * F j / (u * δ ^ r.m) := by
      have h := div_le_div₀ (show 0 ≤ 2 * F j by positivity)
        (mul_le_mul_of_nonneg_left hHigher (by norm_num : (0 : ℝ) ≤ 2)) (by positivity : 0 < u / 2 * δ ^ r.m) hDen
      refine h.trans_eq ?_
      ring
    have hFact₀ : 0 ≤ 2 * higherFactor r.m δ / ((Real.exp (u / 2) - 1) * δ ^ r.m) := by
      have hE := sub_nonneg.mpr (Real.one_le_exp (by positivity : 0 ≤ u / 2))
      have := higherFactor_nonneg_S10 r.m hδ'.le
      positivity
    have hBound2 : (∑ ρ ∈ s.filter (fun ρ => (r.height : ℝ) < |ρ.1.im| ∧ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ) ≤ (4 * F j / (u * δ ^ r.m)) * S c * K := by
      refine (sigma2_smoothing_sum_le_lowEnv hm hδ' hu' hx hL hH hRH hCount s).trans ?_
      have hS2 : zeroS2 r.m T ≤ S c := zeroS2_le_of_log hL hH (by linarith) hlog
      have hf := (mul_le_mul_of_nonneg_left hS2 hFact₀).trans (mul_le_mul_of_nonneg_right hFact hS)
      exact (mul_le_mul_of_nonneg_right hf hXp).trans (mul_le_mul_of_nonneg_left hK (by positivity))
    exact (add_le_add hBound1 hBound2).trans hnum
  have hr' := hr
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hlow <;> try omega
  · refine ⟨17 + 0.585344446, 33166 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series_lowEnv (k := 17) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial]
  · refine ⟨17 + 0.652045450, 33166 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series_lowEnv (k := 17) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial]
  · refine ⟨18 + 0.168993406, 36055 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series_lowEnv (k := 18) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial]
  · refine ⟨18 + 0.658988521, 38729 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series_lowEnv (k := 18) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial]
  · refine ⟨19 + 0.135462588, 41231 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series_lowEnv (k := 19) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial]
  · refine ⟨19 + 0.576548929, 43588 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series_lowEnv (k := 19) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial]
  · refine ⟨20 + 0.050053574, 47958 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series_lowEnv (k := 20) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial]
  · refine ⟨20 + 0.574584524, 55677 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series_lowEnv (k := 20) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial]
  · refine ⟨21 + 0.021540595, 64031 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series_lowEnv (k := 21) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial]
  · refine ⟨21 + 0.403042019, 75498 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series_lowEnv (k := 21) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial]
  · refine ⟨21 + 0.666627876, 88881 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series_lowEnv (k := 21) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial]
  · refine ⟨21 + 0.791762856, 98488 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series_lowEnv (k := 21) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial]
  · refine ⟨21 + 0.851283137, 104403 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series_lowEnv (k := 21) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial]
  · refine ⟨21 + 0.868902668, 106301 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series_lowEnv (k := 21) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial]
  · refine ⟨21 + 0.891570046, 109087 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series_lowEnv (k := 21) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial]
  · refine ⟨21 + 0.892013800, 109087 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series_lowEnv (k := 21) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial]


/-- LEAF: pages 8 and 9 Lemma 2.6, displays 2.50 to 2.58, for the sixteen rows of log index at
most 57 of Table 2 on page 13: the zeros with ordinate at most H = 3.061e10 contribute at most
(B0 + B1 + B2) X^(-1/2), with B0 = S02 of display 2.51 from N0 = 2001052, B1 = S12 of display
2.54 with the Rosser upper count at the printed T1 of the row, and B2 of display 2.58 from S2 of
display 2.41 with the printed sigma of the row, using Theorem 2.4 a, b and c with H = 3.061e10
and the bounds 2.25 and 2.28. The sibling of endpoint_low_height_envelope_high_S10 for rows 58 to
150. Uncertified mpmath envelope 0.873634 at log 4e18, 0.873689 at row 45, 0.057392 at row 57.
Class HARD. -/
theorem endpoint_low_height_envelope_low_S1k {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ lowRowEnvelopeBudgetS1k r.logIndex := by
  classical
  have hRH : Task259.VerifiedHeight 30610000000 := Task259.published_verified_height
  have hCount : Task259.RosserCountBound := Task259.published_zero_count
  have hlo : Task259.VerifiedHeight 1132491 :=
    fun z hz ha hb hc hd => hRH z hz ha hb hc (hd.trans (by norm_num))
  have h₀ := endpoint_sigma0_le_budget_lowEnv hr hlow hlo hCount s
  have h₁₂ := endpoint_sigma12_phase_le_budget_lowEnv hr hlow hRH hCount s
  have hp := tableTwo_parameters r hr
  have ht0 : (1132491 : ℝ) ≤ r.height := by exact_mod_cast hp.2.2.2.2.2.2.1.le
  have ht1 : (r.height : ℝ) ≤ 30610000000 := by exact_mod_cast hp.2.2.2.2.2.2.2.1.le
  have hsplit : ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 30610000000),
      zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ =
    (∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 1132491),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ) +
      ((∑ ρ ∈ s.filter (fun ρ => 1132491 < |ρ.1.im| ∧ |ρ.1.im| ≤ (r.height : ℝ)),
          zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ) +
        ∑ ρ ∈ s.filter (fun ρ => (r.height : ℝ) < |ρ.1.im| ∧ |ρ.1.im| ≤ 30610000000),
          zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ) := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ρ _
    by_cases h0 : |ρ.1.im| ≤ (1132491 : ℝ)
    · have hh := (h0.trans ht0).trans ht1
      have h1 := not_lt.mpr (h0.trans ht0)
      simp [h0, hh, h1, not_lt.mpr h0]
    · by_cases h1 : |ρ.1.im| ≤ (r.height : ℝ)
      · simp [h0, h1, h1.trans ht1, lt_of_not_ge h0, not_lt.mpr h1]
      · by_cases hh : |ρ.1.im| ≤ (30610000000 : ℝ)
        · simp [h0, h1, hh, lt_of_not_ge h1]
        · simp [h0, h1, hh]
  rw [hsplit]
  have hbud : (if r.logIndex = 0 then (2002 / 1000000 : ℝ) else if r.logIndex = 43 then (1841 / 1000000 : ℝ) else if r.logIndex = 44 then (1117 / 1000000 : ℝ) else if r.logIndex = 45 then (678 / 1000000 : ℝ) else if r.logIndex = 46 then (411 / 1000000 : ℝ) else if r.logIndex = 47 then (250 / 1000000 : ℝ) else if r.logIndex = 48 then (152 / 1000000 : ℝ) else if r.logIndex = 49 then (92 / 1000000 : ℝ) else if r.logIndex = 50 then (56 / 1000000 : ℝ) else if r.logIndex = 51 then (34 / 1000000 : ℝ) else if r.logIndex = 52 then (21 / 1000000 : ℝ) else if r.logIndex = 53 then (13 / 1000000 : ℝ) else if r.logIndex = 54 then (8 / 1000000 : ℝ) else if r.logIndex = 55 then (5 / 1000000 : ℝ) else if r.logIndex = 56 then (3 / 1000000 : ℝ) else if r.logIndex = 57 then (2 / 1000000 : ℝ) else 0) + ((if r.logIndex = 0 then (717353 / 1000000 : ℝ) else if r.logIndex = 43 then (708313 / 1000000 : ℝ) else if r.logIndex = 44 then (743599 / 1000000 : ℝ) else if r.logIndex = 45 then (757666 / 1000000 : ℝ) else if r.logIndex = 46 then (760286 / 1000000 : ℝ) else if r.logIndex = 47 then (734370 / 1000000 : ℝ) else if r.logIndex = 48 then (733495 / 1000000 : ℝ) else if r.logIndex = 49 then (772476 / 1000000 : ℝ) else if r.logIndex = 50 then (749329 / 1000000 : ℝ) else if r.logIndex = 51 then (678293 / 1000000 : ℝ) else if r.logIndex = 52 then (542405 / 1000000 : ℝ) else if r.logIndex = 53 then (375099 / 1000000 : ℝ) else if r.logIndex = 54 then (242154 / 1000000 : ℝ) else if r.logIndex = 55 then (149611 / 1000000 : ℝ) else if r.logIndex = 56 then (92925 / 1000000 : ℝ) else if r.logIndex = 57 then (56388 / 1000000 : ℝ) else 0) + (if r.logIndex = 0 then (154281 / 1000000 : ℝ) else if r.logIndex = 43 then (152266 / 1000000 : ℝ) else if r.logIndex = 44 then (132554 / 1000000 : ℝ) else if r.logIndex = 45 then (115346 / 1000000 : ℝ) else if r.logIndex = 46 then (100986 / 1000000 : ℝ) else if r.logIndex = 47 then (86507 / 1000000 : ℝ) else if r.logIndex = 48 then (70515 / 1000000 : ℝ) else if r.logIndex = 49 then (54312 / 1000000 : ℝ) else if r.logIndex = 50 then (39435 / 1000000 : ℝ) else if r.logIndex = 51 then (25456 / 1000000 : ℝ) else if r.logIndex = 52 then (14599 / 1000000 : ℝ) else if r.logIndex = 53 then (8199 / 1000000 : ℝ) else if r.logIndex = 54 then (4704 / 1000000 : ℝ) else if r.logIndex = 55 then (2803 / 1000000 : ℝ) else if r.logIndex = 56 then (1652 / 1000000 : ℝ) else if r.logIndex = 57 then (1003 / 1000000 : ℝ) else 0)) ≤ lowRowEnvelopeBudgetS1k r.logIndex := by
    have hr' := hr
    simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hlow <;> try omega
    all_goals norm_num [lowRowEnvelopeBudgetS1k]
  linarith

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

/-- Per row form of the bound 4e-5 on the zeros above 3.061e10 for rows of log index 43 to 57, from rational facts. -/
theorem low_row_tail4_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57)
    (hL0 : r.logIndex ≠ 0) (q j s : ℚ) (hq : 0 ≤ q) (hj : 0 < j) (hs1 : 1 ≤ s)
    (hQ : ((1 + r.deltaQ) ^ (2 * r.m + 3) - 1) / (r.deltaQ * (2 * r.m + 3)) ≤ q ^ 2)
    (hj2 : j ^ 2 ≤ 2 * r.m + 1)
    (hsX : s ^ 2 * (1 + r.deltaQ) ≤ (2718 / 1000) ^ r.logIndex * (1 - r.uQ))
    (hmidN : q * ((2 * r.m + 1).factorial : ℚ) / ((r.m.factorial : ℚ) * j) * 3 /
        (r.uQ * r.deltaQ ^ r.m) * (1 / (30610000000 : ℚ) ^ r.m) * (1 / s) ≤ 1 / 100000)
    (htopN : q * ((2 * r.m + 1).factorial : ℚ) / ((r.m.factorial : ℚ) * j) * 3 /
        (r.uQ * r.deltaQ ^ r.m) * (1 / (3000000000000 : ℚ) ^ r.m) ≤ 1 / 100000)
    (Z : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ Z.filter (fun ρ => ¬ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ 4 / 100000 := by
  obtain ⟨hδ, hu, hu2⟩ := row_reals_S10f hr
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hsq : (s : ℝ) ^ 2 ≤ rowEndpointX r := by
    refine sq_le_endpoint_S10f hL0 hδ.le hu (by linarith) ?_
    have h := (Rat.cast_le (K := ℝ)).mpr hsX
    push_cast at h ⊢
    linarith
  have hX1 := one_le_endpoint_of_sq_S1k hsR hsq
  have hmid := mid_numeric_of_row_S10f hr hL0 q j s hq hj (by linarith) hQ hj2 hsX hmidN
  have htop := top_numeric_of_row_S10f hr q j hq hj hQ hj2 htopN
  exact high_tail_of_facts_S1k hr hlow hX1 hmid htop Z

/-- Per row form of the bound 4e-5 on the zeros above 3.061e10 for the first row of Table 2, threshold 4 10^18. -/
theorem row0_tail4_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57)
    (hL0 : r.logIndex = 0) (q j s : ℚ) (hq : 0 ≤ q) (hj : 0 < j) (hs1 : 1 ≤ s)
    (hQ : ((1 + r.deltaQ) ^ (2 * r.m + 3) - 1) / (r.deltaQ * (2 * r.m + 3)) ≤ q ^ 2)
    (hj2 : j ^ 2 ≤ 2 * r.m + 1)
    (hsX : s ^ 2 * (1 + r.deltaQ) ≤ 4 * 10 ^ 18 * (1 - r.uQ))
    (hmidN : q * ((2 * r.m + 1).factorial : ℚ) / ((r.m.factorial : ℚ) * j) * 3 /
        (r.uQ * r.deltaQ ^ r.m) * (1 / (30610000000 : ℚ) ^ r.m) * (1 / s) ≤ 1 / 100000)
    (htopN : q * ((2 * r.m + 1).factorial : ℚ) / ((r.m.factorial : ℚ) * j) * 3 /
        (r.uQ * r.deltaQ ^ r.m) * (1 / (3000000000000 : ℚ) ^ r.m) ≤ 1 / 100000)
    (Z : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ Z.filter (fun ρ => ¬ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ 4 / 100000 := by
  obtain ⟨hδ, hu, hu2⟩ := row_reals_S10f hr
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hsq : (s : ℝ) ^ 2 ≤ rowEndpointX r := by
    refine sq_le_endpoint_row0_S1k hL0 hδ.le hu (by linarith) ?_
    have h := (Rat.cast_le (K := ℝ)).mpr hsX
    push_cast at h ⊢
    linarith
  have hX1 := one_le_endpoint_of_sq_S1k hsR hsq
  have hmid := mid_numeric_row0_S1k hr hL0 q j s hq hj (by linarith) hQ hj2 hsX hmidN
  have htop := top_numeric_of_row_S10f hr q j hq hj hQ hj2 htopN
  exact high_tail_of_facts_S1k hr hlow hX1 hmid htop Z

/-- The zeros of ordinate above 3.061e10 contribute at most 4e-5 at the endpoint of each of the
sixteen rows of log index at most 57. CONDITIONAL ON verified_height_three_e12_S10 and
endpoint_power_tail_low_S1k. -/
theorem endpoint_above_H_low_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ 4 / 100000 := by
  have hr' := hr
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hlow <;> try omega
  · exact row0_tail4_S1k hr' hlow rfl (11 / 10) 3 1999000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_S1k hr' hlow (by decide) (11 / 10) 3 2169000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_S1k hr' hlow (by decide) (11 / 10) 3 3576000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_S1k hr' hlow (by decide) (11 / 10) 3 5896000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_S1k hr' hlow (by decide) (11 / 10) 4 9721000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_S1k hr' hlow (by decide) (11 / 10) 4 16020000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_S1k hr' hlow (by decide) (11 / 10) 4 26420000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_S1k hr' hlow (by decide) (11 / 10) 5 43560000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_S1k hr' hlow (by decide) (11 / 10) 6 71810000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_S1k hr' hlow (by decide) (11 / 10) 7 118400000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_S1k hr' hlow (by decide) (11 / 10) 8 195200000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_S1k hr' hlow (by decide) (11 / 10) 9 321800000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_S1k hr' hlow (by decide) (11 / 10) 10 530500000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_S1k hr' hlow (by decide) (11 / 10) 10 874700000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_S1k hr' hlow (by decide) (11 / 10) 10 1442000000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_S1k hr' hlow (by decide) (11 / 10) 10 2377000000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s

/-- Assembly: the exact statement of table_endpoint_budget_low through the paper's Lemma 2.6
envelope below 3.061e10 and the Platt and Trudgian height above. CONDITIONAL ON
endpoint_low_height_envelope_low_S1k, verified_height_three_e12_S10 and
endpoint_power_tail_low_S1k. -/
theorem table_endpoint_budget_low_env_route_S1k {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 - zeroError r.m r.deltaQ r.uQ (rowEndpointX r)) := by
  have hL0 : 0 ≤ lowRowEnvelopeBudgetS1k r.logIndex := by
    simpa using endpoint_low_height_envelope_low_S1k hr hlow ∅
  have hZ : zeroError r.m r.deltaQ r.uQ (rowEndpointX r) ≤
      lowRowEnvelopeBudgetS1k r.logIndex + 4 / 100000 := by
    unfold zeroError
    refine tsum_le_of_sum_le' (by linarith) (fun s => ?_)
    rw [← Finset.sum_filter_add_sum_filter_not s (fun ρ => |ρ.1.im| ≤ 30610000000)]
    exact add_le_add (endpoint_low_height_envelope_low_S1k hr hlow s)
      (endpoint_above_H_low_S1k hr hlow s)
  obtain ⟨hδ, hu, hu2⟩ := row_reals_S10f hr
  have hth : 0 < r.threshold := by
    unfold PrintedRow.threshold
    split_ifs
    · norm_num [evenBase]
    · exact Real.exp_pos _
  have hX : 0 < rowEndpointX r := by
    unfold rowEndpointX
    have := Real.exp_pos (r.uQ : ℝ)
    positivity
  have hE : 0 < Real.exp (r.uQ : ℝ) - 1 := by
    have := Real.add_one_lt_exp hu.ne'
    linarith
  have hP : 0 < (Real.exp r.uQ - 1) * rowEndpointX r := mul_pos hE hX
  refine (endpoint_budget_numeric_env_low_S1k hr hlow).trans_le ?_
  apply mul_le_mul_of_nonneg_left _ hP.le
  linarith

/-- Assembly: the exact statement of Task92.table_endpoint_budget of Decomp92.lean for all twenty
rows of Table 2, by the paper's own Lemma 2.6 envelope below 3.061e10 on every row and the Platt
and Trudgian height 3e12 above. CONDITIONAL ON six HARD leaves: endpoint_low_height_envelope_low_S1k,
endpoint_low_height_envelope_high_S10, verified_height_three_e12_S10, endpoint_power_tail_low_S1k,
endpoint_mid_power_tail_S10 and endpoint_top_power_tail_S10. No actual zero sum, no B41 term and
no zero density input remain. -/
theorem table_endpoint_budget_env_route_S1k {r : PrintedRow} (hr : r ∈ tableTwo) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 - zeroError r.m r.deltaQ r.uQ (rowEndpointX r)) := by
  by_cases h : r.logIndex ≤ 57
  · exact table_endpoint_budget_low_env_route_S1k hr h
  · exact table_endpoint_budget_high_numeric_closed_S10f hr (by omega)

#print axioms budget_from_facts_k_S1k
#print axioms numeric_env_low_of_row_S1k
#print axioms numeric_env_row0_S1k
#print axioms endpoint_budget_numeric_env_low_S1k
#print axioms low_row_tail4_S1k
#print axioms row0_tail4_S1k
#print axioms endpoint_above_H_low_S1k
#print axioms table_endpoint_budget_low_env_route_S1k
#print axioms table_endpoint_budget_env_route_S1k

end LeanLab.KadiriLumley2014.Task92
