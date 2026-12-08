/-
P0059, Kadiri and Lumley 2014, arXiv 1407.7902v1, pages 8 and 9 Lemma 2.6, displays 2.50 to 2.58,
and Table 2 on page 13. SPLIT of the HARD leaf endpoint_low_height_envelope_low_S1k of
SPLIT_table_endpoint_budget_low_env.lean into the three pieces of Lemma 2.6, ROUTE BURST S1
burst-20261127, unit S1-05 p9: Sigma0 over the ordinates up to T0 = 1132491, Sigma1 from T0 to
the printed T1 of the row, and Sigma2 from T1 to H = 3.061e10, bounded by B0, B1 and B2 times
X^(-1/2). The budgets are the falsifier values B0, B1, B2 at point iii of
notes/burst-20261115/scripts/actualzeros_rows/row_00.json to row_15.json, divided by sqrt X and
rounded up at the sixth decimal; their sum is below lowRowEnvelopeBudgetS1k on every row.
AI wrote this Lean code. Goldbach is open.

PROGRESS, chat OMOS lomos 20261201T2114Z: the Sigma1 piece is proved. The other two pieces
are open with a located obstruction. Sigma0 needs `riemannZeta (1 / 2) != 0`, since by
`published_verified_height` every strip zero with ordinate zero is the single point `1/2`,
whose multiplicity `analyticOrderNatAt riemannZeta (1/2)` is the only term the published
low-zero data does not count, and the budget slack is 4.7e-4 relative (about 950 order
units). The Euler-Maclaurin zero-free boxes in HelfgottMajor/Feed1122ZetaLowBox.lean are
stated for `0 < im` only. Sigma2 needs the weighted L1 derivative mass
`higherFactor m delta` of display 2.58 at its true value: the budget equals
`2 F / ((exp (u/2) - 1) delta^m) * zeroS2 * X^(-1/2)` with `F` the numerically evaluated
integral, about `0.860` times the in-tree Cauchy-Schwarz bound `lambdaHigher` of
WeightHigherFactor.lean on every row, so the certified bound misses the budget by a
uniform factor 0.860.
-/
import LeanLab.KadiriLumley2014.SPLIT_table_endpoint_budget_low_env
import LeanLab.HelfgottMajor.Feed1122ZetaLowBox

namespace LeanLab.KadiriLumley2014.Task92
open Real Set MeasureTheory Finset
open Task64

set_option maxHeartbeats 4000000

/-- Budget for Sigma0 of Lemma 2.6, B0 = S02 of display 2.51 times X^(-1/2) at the row endpoint,
rows of log index at most 57 of Table 2 on page 13; data only, uncertified falsifier values. -/
noncomputable def envelopeB0BudgetS1k : ℕ → ℝ
  | 0 => 0.002002 | 43 => 0.001841 | 44 => 0.001117 | 45 => 0.000678
  | 46 => 0.000411 | 47 => 0.000250 | 48 => 0.000152 | 49 => 0.000092
  | 50 => 0.000056 | 51 => 0.000034 | 52 => 0.000021 | 53 => 0.000013
  | 54 => 0.000008 | 55 => 0.000005 | 56 => 0.000003 | 57 => 0.000002
  | _ => 0

/-- Budget for Sigma1 of Lemma 2.6, B1 = S12 of display 2.54 times X^(-1/2) at the row endpoint,
rows of log index at most 57 of Table 2 on page 13; data only, uncertified falsifier values. -/
noncomputable def envelopeB1BudgetS1k : ℕ → ℝ
  | 0 => 0.717353 | 43 => 0.708313 | 44 => 0.743599 | 45 => 0.757666
  | 46 => 0.760286 | 47 => 0.734370 | 48 => 0.733495 | 49 => 0.772476
  | 50 => 0.749329 | 51 => 0.678293 | 52 => 0.542405 | 53 => 0.375099
  | 54 => 0.242154 | 55 => 0.149611 | 56 => 0.092925 | 57 => 0.056388
  | _ => 0

/-- Budget for Sigma2 of Lemma 2.6, B2 of display 2.58 times X^(-1/2) at the row endpoint,
rows of log index at most 57 of Table 2 on page 13; data only, uncertified falsifier values. -/
noncomputable def envelopeB2BudgetS1k : ℕ → ℝ
  | 0 => 0.154281 | 43 => 0.152266 | 44 => 0.132554 | 45 => 0.115346
  | 46 => 0.100986 | 47 => 0.086507 | 48 => 0.070515 | 49 => 0.054312
  | 50 => 0.039435 | 51 => 0.025456 | 52 => 0.014599 | 53 => 0.008199
  | 54 => 0.004704 | 55 => 0.002803 | 56 => 0.001652 | 57 => 0.001003
  | _ => 0

/-- `zeroSummand` is invariant under conjugation of the zero. -/
private theorem zeroSummand_conj_S1k {m : ℕ} {δ u X : ℝ} (hδ : 0 ≤ δ)
    (ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    zeroSummand m δ u X (stripZeroConjS1k ρ) = zeroSummand m δ u X ρ := by
  have hne : (ρ : ℂ) ≠ 1 := by
    intro h
    have hre : (ρ : ℂ).re = 1 := by rw [h]; simp
    linarith [ρ.2.2.2]
  simp only [stripZeroConjS1k]
  unfold zeroSummand
  simp only
  rw [analyticOrderNatAt_zeta_conj_S1k hne, Complex.conj_re,
    Task301.smoothingG_norm_conj m hδ u (ρ : ℂ)]

/-- Page 8 display 2.52 in summand form: on the critical line each zero contributes at most
`2 (1 + delta / 2) / (e ^ (u/2) + 1)` times `X ^ (-1/2)`. -/
private theorem zeroSummand_le_critical_S1k {m : ℕ} {δ u : ℝ} (hδ : 0 ≤ δ) (hu : 0 < u)
    {X : ℝ} (hX : 0 ≤ X) (ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
    (hre : (ρ : ℂ).re = 1 / 2) :
    zeroSummand m δ u X ρ ≤
      2 * (1 + δ / 2) / (Real.exp (u / 2) + 1) *
        ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * X ^ (-(1 / 2) : ℝ)) := by
  have hpow : (1 / 2 : ℝ) - 1 = -(1 / 2) := by norm_num
  have hG := smoothingG_norm_half m hδ hu (s := (ρ : ℂ)) hre
  have hOrd : (0 : ℝ) ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := by positivity
  have hXp : (0 : ℝ) ≤ X ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hX _
  unfold zeroSummand
  rw [hre, hpow]
  calc (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * ‖smoothingG m δ u (ρ : ℂ)‖ *
        X ^ (-(1 / 2) : ℝ)
      ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
          (2 * (1 + δ / 2) / (Real.exp (u / 2) + 1)) * X ^ (-(1 / 2) : ℝ) := by
        gcongr
    _ = 2 * (1 + δ / 2) / (Real.exp (u / 2) + 1) *
          ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * X ^ (-(1 / 2) : ℝ)) := by ring

/-- A finite set of positive-ordinate strip zeros in `(1132491, T1]` carries at most the
Rosser count of `T1 + 1` minus the published low-zero count. -/
private theorem count_window_le_S1k {T1 : ℝ} (hT1 : 1132491 < T1)
    (w : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
    (hwpos : ∀ ρ ∈ w, 0 < (ρ : ℂ).im)
    (hwlo : ∀ ρ ∈ w, 1132491 ≤ (ρ : ℂ).im)
    (hwH : ∀ ρ ∈ w, (ρ : ℂ).im ≤ T1) :
    ∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) ≤
      Task259.countMain (T1 + 1) + Task259.countRemainder (T1 + 1) - 2001052 := by
  classical
  set W : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} → ℝ := fun ρ =>
    if 0 < (ρ : ℂ).im then
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
        (if 1132491 ≤ (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ T1 then 1 else 0) else 0 with hWdef
  set Inc : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} → ℝ := fun ρ =>
    if 0 < (ρ : ℂ).im then
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
        (if (ρ : ℂ).im ≤ T1 then 1 else 0) else 0 with hIncdef
  set Low : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} → ℝ := fun ρ =>
    if 0 < (ρ : ℂ).im then
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
        (if (ρ : ℂ).im < 1132491 then 1 else 0) else 0 with hLowdef
  have hWsumm : Summable W := by
    refine Task259.summable_bounded_positive_zero_family T1
      (fun z : ℂ => if 1132491 ≤ z.im ∧ z.im ≤ T1 then 1 else 0) ?_
    intro ρ hρ
    have h : ¬ ((ρ : ℂ).im ≤ T1) := not_le.mpr hρ
    simp [h]
  have hIncsumm : Summable Inc := by
    refine Task259.summable_bounded_positive_zero_family (T1 + 1)
      (fun z : ℂ => if z.im ≤ T1 then 1 else 0) ?_
    intro ρ hρ
    have h : ¬ ((ρ : ℂ).im ≤ T1) := by linarith
    simp [h]
  have hLowsumm : Summable Low := Task259.zeroCount_summable 1132491
  have hstep1 : ∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) ≤ ∑' ρ, W ρ := by
    have h1 : ∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) = ∑ ρ ∈ w, W ρ := by
      apply Finset.sum_congr rfl
      intro ρ hρ
      have hp : 0 < (ρ : ℂ).im := hwpos ρ hρ
      have hl : 1132491 ≤ (ρ : ℂ).im := hwlo ρ hρ
      have hh : (ρ : ℂ).im ≤ T1 := hwH ρ hρ
      simp [hWdef, hp, hl, hh]
    rw [h1]
    exact hWsumm.sum_le_tsum w (fun ρ _ => by
      simp only [hWdef]
      split_ifs <;> positivity)
  have hscalar : ∀ γ : ℝ, (if 1132491 ≤ γ ∧ γ ≤ T1 then (1:ℝ) else 0) +
      (if γ < 1132491 then 1 else 0) = (if γ ≤ T1 then 1 else 0) := by
    intro γ
    by_cases h1 : 1132491 ≤ γ
    · by_cases h2 : γ ≤ T1
      · have h3 : ¬ γ < 1132491 := by linarith
        simp [h1, h2, h3]
      · have h3 : ¬ γ < 1132491 := by linarith
        simp [h1, h2]
    · by_cases h2 : γ ≤ T1
      · have h3 : γ < 1132491 := by linarith
        simp [h1, h2, h3]
      · exact absurd (by linarith : γ ≤ T1) h2
  have hsplit : (∑' ρ, W ρ) + ∑' ρ, Low ρ = ∑' ρ, Inc ρ := by
    rw [← hWsumm.tsum_add hLowsumm]
    apply tsum_congr
    intro ρ
    by_cases hp : 0 < (ρ : ℂ).im
    · simp only [hWdef, hIncdef, hLowdef, ite_eq_left hp]
      rw [← mul_add, hscalar (ρ : ℂ).im]
    · simp [hWdef, hIncdef, hLowdef, hp]
  have hN0 : ∑' ρ, Low ρ = 2001052 := (Task259.published_low_zero_data).2.1
  have hInc_le : (∑' ρ, Inc ρ) ≤
      Task259.countMain (T1 + 1) + Task259.countRemainder (T1 + 1) := by
    have hle : (∑' ρ, Inc ρ) ≤ Task259.zeroCount (T1 + 1) := by
      refine hIncsumm.tsum_le_tsum (fun ρ => ?_) (Task259.zeroCount_summable (T1 + 1))
      by_cases hp : 0 < (ρ : ℂ).im
      · simp only [hIncdef, ite_eq_left hp]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        split_ifs with h1 h2
        · rfl
        · exact absurd (by linarith) h2
        · norm_num
        · rfl
      · simp [hIncdef, Task259.zeroCount, Task259.positiveZeroSum, hp]
    have herr := (abs_le.mp (Task259.published_zero_count (T1 + 1) (by linarith))).2
    linarith
  have key : (∑' ρ, W ρ) + 2001052 ≤
      Task259.countMain (T1 + 1) + Task259.countRemainder (T1 + 1) := by
    have hL : (∑' ρ, Low ρ) = 2001052 := hN0
    rw [← hL]
    calc (∑' ρ, W ρ) + ∑' ρ, Low ρ = ∑' ρ, Inc ρ := hsplit
      _ ≤ Task259.countMain (T1 + 1) + Task259.countRemainder (T1 + 1) := hInc_le
  linarith


/-- `π` to twenty places, from below. -/
private lemma pi_gt_S1k : (3.14159265358979323846 : ℝ) < π := Real.pi_gt_d20

/-- `exp (-1/2)` is at most the rational `0.60653065975`. -/
private lemma exp_neg_half_le_S1k : Real.exp (-(1 / 2) : ℝ) ≤ 60653065975 / 10 ^ 11 := by
  have hsq : (16487212706 / 10 ^ 10 : ℝ) ^ 2 ≤ Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    norm_num at h ⊢
    linarith
  have hs : (16487212706 / 10 ^ 10 : ℝ) ≤ Real.exp (1 / 2) := by
    rw [Real.exp_half]
    exact (Real.le_sqrt (by norm_num) (Real.exp_pos 1).le).2 hsq
  have hs0 : (0 : ℝ) < 16487212706 / 10 ^ 10 := by norm_num
  have hinv : Real.exp (-(1 / 2) : ℝ) = (Real.exp (1 / 2 : ℝ))⁻¹ := Real.exp_neg _
  rw [hinv]
  exact (inv_anti₀ hs0 hs).trans (by norm_num)

/-- `exp (u/2)` is at most `1 + u/2 + u^2` in the small range. -/
private lemma exp_half_le_S1k {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1 / 10000) :
    Real.exp (u / 2) ≤ 1 + u / 2 + u ^ 2 := by
  set x := u / 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx]; linarith
  have hb := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hx1) (n := 3) (by norm_num)
  have h1 := (abs_le.mp hb).2
  have hsum : (∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℝ)) = 1 + x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h1
  norm_num [Nat.factorial] at h1
  rw [abs_of_nonneg hx0] at h1
  have hx3 : x ^ 3 * (2 / 9) ≤ x ^ 2 / 2 := by nlinarith [hx0, hx1]
  have hu2 : u = 2 * x := by rw [hx]; ring
  have hx2 : x ^ 2 ≤ u ^ 2 := by rw [hu2]; nlinarith [hx0]
  linarith [h1, hx3, hx2]

/-- The smoothing coefficient of display 2.52 on the critical line is at most
`2 (1 + delta/2) / (2 + u/2)`. -/
private lemma coef_le_S1k {δ u : ℝ} (hδ : 0 ≤ δ) (hu : 0 < u) (hu1 : u ≤ 1 / 10000) :
    2 * (1 + δ / 2) / (Real.exp (u / 2) + 1) ≤ 2 * (1 + δ / 2) / (2 + u / 2) := by
  have h1 : 2 + u / 2 ≤ Real.exp (u / 2) + 1 := by
    have := Real.add_one_le_exp (u / 2)
    linarith
  have h2 : (0 : ℝ) < 2 + u / 2 := by linarith
  exact div_le_div_of_nonneg_left (by linarith) h2 h1

/-- The main term plus the Rosser error at `T` is bounded by the linear form in `c`, an upper
bound for `log (T / 2 pi)`. -/
private theorem countMain_add_countRemainder_le_S1k {T c : ℝ} (hT : 30 ≤ T) (hc0 : 0 ≤ c)
    (hc22 : c ≤ 22) (hlog : Real.log (T / (2 * π)) ≤ c) :
    Task259.countMain T + Task259.countRemainder T ≤
      T / (2 * 3.14159265358979323846) * (c - 1) + 7 / 8 + 0.137 * c + 3634 / 1000 := by
  have hpil := pi_gt_S1k
  have hpih : π < 3.1416 := Real.pi_lt_d4
  have hT0 : (0 : ℝ) < T := by linarith
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hlog1 : 1 ≤ Real.log (T / (2 * π)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h1 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
    have h2 : (2.7182818286 : ℝ) ≤ T / (2 * π) := by
      rw [le_div_iff₀ h2pi]
      nlinarith [hpih]
    linarith
  have hle1 : T / (2 * π) ≤ T / (2 * 3.14159265358979323846) :=
    div_le_div_of_nonneg_left hT0.le (by norm_num) (by linarith)
  have hle2 : Real.log (T / (2 * π)) - 1 ≤ c - 1 := by linarith
  have hcM : Task259.countMain T ≤ T / (2 * 3.14159265358979323846) * (c - 1) + 7 / 8 := by
    unfold Task259.countMain
    have hm := mul_le_mul hle1 hle2 (by linarith) (by positivity)
    linarith
  have hlogT : Real.log T ≤ c + 2 := by
    have hsplit : Real.log T = Real.log (T / (2 * π)) + Real.log (2 * π) := by
      rw [Real.log_div hT0.ne' h2pi.ne', sub_add_cancel]
    have h2 : Real.log (2 * π) ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by positivity)]
      have he : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h3 : (2.7182818283 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 :=
        pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 2
      have h6 : 2 * π ≤ 6.2832 := by linarith
      rw [he]
      norm_num at h3 ⊢
      linarith
    linarith
  have hlogT0 : 0 < Real.log T := Real.log_pos (by linarith)
  have hloglog : Real.log (Real.log T) ≤ 4 := by
    have h1 : Real.log (Real.log T) ≤ Real.log 24 := Real.log_le_log hlogT0 (by linarith)
    have h2 : Real.log 24 ≤ 4 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he : Real.exp 4 = Real.exp 1 ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h3 : (2.7182818283 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 :=
        pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4
      rw [he]
      norm_num at h3 ⊢
      linarith
    linarith
  have hcR : Task259.countRemainder T ≤ 0.137 * c + 3634 / 1000 := by
    unfold Task259.countRemainder
    have h1 : 0.137 * Real.log T ≤ 0.137 * (c + 2) :=
      mul_le_mul_of_nonneg_left hlogT (by norm_num)
    have h2 : 0.443 * Real.log (Real.log T) ≤ 0.443 * 4 :=
      mul_le_mul_of_nonneg_left hloglog (by norm_num)
    linarith
  linarith

/-- `X ^ (-1/2)` for the endpoint threshold `X = e^L / (e^u (1+delta))` with `L = n`. -/
private theorem endpointX_rpow_le_S1k {X L : ℝ} {n : ℕ} {δ u : ℝ}
    (hδ : 0 < δ) (hu : 0 < u) (hu1 : u ≤ 1 / 10000)
    (hLn : L = (n : ℝ)) (hX : X = Real.exp L / (Real.exp u * (1 + δ))) :
    X ^ (-(1 / 2) : ℝ) ≤
      (60653065975 / 10 ^ 11 : ℝ) ^ n * ((1 + u / 2 + u ^ 2) * (1 + δ / 2)) := by
  have hEu : (0 : ℝ) < Real.exp L := Real.exp_pos L
  have hA0 : (0 : ℝ) < Real.exp u * (1 + δ) := by positivity
  have hEq : X ^ (-(1 / 2) : ℝ) =
      Real.exp (-(L / 2)) * Real.exp (u / 2) * Real.sqrt (1 + δ) := by
    rw [hX, Real.div_rpow hEu.le hA0.le, Real.rpow_neg hEu.le, Real.rpow_neg hA0.le]
    have hE1 : (Real.exp L) ^ (1 / 2 : ℝ) = Real.exp (L / 2) := by
      rw [← Real.exp_mul]; congr 1; ring
    have hE2 : (Real.exp u) ^ (1 / 2 : ℝ) = Real.exp (u / 2) := by
      rw [← Real.exp_mul]; congr 1; ring
    have hA2 : (Real.exp u * (1 + δ)) ^ (1 / 2 : ℝ) =
        Real.exp (u / 2) * Real.sqrt (1 + δ) := by
      rw [Real.mul_rpow (Real.exp_pos u).le (by linarith), hE2, Real.sqrt_eq_rpow]
    rw [hE1, hA2]
    field_simp
    rw [← Real.exp_add]
    norm_num
  have hq : Real.exp (-(L / 2)) ≤ (60653065975 / 10 ^ 11 : ℝ) ^ n := by
    have h1 : Real.exp (-(L / 2)) = Real.exp (-(1 / 2) : ℝ) ^ n := by
      rw [show -(L / 2) = (n : ℝ) * -(1 / 2) by rw [hLn]; ring, Real.exp_nat_mul]
    rw [h1]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_half_le_S1k n
  have hu' : Real.exp (u / 2) ≤ 1 + u / 2 + u ^ 2 := exp_half_le_S1k hu hu1
  have hs' : Real.sqrt (1 + δ) ≤ 1 + δ / 2 := by
    rw [← Real.sqrt_sq (by linarith : (0:ℝ) ≤ 1 + δ / 2)]
    apply Real.sqrt_le_sqrt
    nlinarith [hδ]
  rw [hEq]
  have h3 : (0:ℝ) ≤ Real.exp (u / 2) := (Real.exp_pos _).le
  have h4 : (0:ℝ) ≤ Real.sqrt (1 + δ) := Real.sqrt_nonneg _
  have h5 : (0:ℝ) ≤ (60653065975 / 10 ^ 11 : ℝ) ^ n := by positivity
  have h6 : (0:ℝ) ≤ Real.exp (-(L / 2)) := (Real.exp_pos _).le
  calc Real.exp (-(L / 2)) * Real.exp (u / 2) * Real.sqrt (1 + δ)
      ≤ (60653065975 / 10 ^ 11 : ℝ) ^ n * Real.exp (u / 2) * Real.sqrt (1 + δ) := by
        gcongr
    _ ≤ (60653065975 / 10 ^ 11 : ℝ) ^ n * (1 + u / 2 + u ^ 2) * Real.sqrt (1 + δ) := by
        gcongr
    _ ≤ (60653065975 / 10 ^ 11 : ℝ) ^ n * (1 + u / 2 + u ^ 2) * (1 + δ / 2) := by
        gcongr
    _ = (60653065975 / 10 ^ 11 : ℝ) ^ n * ((1 + u / 2 + u ^ 2) * (1 + δ / 2)) := by ring

/-- `X ^ (-1/2)` for the even base `X = 4 10^18 / (e^u (1+delta))`. -/
private theorem endpointX_evenBase_rpow_le_S1k {X u δ : ℝ}
    (hδ : 0 < δ) (hu : 0 < u) (hu1 : u ≤ 1 / 10000)
    (hX : X = (4 * 10 ^ 18 : ℝ) / (Real.exp u * (1 + δ))) :
    X ^ (-(1 / 2) : ℝ) ≤
      (1 / 2000000000 : ℝ) * ((1 + u / 2 + u ^ 2) * (1 + δ / 2)) := by
  have hC : (0 : ℝ) < 4 * 10 ^ 18 := by norm_num
  have hA0 : (0 : ℝ) < Real.exp u * (1 + δ) := by positivity
  have hEq : X ^ (-(1 / 2) : ℝ) =
      (1 / 2000000000 : ℝ) * Real.exp (u / 2) * Real.sqrt (1 + δ) := by
    rw [hX, Real.div_rpow hC.le hA0.le, Real.rpow_neg hC.le, Real.rpow_neg hA0.le]
    have hC1 : (4 * 10 ^ 18 : ℝ) ^ (1 / 2 : ℝ) = 2000000000 := by
      rw [← Real.sqrt_eq_rpow, show (4 * 10 ^ 18 : ℝ) = (2000000000) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hE2 : (Real.exp u) ^ (1 / 2 : ℝ) = Real.exp (u / 2) := by
      rw [← Real.exp_mul]; congr 1; ring
    have hA2 : (Real.exp u * (1 + δ)) ^ (1 / 2 : ℝ) =
        Real.exp (u / 2) * Real.sqrt (1 + δ) := by
      rw [Real.mul_rpow (Real.exp_pos u).le (by linarith), hE2, Real.sqrt_eq_rpow]
    rw [hC1, hA2]
    field_simp
  have hu' : Real.exp (u / 2) ≤ 1 + u / 2 + u ^ 2 := exp_half_le_S1k hu hu1
  have hs' : Real.sqrt (1 + δ) ≤ 1 + δ / 2 := by
    rw [← Real.sqrt_sq (by linarith : (0:ℝ) ≤ 1 + δ / 2)]
    apply Real.sqrt_le_sqrt
    nlinarith [hδ]
  rw [hEq]
  have h3 : (0:ℝ) ≤ Real.exp (u / 2) := (Real.exp_pos _).le
  have h4 : (0:ℝ) ≤ Real.sqrt (1 + δ) := Real.sqrt_nonneg _
  have h5 : (0:ℝ) ≤ (1 / 2000000000 : ℝ) := by norm_num
  calc (1 / 2000000000 : ℝ) * Real.exp (u / 2) * Real.sqrt (1 + δ)
      ≤ (1 / 2000000000 : ℝ) * (1 + u / 2 + u ^ 2) * Real.sqrt (1 + δ) := by gcongr
    _ ≤ (1 / 2000000000 : ℝ) * (1 + u / 2 + u ^ 2) * (1 + δ / 2) := by gcongr
    _ = (1 / 2000000000 : ℝ) * ((1 + u / 2 + u ^ 2) * (1 + δ / 2)) := by ring

/-- The positive-ordinate part of a window carries at most `G * Xm * Cup`. -/
private theorem sigma1_pos_part_S1k {m : ℕ} {δ u X T1 G Xm Cup : ℝ}
    (hδ : 0 < δ) (hu : 0 < u) (hX : 0 ≤ X) (hT1 : 1132491 < T1)
    (hT1hi : T1 < 30610000000)
    (hG0 : 0 ≤ G) (hG : 2 * (1 + δ / 2) / (Real.exp (u / 2) + 1) ≤ G)
    (hXm0 : 0 ≤ Xm) (hXm : X ^ (-(1 / 2) : ℝ) ≤ Xm)
    (hCup0 : 0 ≤ Cup)
    (hCup : Task259.countMain (T1 + 1) + Task259.countRemainder (T1 + 1) - 2001052 ≤ Cup)
    (w : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
    (hwpos : ∀ ρ ∈ w, 0 < (ρ : ℂ).im)
    (hwlo : ∀ ρ ∈ w, 1132491 ≤ (ρ : ℂ).im) (hwH : ∀ ρ ∈ w, (ρ : ℂ).im ≤ T1) :
    ∑ ρ ∈ w, zeroSummand m δ u X ρ ≤ G * Xm * Cup := by
  have hc := zeroSummand_le_critical_S1k (m := m) hδ.le hu hX
  have hpt : ∀ ρ ∈ w, zeroSummand m δ u X ρ ≤
      G * ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * X ^ (-(1 / 2) : ℝ)) := by
    intro ρ hρ
    have hre : (ρ : ℂ).re = 1 / 2 := by
      apply verified_height_three_e12_S10
      rw [abs_of_pos (hwpos ρ hρ)]
      exact le_trans (le_trans (hwH ρ hρ) hT1hi.le) (by norm_num)
    exact (hc ρ hre).trans (mul_le_mul_of_nonneg_right hG (by positivity))
  have hsum_le : ∑ ρ ∈ w, zeroSummand m δ u X ρ ≤
      G * (∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)) * X ^ (-(1 / 2) : ℝ) := by
    calc ∑ ρ ∈ w, zeroSummand m δ u X ρ
        ≤ ∑ ρ ∈ w, G * ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * X ^ (-(1 / 2) : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = G * (∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)) *
            X ^ (-(1 / 2) : ℝ) := by
          simp only [mul_assoc]
          rw [Finset.sum_mul, Finset.mul_sum]
  have hcount := count_window_le_S1k hT1 w hwpos hwlo hwH
  have hS0 : (0 : ℝ) ≤ ∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) :=
    Finset.sum_nonneg (fun ρ _ => by positivity)
  calc ∑ ρ ∈ w, zeroSummand m δ u X ρ
      ≤ (G * (∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ))) *
          X ^ (-(1 / 2) : ℝ) := hsum_le
    _ ≤ (G * Cup) * X ^ (-(1 / 2) : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left (le_trans hcount hCup) hG0
    _ ≤ (G * Cup) * Xm :=
        mul_le_mul_of_nonneg_left hXm (mul_nonneg hG0 hCup0)
    _ = G * Xm * Cup := by ring

/-- Both signs of a Lemma 2.6 `Sigma1` window carry at most `G * Xm * (2 Cup)`. -/
private theorem sigma1_window_S1k {m : ℕ} {δ u X T1 G Xm Cup : ℝ}
    (hδ : 0 < δ) (hu : 0 < u) (hX : 0 ≤ X) (hT1 : 1132491 < T1)
    (hT1hi : T1 < 30610000000)
    (hG0 : 0 ≤ G) (hG : 2 * (1 + δ / 2) / (Real.exp (u / 2) + 1) ≤ G)
    (hXm0 : 0 ≤ Xm) (hXm : X ^ (-(1 / 2) : ℝ) ≤ Xm)
    (hCup0 : 0 ≤ Cup)
    (hCup : Task259.countMain (T1 + 1) + Task259.countRemainder (T1 + 1) - 2001052 ≤ Cup)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
        ¬ |(ρ : ℂ).im| ≤ 1132491 ∧ |(ρ : ℂ).im| ≤ T1),
        zeroSummand m δ u X ρ ≤ G * Xm * (2 * Cup) := by
  classical
  have key : ∀ t : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1},
      (∀ ρ ∈ t, ¬ |(ρ : ℂ).im| ≤ 1132491 ∧ |(ρ : ℂ).im| ≤ T1) →
      ∑ ρ ∈ t, zeroSummand m δ u X ρ ≤ G * Xm * (2 * Cup) := by
    intro t ht
    rw [← Finset.sum_filter_add_sum_filter_not t (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => 0 < (ρ : ℂ).im)]
    have hpos : ∑ ρ ∈ t.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => 0 < (ρ : ℂ).im), zeroSummand m δ u X ρ ≤
        G * Xm * Cup := by
      apply sigma1_pos_part_S1k hδ hu hX hT1 hT1hi hG0 hG hXm0 hXm hCup0 hCup
      · intro ρ hρ
        exact (Finset.mem_filter.mp hρ).2
      · intro ρ hρ
        have h1 : ρ ∈ t := (Finset.mem_filter.mp hρ).1
        have h2 := (ht ρ h1).1
        rw [abs_of_pos (Finset.mem_filter.mp hρ).2] at h2
        linarith
      · intro ρ hρ
        have h1 : ρ ∈ t := (Finset.mem_filter.mp hρ).1
        have h2 := (ht ρ h1).2
        rw [abs_of_pos (Finset.mem_filter.mp hρ).2] at h2
        exact h2
    have hneg : ∑ ρ ∈ t.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => ¬ 0 < (ρ : ℂ).im), zeroSummand m δ u X ρ ≤
        G * Xm * Cup := by
      have himg : ∑ ρ ∈ t.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => ¬ 0 < (ρ : ℂ).im), zeroSummand m δ u X ρ
          = ∑ ρ ∈ (t.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => ¬ 0 < (ρ : ℂ).im)).image stripZeroConjS1k,
              zeroSummand m δ u X ρ := by
        rw [Finset.sum_image (f := fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
          zeroSummand m δ u X ρ) (g := stripZeroConjS1k) stripZeroConjS1k_injective.injOn]
        exact Finset.sum_congr rfl (fun ρ _ => (zeroSummand_conj_S1k hδ.le ρ).symm)
      rw [himg]
      apply sigma1_pos_part_S1k hδ hu hX hT1 hT1hi hG0 hG hXm0 hXm hCup0 hCup
      · intro x hx
        obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hx
        have h3 : (ρ : ℂ).im ≤ 0 := le_of_not_gt (Finset.mem_filter.mp hρ).2
        have h6 := (ht ρ (Finset.mem_filter.mp hρ).1).1
        rw [abs_of_nonpos h3] at h6
        simp only [stripZeroConjS1k, Complex.conj_im]
        linarith
      · intro x hx
        obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hx
        have h3 : (ρ : ℂ).im ≤ 0 := le_of_not_gt (Finset.mem_filter.mp hρ).2
        have h6 := (ht ρ (Finset.mem_filter.mp hρ).1).1
        rw [abs_of_nonpos h3] at h6
        simp only [stripZeroConjS1k, Complex.conj_im]
        linarith
      · intro x hx
        obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hx
        have h3 : (ρ : ℂ).im ≤ 0 := le_of_not_gt (Finset.mem_filter.mp hρ).2
        have h6 := (ht ρ (Finset.mem_filter.mp hρ).1).2
        rw [abs_of_nonpos h3] at h6
        simp only [stripZeroConjS1k, Complex.conj_im]
        linarith
    linarith
  exact key _ (fun ρ hρ => (Finset.mem_filter.mp hρ).2)



/-- A rational certificate `exp c ≥ base^k (partial sum - tail)` gives `log (T/2pi) ≤ c`. -/
private theorem log_ratio_le_S1k {T : ℝ} (hT : 0 < T) {k : ℕ} {f c : ℝ}
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hc : c = (k : ℝ) + f)
    (hcert : T / (2 * 3.14159265358979323846) ≤ (2.7182818283 : ℝ) ^ k *
      ((∑ m ∈ Finset.range 14, f ^ m / (m.factorial : ℝ)) -
        f ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * (14 : ℝ))))) :
    Real.log (T / (2 * π)) ≤ c := by
  have hpi := pi_gt_S1k
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have h2pil : (0 : ℝ) < 2 * 3.14159265358979323846 := by norm_num
  have hstep : T / (2 * π) ≤ T / (2 * 3.14159265358979323846) :=
    div_le_div_of_nonneg_left hT.le h2pil (by linarith)
  have hb := Real.exp_bound (x := f) (by rw [abs_of_nonneg hf0]; exact hf1) (n := 14)
    (by norm_num)
  have hlow := (abs_le.mp hb).1
  rw [abs_of_nonneg hf0] at hlow
  have herr1 : f ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * (14 : ℝ))) ≤ 1 := by
    have h1 : f ^ 14 ≤ 1 := pow_le_one₀ hf0 hf1
    have h2 : (↑(Nat.succ 14) / (↑(Nat.factorial 14) * ↑(14:ℕ)) : ℝ) ≤ 1 := by
      norm_num [Nat.factorial]
    nlinarith [h1, h2, pow_nonneg hf0 14]
  have hsum1 : (1 : ℝ) ≤ ∑ m ∈ Finset.range 14, f ^ m / (m.factorial : ℝ) := by
    have h := Finset.single_le_sum (f := fun m => f ^ m / (m.factorial : ℝ))
      (s := Finset.range 14) (fun m _ => by positivity) (a := 0) (Finset.mem_range.mpr (by norm_num))
    simpa using h
  have hPf : (0 : ℝ) ≤ (∑ m ∈ Finset.range 14, f ^ m / (m.factorial : ℝ)) -
      f ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * (14 : ℝ))) := by
    linarith
  have hek : (2.7182818283 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k
  have hmul : (2.7182818283 : ℝ) ^ k *
      ((∑ m ∈ Finset.range 14, f ^ m / (m.factorial : ℝ)) -
        f ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * (14 : ℝ)))) ≤
      Real.exp (k : ℝ) * Real.exp f := by
    apply mul_le_mul hek ?_ hPf (Real.exp_pos _).le
    linarith [hlow]
  have hexp : Real.exp (k : ℝ) * Real.exp f = Real.exp c := by
    rw [hc, Real.exp_add]
  rw [Real.log_le_iff_le_exp (by positivity)]
  calc T / (2 * π) ≤ T / (2 * 3.14159265358979323846) := hstep
    _ ≤ _ := hcert
    _ ≤ Real.exp (k : ℝ) * Real.exp f := hmul
    _ = Real.exp c := hexp


/-- `rowEndpointX` at a printed row with nonzero log index. -/
private lemma rowEndpointX_eq_exp_S1k {L m dU T sig aU gap : ℕ} (hL : L ≠ 0) :
    rowEndpointX ⟨L, m, dU, T, sig, aU, gap⟩ =
      Real.exp (L : ℝ) /
        (Real.exp ((dU / 10 ^ 12 / m : ℚ) : ℝ) * (1 + ((dU / 10 ^ 12 : ℚ) : ℝ))) := by
  unfold rowEndpointX PrintedRow.threshold PrintedRow.uQ PrintedRow.deltaQ
  simp only [if_neg (by simpa using hL)]

/-- `rowEndpointX` at the special threshold row. -/
private lemma rowEndpointX_eq_evenBase_S1k {m dU T sig aU gap : ℕ} :
    rowEndpointX ⟨0, m, dU, T, sig, aU, gap⟩ =
      (4 * 10 ^ 18 : ℝ) /
        (Real.exp ((dU / 10 ^ 12 / m : ℚ) : ℝ) * (1 + ((dU / 10 ^ 12 : ℚ) : ℝ))) := by
  unfold rowEndpointX PrintedRow.threshold PrintedRow.uQ PrintedRow.deltaQ
  norm_num [evenBase]


/-- Display 2.52 on the critical line: a zero summand is at most its order times `1 + δ / 2`
times `X ^ (-1/2)`. -/
private theorem zeroSummand_half_le_S1k {m : ℕ} {δ u X : ℝ} (hδ : 0 < δ) (hu : 0 < u)
    (hX : 0 < X)
    (ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) (hre : (ρ : ℂ).re = 1 / 2) :
    zeroSummand m δ u X ρ ≤
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * (1 + δ / 2) * X ^ (-(1 / 2) : ℝ) := by
  have hhalf := smoothingG_norm_half m hδ.le hu (s := (ρ : ℂ)) hre
  have he1 : (1 : ℝ) ≤ Real.exp (u / 2) := Real.one_le_exp (by positivity)
  have hCf : 2 * (1 + δ / 2) / (Real.exp (u / 2) + 1) ≤ 1 + δ / 2 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < Real.exp (u / 2) + 1)]
    nlinarith [he1, hδ]
  have hXp : 0 ≤ X ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hX.le _
  have hm : 0 ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := by positivity
  have hE : ((ρ : ℂ).re - 1 : ℝ) = -(1 / 2) := by rw [hre]; norm_num
  unfold zeroSummand
  rw [hE]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hhalf.trans hCf) hm) hXp

/-- `X ^ (-1/2)` is at most `1 / sq` when `sq ^ 2 ≤ X`. -/
private theorem rpow_neg_half_le_inv_S1k {X sq : ℝ} (hX : 0 < X) (hsq : 0 < sq)
    (hsqX : sq ^ 2 ≤ X) : X ^ (-(1 / 2) : ℝ) ≤ 1 / sq := by
  have hsqle : sq ≤ Real.sqrt X := by
    rw [← Real.sqrt_sq hsq.le]
    exact Real.sqrt_le_sqrt hsqX
  have hy : X ^ (-(1 / 2) : ℝ) = (Real.sqrt X)⁻¹ := by
    rw [Real.rpow_neg hX.le (1 / 2), Real.sqrt_eq_rpow]
  rw [hy, one_div]
  exact inv_anti₀ hsq hsqle

/-- `e` from below at the nine-digit bound of Mathlib, as a power. -/
private theorem exp_lower_S1k (L : ℕ) :
    (27182818283 / 10 ^ 10 : ℝ) ^ L ≤ Real.exp (L : ℝ) := by
  have h1 : (27182818283 / 10 ^ 10 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  calc (27182818283 / 10 ^ 10 : ℝ) ^ L ≤ Real.exp 1 ^ L :=
        pow_le_pow_left₀ (by norm_num) h1 L
    _ = Real.exp (L : ℝ) := by
        rw [← Real.exp_nat_mul]
        norm_num

/-- `1 + 2u` bounds `exp u` on the range of the rows. -/
private theorem exp_le_one_add_two_mul_S1k {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + 2 * u := by
  have h := Real.exp_bound_div_one_sub_of_interval hu0 (by linarith : u < 1)
  have hpos : (0 : ℝ) < 1 - u := by linarith
  have h2 : 1 / (1 - u) ≤ 1 + 2 * u := by
    rw [div_le_iff₀ hpos]
    nlinarith
  linarith

/-- The squared rational certificate against the row endpoint. -/
private theorem sq_sq_le_rowEndpoint_S1k {L : ℕ} {δ u X sq : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2)
    (hδ0 : 0 ≤ δ) (hX : X = Real.exp (L : ℝ) / (Real.exp u * (1 + δ)))
    (hrat : sq ^ 2 * (1 + 2 * u) * (1 + δ) ≤ (27182818283 / 10 ^ 10 : ℝ) ^ L) :
    sq ^ 2 ≤ X := by
  have hq := exp_le_one_add_two_mul_S1k hu0 hu1
  have hden : (0 : ℝ) < Real.exp u * (1 + δ) := by positivity
  have hsq0 : (0 : ℝ) ≤ sq ^ 2 := by positivity
  have h1 : sq ^ 2 * (Real.exp u * (1 + δ)) ≤ sq ^ 2 * ((1 + 2 * u) * (1 + δ)) := by
    apply mul_le_mul_of_nonneg_left _ hsq0
    nlinarith [hq, hδ0]
  rw [hX, le_div_iff₀ hden]
  calc sq ^ 2 * (Real.exp u * (1 + δ)) ≤ sq ^ 2 * ((1 + 2 * u) * (1 + δ)) := h1
    _ = sq ^ 2 * (1 + 2 * u) * (1 + δ) := by ring
    _ ≤ (27182818283 / 10 ^ 10 : ℝ) ^ L := hrat
    _ ≤ Real.exp (L : ℝ) := exp_lower_S1k L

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

/-- No zero of `ζ` in the open critical strip has ordinate zero: the verified height sends it to
`s = 1/2`, where `ζ` does not vanish. -/
private theorem no_zero_im_zero_S1k
    (ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) (him : (ρ : ℂ).im = 0) : False := by
  have hre : (ρ : ℂ).re = 1 / 2 := verified_height_three_e12_S10 ρ (by rw [him]; norm_num)
  have hval : (ρ : ℂ) = (((1 : ℝ) / 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simpa using hre
    · simpa using him
  have h0 : riemannZeta (((1 : ℝ) / 2 : ℝ) : ℂ) = 0 := by
    rw [← hval]
    exact ρ.2.1
  exact zeta_half_ne_zero_S1k h0

/-- The positive-ordinate part of the `Sigma0` window: the analytic orders of the strip zeros with
`0 < Im` and `Im ≤ T0 = 1132491` sum to at most `N0 = 2001052`, Theorem 2.4 part b, display (2.29),
with the verified height supplying the critical line. -/
private theorem count_low_strip_le_S1k
    (w : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
    (hwpos : ∀ ρ ∈ w, 0 < (ρ : ℂ).im) (hwH : ∀ ρ ∈ w, (ρ : ℂ).im ≤ 1132491) :
    ∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) ≤ 2001052 := by
  classical
  set f : ℂ → ℝ := fun z => if z.re = 1 / 2 ∧ z.im ≤ 1132491 then 1 else 0 with hf
  have hsumm : Summable (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
      if 0 < (ρ : ℂ).im then (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * f ρ else 0) := by
    refine Task259.summable_bounded_positive_zero_family 1132491 f ?_
    intro ρ hρ
    have hnot : ¬ ((ρ : ℂ).re = 1 / 2 ∧ (ρ : ℂ).im ≤ 1132491) := by
      intro h
      exact absurd h.2 (not_le.mpr hρ)
    show (if (ρ : ℂ).re = 1 / 2 ∧ (ρ : ℂ).im ≤ 1132491 then (1 : ℝ) else 0) = 0
    rw [if_neg hnot]
  have hstep : ∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) ≤
      ∑' ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1},
        (if 0 < (ρ : ℂ).im then
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * f ρ else 0) := by
    have h1 : ∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) =
        ∑ ρ ∈ w, (if 0 < (ρ : ℂ).im then
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * f ρ else 0) := by
      apply Finset.sum_congr rfl
      intro ρ hρ
      have hre : (ρ : ℂ).re = 1 / 2 :=
        verified_height_three_e12_S10 ρ (by
          rw [abs_of_pos (hwpos ρ hρ)]
          exact le_trans (hwH ρ hρ) (by norm_num))
      have hidx : (if (ρ : ℂ).re = 1 / 2 ∧ (ρ : ℂ).im ≤ 1132491 then (1 : ℝ) else 0) = 1 := by
        rw [if_pos (And.intro hre (hwH ρ hρ))]
      show (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) =
        (if 0 < (ρ : ℂ).im then (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * f ρ else 0)
      rw [if_pos (hwpos ρ hρ)]
      show (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) =
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
          (if (ρ : ℂ).re = 1 / 2 ∧ (ρ : ℂ).im ≤ 1132491 then (1 : ℝ) else 0)
      rw [hidx, mul_one]
    rw [h1]
    exact hsumm.sum_le_tsum w (fun ρ _ => by
      split_ifs with hp
      · refine mul_nonneg (by positivity) ?_
        show (0 : ℝ) ≤ (if (ρ : ℂ).re = 1 / 2 ∧ (ρ : ℂ).im ≤ 1132491 then (1 : ℝ) else 0)
        split_ifs <;> norm_num
      · exact le_refl 0)
  refine hstep.trans ?_
  have hlow := (Task259.published_low_zero_data).1
  simpa only [Task259.positiveZeroSum, hf] using hlow

/-- A finite set of strip zeros with absolute ordinate at most `T0` carries at most `2 N0` units
of analytic order: at most `N0` on each side of the real axis, with no zero on the axis. -/
private theorem count_low_both_signs_le_S1k
    (w : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
    (hw : ∀ ρ ∈ w, |(ρ : ℂ).im| ≤ 1132491) :
    ∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) ≤ 2 * 2001052 := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not w
    (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => 0 < (ρ : ℂ).im)]
  have hpos : ∑ ρ ∈ w.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
      0 < (ρ : ℂ).im), (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) ≤ 2001052 := by
    apply count_low_strip_le_S1k
    · intro ρ hρ
      exact (Finset.mem_filter.mp hρ).2
    · intro ρ hρ
      have h1 := hw ρ (Finset.mem_filter.mp hρ).1
      rw [abs_le] at h1
      exact h1.2
  have hneg : ∑ ρ ∈ w.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
      ¬ 0 < (ρ : ℂ).im), (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) ≤ 2001052 := by
    have himg : ∑ ρ ∈ w.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
        ¬ 0 < (ρ : ℂ).im), (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) =
        ∑ ρ ∈ (w.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
          ¬ 0 < (ρ : ℂ).im)).image stripZeroConjS1k,
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := by
      rw [Finset.sum_image (g := stripZeroConjS1k) stripZeroConjS1k_injective.injOn]
      apply Finset.sum_congr rfl
      intro ρ _
      have hne : (ρ : ℂ) ≠ 1 := by
        intro h
        have h2 := ρ.2.2.2
        rw [h] at h2
        norm_num at h2
      simp only [stripZeroConjS1k]
      rw [analyticOrderNatAt_zeta_conj_S1k hne]
    rw [himg]
    apply count_low_strip_le_S1k
    · intro x hx
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hx
      have h3 := (Finset.mem_filter.mp hρ).2
      have h5 : (ρ : ℂ).im ≠ 0 := fun h => no_zero_im_zero_S1k ρ h
      have h6 : (ρ : ℂ).im < 0 := lt_of_le_of_ne (le_of_not_gt h3) h5
      simp only [stripZeroConjS1k, Complex.conj_im]
      linarith
    · intro x hx
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hx
      have h4 := hw ρ (Finset.mem_filter.mp hρ).1
      rw [abs_le] at h4
      simp only [stripZeroConjS1k, Complex.conj_im]
      linarith [h4.1]
  linarith

/-- Both signs of a Lemma 2.6 `Sigma0` window carry at most `G * Xm * (2 N0)`: every zero with
absolute ordinate at most `T0` lies on the critical line by the verified height, and the analytic
orders on each side of the real axis sum to at most `N0`. -/
private theorem sigma0_window_S1k {m : ℕ} {δ u X G Xm : ℝ}
    (hδ : 0 < δ) (hu : 0 < u) (hX : 0 < X)
    (hG0 : 0 ≤ G) (hG : 1 + δ / 2 ≤ G)
    (hXm0 : 0 ≤ Xm) (hXm : X ^ (-(1 / 2) : ℝ) ≤ Xm)
    (w : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
    (hw : ∀ ρ ∈ w, |(ρ : ℂ).im| ≤ 1132491) :
    ∑ ρ ∈ w, zeroSummand m δ u X ρ ≤ G * Xm * (2 * 2001052) := by
  have hpt : ∀ ρ ∈ w, zeroSummand m δ u X ρ ≤
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * (1 + δ / 2) * X ^ (-(1 / 2) : ℝ) := by
    intro ρ hρ
    have hre : (ρ : ℂ).re = 1 / 2 :=
      verified_height_three_e12_S10 ρ (le_trans (hw ρ hρ) (by norm_num))
    exact zeroSummand_half_le_S1k hδ hu hX ρ hre
  have hstep : ∑ ρ ∈ w, zeroSummand m δ u X ρ ≤
      (1 + δ / 2) * (∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)) *
        X ^ (-(1 / 2) : ℝ) := by
    have h1 : ∑ ρ ∈ w, zeroSummand m δ u X ρ ≤
        ∑ ρ ∈ w, ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * (1 + δ / 2) *
          X ^ (-(1 / 2) : ℝ)) :=
      Finset.sum_le_sum hpt
    have h2 : ∑ ρ ∈ w, ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * (1 + δ / 2) *
          X ^ (-(1 / 2) : ℝ)) =
        (∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)) * (1 + δ / 2) *
          X ^ (-(1 / 2) : ℝ) := by
      rw [Finset.sum_mul, Finset.sum_mul]
    rw [h2] at h1
    refine h1.trans_eq ?_
    ring
  have hcount := count_low_both_signs_le_S1k w hw
  have hG1 : (0 : ℝ) ≤ 1 + δ / 2 := by linarith
  calc ∑ ρ ∈ w, zeroSummand m δ u X ρ
      ≤ (1 + δ / 2) * (∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)) *
          X ^ (-(1 / 2) : ℝ) := hstep
    _ ≤ (1 + δ / 2) * (2 * 2001052) * X ^ (-(1 / 2) : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hX.le _)
        exact mul_le_mul_of_nonneg_left hcount hG1
    _ ≤ (1 + δ / 2) * (2 * 2001052) * Xm := by
        refine mul_le_mul_of_nonneg_left hXm ?_
        positivity
    _ ≤ G * (2 * 2001052) * Xm := by
        refine mul_le_mul_of_nonneg_right ?_ hXm0
        exact mul_le_mul_of_nonneg_right hG (by norm_num)
    _ = G * Xm * (2 * 2001052) := by ring

/-- The squared rational certificate against the row endpoint at the even base. -/
private theorem sq_sq_le_rowEndpoint_evenBase_S1k {δ u X sq : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2)
    (hδ0 : 0 ≤ δ) (hX : X = (4 * 10 ^ 18 : ℝ) / (Real.exp u * (1 + δ)))
    (hrat : sq ^ 2 * (1 + 2 * u) * (1 + δ) ≤ 4 * 10 ^ 18) :
    sq ^ 2 ≤ X := by
  have hq := exp_le_one_add_two_mul_S1k hu0 hu1
  have hden : (0 : ℝ) < Real.exp u * (1 + δ) :=
    mul_pos (Real.exp_pos u) (by linarith)
  have hsq0 : (0 : ℝ) ≤ sq ^ 2 := by positivity
  have h1 : sq ^ 2 * (Real.exp u * (1 + δ)) ≤ sq ^ 2 * ((1 + 2 * u) * (1 + δ)) := by
    apply mul_le_mul_of_nonneg_left _ hsq0
    nlinarith [hq, hδ0]
  rw [hX, le_div_iff₀ hden]
  calc sq ^ 2 * (Real.exp u * (1 + δ)) ≤ sq ^ 2 * ((1 + 2 * u) * (1 + δ)) := h1
    _ = sq ^ 2 * (1 + 2 * u) * (1 + δ) := by ring
    _ ≤ 4 * 10 ^ 18 := hrat

/-- LEAF: page 8 Lemma 2.6, displays 2.50 and 2.51, Sigma0: the zeros with absolute ordinate at
most T0 = 1132491, all on the critical line, contribute at most B0 X^(-1/2) with B0 = S02 from
N0 = 2001052 and the sum S0 = 11.637732363 of Theorem 3.2 part b, using display 2.25. Rows of log
index at most 57 of Table 2 on page 13. Class HARD. -/
theorem envelope_sigma0_low_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 1132491),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ envelopeB0BudgetS1k r.logIndex := by
  classical
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- log index 0
    have hB : envelopeB0BudgetS1k 0 = 0.002002 := by norm_num [envelopeB0BudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((35800 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((35800 / 10 ^ 12 / 5 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((35800 / 10 ^ 12 / 5 : ℚ) : ℝ) := hu.le
    have hu2 : ((35800 / 10 ^ 12 / 5 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((35800 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (1999999949880001 / 10 ^ 6 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩ =
        (4 * 10 ^ 18 : ℝ) / (Real.exp ((35800 / 10 ^ 12 / 5 : ℚ) : ℝ) * (1 + ((35800 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_evenBase_S1k
    have hXpos : (0 : ℝ) < rowEndpointX ⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩ := by
      rw [hXeq]
      refine div_pos (by norm_num : (0 : ℝ) < 4 * 10 ^ 18) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (1999999949880001 / 10 ^ 6 : ℝ) ^ 2 ≤ rowEndpointX ⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩ := by
      refine sq_sq_le_rowEndpoint_evenBase_S1k (X := rowEndpointX ⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩)
        (δ := ((35800 / 10 ^ 12 : ℚ) : ℝ)) (u := ((35800 / 10 ^ 12 / 5 : ℚ) : ℝ))
        (sq := (1999999949880001 / 10 ^ 6 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 5) (δ := ((35800 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((35800 / 10 ^ 12 / 5 : ℚ) : ℝ)) (X := rowEndpointX ⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩)
      (G := 1 + ((35800 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (1999999949880001 / 10 ^ 6 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 43
    have hB : envelopeB0BudgetS1k 43 = 0.001841 := by norm_num [envelopeB0BudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((33490 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((33490 / 10 ^ 12 / 5 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((33490 / 10 ^ 12 / 5 : ℚ) : ℝ) := hu.le
    have hu2 : ((33490 / 10 ^ 12 / 5 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((33490 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (2174359499867735 / 10 ^ 6 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨43, 5, 33490, 291316980, 92, 2147, 38753947⟩ =
        Real.exp (43 : ℝ) / (Real.exp ((33490 / 10 ^ 12 / 5 : ℚ) : ℝ) * (1 + ((33490 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 43) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨43, 5, 33490, 291316980, 92, 2147, 38753947⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (2174359499867735 / 10 ^ 6 : ℝ) ^ 2 ≤ rowEndpointX ⟨43, 5, 33490, 291316980, 92, 2147, 38753947⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 43) (X := rowEndpointX ⟨43, 5, 33490, 291316980, 92, 2147, 38753947⟩)
        (δ := ((33490 / 10 ^ 12 : ℚ) : ℝ)) (u := ((33490 / 10 ^ 12 / 5 : ℚ) : ℝ))
        (sq := (2174359499867735 / 10 ^ 6 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 5) (δ := ((33490 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((33490 / 10 ^ 12 / 5 : ℚ) : ℝ)) (X := rowEndpointX ⟨43, 5, 33490, 291316980, 92, 2147, 38753947⟩)
      (G := 1 + ((33490 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (2174359499867735 / 10 ^ 6 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 44
    have hB : envelopeB0BudgetS1k 44 = 0.001117 := by norm_num [envelopeB0BudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((23300 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((23300 / 10 ^ 12 / 6 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((23300 / 10 ^ 12 / 6 : ℚ) : ℝ) := hu.le
    have hu2 : ((23300 / 10 ^ 12 / 6 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((23300 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (3584912785831416 / 10 ^ 6 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨44, 6, 23300, 488509984, 92, 2324, 61162616⟩ =
        Real.exp (44 : ℝ) / (Real.exp ((23300 / 10 ^ 12 / 6 : ℚ) : ℝ) * (1 + ((23300 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 44) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨44, 6, 23300, 488509984, 92, 2324, 61162616⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (3584912785831416 / 10 ^ 6 : ℝ) ^ 2 ≤ rowEndpointX ⟨44, 6, 23300, 488509984, 92, 2324, 61162616⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 44) (X := rowEndpointX ⟨44, 6, 23300, 488509984, 92, 2324, 61162616⟩)
        (δ := ((23300 / 10 ^ 12 : ℚ) : ℝ)) (u := ((23300 / 10 ^ 12 / 6 : ℚ) : ℝ))
        (sq := (3584912785831416 / 10 ^ 6 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 6) (δ := ((23300 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((23300 / 10 ^ 12 / 6 : ℚ) : ℝ)) (X := rowEndpointX ⟨44, 6, 23300, 488509984, 92, 2324, 61162616⟩)
      (G := 1 + ((23300 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (3584912785831416 / 10 ^ 6 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 45
    have hB : envelopeB0BudgetS1k 45 = 0.000678 := by norm_num [envelopeB0BudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((16280 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((16280 / 10 ^ 12 / 7 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((16280 / 10 ^ 12 / 7 : ℚ) : ℝ) := hu.le
    have hu2 : ((16280 / 10 ^ 12 / 7 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((16280 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (5910521993384471 / 10 ^ 6 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨45, 7, 16280, 797398875, 92, 2494, 95381241⟩ =
        Real.exp (45 : ℝ) / (Real.exp ((16280 / 10 ^ 12 / 7 : ℚ) : ℝ) * (1 + ((16280 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 45) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨45, 7, 16280, 797398875, 92, 2494, 95381241⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (5910521993384471 / 10 ^ 6 : ℝ) ^ 2 ≤ rowEndpointX ⟨45, 7, 16280, 797398875, 92, 2494, 95381241⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 45) (X := rowEndpointX ⟨45, 7, 16280, 797398875, 92, 2494, 95381241⟩)
        (δ := ((16280 / 10 ^ 12 : ℚ) : ℝ)) (u := ((16280 / 10 ^ 12 / 7 : ℚ) : ℝ))
        (sq := (5910521993384471 / 10 ^ 6 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 7) (δ := ((16280 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((16280 / 10 ^ 12 / 7 : ℚ) : ℝ)) (X := rowEndpointX ⟨45, 7, 16280, 797398875, 92, 2494, 95381241⟩)
      (G := 1 + ((16280 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (5910521993384471 / 10 ^ 6 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 46
    have hB : envelopeB0BudgetS1k 46 = 0.000411 := by norm_num [envelopeB0BudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((11340 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((11340 / 10 ^ 12 / 8 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((11340 / 10 ^ 12 / 8 : ℚ) : ℝ) := hu.le
    have hu2 : ((11340 / 10 ^ 12 / 8 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((11340 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (9744803364068852 / 10 ^ 6 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨46, 8, 11340, 1284120197, 92, 2651, 148306019⟩ =
        Real.exp (46 : ℝ) / (Real.exp ((11340 / 10 ^ 12 / 8 : ℚ) : ℝ) * (1 + ((11340 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 46) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨46, 8, 11340, 1284120197, 92, 2651, 148306019⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (9744803364068852 / 10 ^ 6 : ℝ) ^ 2 ≤ rowEndpointX ⟨46, 8, 11340, 1284120197, 92, 2651, 148306019⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 46) (X := rowEndpointX ⟨46, 8, 11340, 1284120197, 92, 2651, 148306019⟩)
        (δ := ((11340 / 10 ^ 12 : ℚ) : ℝ)) (u := ((11340 / 10 ^ 12 / 8 : ℚ) : ℝ))
        (sq := (9744803364068852 / 10 ^ 6 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 8) (δ := ((11340 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((11340 / 10 ^ 12 / 8 : ℚ) : ℝ)) (X := rowEndpointX ⟨46, 8, 11340, 1284120197, 92, 2651, 148306019⟩)
      (G := 1 + ((11340 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (9744803364068852 / 10 ^ 6 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 47
    have hB : envelopeB0BudgetS1k 47 = 0.000250 := by norm_num [envelopeB0BudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((8080 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((8080 / 10 ^ 12 / 9 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((8080 / 10 ^ 12 / 9 : ℚ) : ℝ) := hu.le
    have hu2 : ((8080 / 10 ^ 12 / 9 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((8080 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (16066464619198897 / 10 ^ 6 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨47, 9, 8080, 1996029891, 92, 2836, 227619375⟩ =
        Real.exp (47 : ℝ) / (Real.exp ((8080 / 10 ^ 12 / 9 : ℚ) : ℝ) * (1 + ((8080 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 47) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨47, 9, 8080, 1996029891, 92, 2836, 227619375⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (16066464619198897 / 10 ^ 6 : ℝ) ^ 2 ≤ rowEndpointX ⟨47, 9, 8080, 1996029891, 92, 2836, 227619375⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 47) (X := rowEndpointX ⟨47, 9, 8080, 1996029891, 92, 2836, 227619375⟩)
        (δ := ((8080 / 10 ^ 12 : ℚ) : ℝ)) (u := ((8080 / 10 ^ 12 / 9 : ℚ) : ℝ))
        (sq := (16066464619198897 / 10 ^ 6 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 9) (δ := ((8080 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((8080 / 10 ^ 12 / 9 : ℚ) : ℝ)) (X := rowEndpointX ⟨47, 9, 8080, 1996029891, 92, 2836, 227619375⟩)
      (G := 1 + ((8080 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (16066464619198897 / 10 ^ 6 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 48
    have hB : envelopeB0BudgetS1k 48 = 0.000152 := by norm_num [envelopeB0BudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((6000 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((6000 / 10 ^ 12 / 11 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((6000 / 10 ^ 12 / 11 : ℚ) : ℝ) := hu.le
    have hu2 : ((6000 / 10 ^ 12 / 11 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((6000 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (26489121998730745 / 10 ^ 6 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨48, 11, 6000, 3204848430, 93, 3050, 346582570⟩ =
        Real.exp (48 : ℝ) / (Real.exp ((6000 / 10 ^ 12 / 11 : ℚ) : ℝ) * (1 + ((6000 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 48) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨48, 11, 6000, 3204848430, 93, 3050, 346582570⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (26489121998730745 / 10 ^ 6 : ℝ) ^ 2 ≤ rowEndpointX ⟨48, 11, 6000, 3204848430, 93, 3050, 346582570⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 48) (X := rowEndpointX ⟨48, 11, 6000, 3204848430, 93, 3050, 346582570⟩)
        (δ := ((6000 / 10 ^ 12 : ℚ) : ℝ)) (u := ((6000 / 10 ^ 12 / 11 : ℚ) : ℝ))
        (sq := (26489121998730745 / 10 ^ 6 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 11) (δ := ((6000 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((6000 / 10 ^ 12 / 11 : ℚ) : ℝ)) (X := rowEndpointX ⟨48, 11, 6000, 3204848430, 93, 3050, 346582570⟩)
      (G := 1 + ((6000 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (26489121998730745 / 10 ^ 6 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 49
    have hB : envelopeB0BudgetS1k 49 = 0.000092 := by norm_num [envelopeB0BudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((4682 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4682 / 10 ^ 12 / 15 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((4682 / 10 ^ 12 / 15 : ℚ) : ℝ) := hu.le
    have hu2 : ((4682 / 10 ^ 12 / 15 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((4682 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (43673178919170928 / 10 ^ 6 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨49, 15, 4682, 5415123831, 93, 3275, 518958776⟩ =
        Real.exp (49 : ℝ) / (Real.exp ((4682 / 10 ^ 12 / 15 : ℚ) : ℝ) * (1 + ((4682 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 49) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨49, 15, 4682, 5415123831, 93, 3275, 518958776⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (43673178919170928 / 10 ^ 6 : ℝ) ^ 2 ≤ rowEndpointX ⟨49, 15, 4682, 5415123831, 93, 3275, 518958776⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 49) (X := rowEndpointX ⟨49, 15, 4682, 5415123831, 93, 3275, 518958776⟩)
        (δ := ((4682 / 10 ^ 12 : ℚ) : ℝ)) (u := ((4682 / 10 ^ 12 / 15 : ℚ) : ℝ))
        (sq := (43673178919170928 / 10 ^ 6 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 15) (δ := ((4682 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((4682 / 10 ^ 12 / 15 : ℚ) : ℝ)) (X := rowEndpointX ⟨49, 15, 4682, 5415123831, 93, 3275, 518958776⟩)
      (G := 1 + ((4682 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (43673178919170928 / 10 ^ 6 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 50
    have hB : envelopeB0BudgetS1k 50 = 0.000056 := by norm_num [envelopeB0BudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((3889 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((3889 / 10 ^ 12 / 20 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((3889 / 10 ^ 12 / 20 : ℚ) : ℝ) := hu.le
    have hu2 : ((3889 / 10 ^ 12 / 20 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((3889 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (72004899078046777 / 10 ^ 6 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨50, 20, 3889, 8466793105, 93, 3543, 753575355⟩ =
        Real.exp (50 : ℝ) / (Real.exp ((3889 / 10 ^ 12 / 20 : ℚ) : ℝ) * (1 + ((3889 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 50) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨50, 20, 3889, 8466793105, 93, 3543, 753575355⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (72004899078046777 / 10 ^ 6 : ℝ) ^ 2 ≤ rowEndpointX ⟨50, 20, 3889, 8466793105, 93, 3543, 753575355⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 50) (X := rowEndpointX ⟨50, 20, 3889, 8466793105, 93, 3543, 753575355⟩)
        (δ := ((3889 / 10 ^ 12 : ℚ) : ℝ)) (u := ((3889 / 10 ^ 12 / 20 : ℚ) : ℝ))
        (sq := (72004899078046777 / 10 ^ 6 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 20) (δ := ((3889 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((3889 / 10 ^ 12 / 20 : ℚ) : ℝ)) (X := rowEndpointX ⟨50, 20, 3889, 8466793105, 93, 3543, 753575355⟩)
      (G := 1 + ((3889 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (72004899078046777 / 10 ^ 6 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 51
    have hB : envelopeB0BudgetS1k 51 = 0.000034 := by norm_num [envelopeB0BudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((3625 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((3625 / 10 ^ 12 / 28 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((3625 / 10 ^ 12 / 28 : ℚ) : ℝ) := hu.le
    have hu2 : ((3625 / 10 ^ 12 / 28 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((3625 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (118716008724504120 / 10 ^ 6 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨51, 28, 3625, 12399463961, 93, 3849, 1037917449⟩ =
        Real.exp (51 : ℝ) / (Real.exp ((3625 / 10 ^ 12 / 28 : ℚ) : ℝ) * (1 + ((3625 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 51) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨51, 28, 3625, 12399463961, 93, 3849, 1037917449⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (118716008724504120 / 10 ^ 6 : ℝ) ^ 2 ≤ rowEndpointX ⟨51, 28, 3625, 12399463961, 93, 3849, 1037917449⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 51) (X := rowEndpointX ⟨51, 28, 3625, 12399463961, 93, 3849, 1037917449⟩)
        (δ := ((3625 / 10 ^ 12 : ℚ) : ℝ)) (u := ((3625 / 10 ^ 12 / 28 : ℚ) : ℝ))
        (sq := (118716008724504120 / 10 ^ 6 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 28) (δ := ((3625 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((3625 / 10 ^ 12 / 28 : ℚ) : ℝ)) (X := rowEndpointX ⟨51, 28, 3625, 12399463961, 93, 3849, 1037917449⟩)
      (G := 1 + ((3625 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (118716008724504120 / 10 ^ 6 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 52
    have hB : envelopeB0BudgetS1k 52 = 0.000021 := by norm_num [envelopeB0BudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((3803 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((3803 / 10 ^ 12 / 39 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((3803 / 10 ^ 12 / 39 : ℚ) : ℝ) := hu.le
    have hu2 : ((3803 / 10 ^ 12 / 39 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((3803 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (195729608739819827 / 10 ^ 6 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨52, 39, 3803, 16139006408, 93, 4127, 1313524036⟩ =
        Real.exp (52 : ℝ) / (Real.exp ((3803 / 10 ^ 12 / 39 : ℚ) : ℝ) * (1 + ((3803 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 52) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨52, 39, 3803, 16139006408, 93, 4127, 1313524036⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (195729608739819827 / 10 ^ 6 : ℝ) ^ 2 ≤ rowEndpointX ⟨52, 39, 3803, 16139006408, 93, 4127, 1313524036⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 52) (X := rowEndpointX ⟨52, 39, 3803, 16139006408, 93, 4127, 1313524036⟩)
        (δ := ((3803 / 10 ^ 12 : ℚ) : ℝ)) (u := ((3803 / 10 ^ 12 / 39 : ℚ) : ℝ))
        (sq := (195729608739819827 / 10 ^ 6 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 39) (δ := ((3803 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((3803 / 10 ^ 12 / 39 : ℚ) : ℝ)) (X := rowEndpointX ⟨52, 39, 3803, 16139006408, 93, 4127, 1313524036⟩)
      (G := 1 + ((3803 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (195729608739819827 / 10 ^ 6 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 53
    have hB : envelopeB0BudgetS1k 53 = 0.000013 := by norm_num [envelopeB0BudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((4088 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4088 / 10 ^ 12 / 48 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((4088 / 10 ^ 12 / 48 : ℚ) : ℝ) := hu.le
    have hu2 : ((4088 / 10 ^ 12 / 48 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((4088 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (322703569183712935 / 10 ^ 6 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨53, 48, 4088, 18290358817, 93, 4301, 1524171138⟩ =
        Real.exp (53 : ℝ) / (Real.exp ((4088 / 10 ^ 12 / 48 : ℚ) : ℝ) * (1 + ((4088 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 53) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨53, 48, 4088, 18290358817, 93, 4301, 1524171138⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (322703569183712935 / 10 ^ 6 : ℝ) ^ 2 ≤ rowEndpointX ⟨53, 48, 4088, 18290358817, 93, 4301, 1524171138⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 53) (X := rowEndpointX ⟨53, 48, 4088, 18290358817, 93, 4301, 1524171138⟩)
        (δ := ((4088 / 10 ^ 12 : ℚ) : ℝ)) (u := ((4088 / 10 ^ 12 / 48 : ℚ) : ℝ))
        (sq := (322703569183712935 / 10 ^ 6 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 48) (δ := ((4088 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((4088 / 10 ^ 12 / 48 : ℚ) : ℝ)) (X := rowEndpointX ⟨53, 48, 4088, 18290358817, 93, 4301, 1524171138⟩)
      (G := 1 + ((4088 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (322703569183712935 / 10 ^ 6 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 54
    have hB : envelopeB0BudgetS1k 54 = 0.000008 := by norm_num [envelopeB0BudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((4311 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4311 / 10 ^ 12 / 54 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((4311 / 10 ^ 12 / 54 : ℚ) : ℝ) := hu.le
    have hu2 : ((4311 / 10 ^ 12 / 54 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((4311 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (532048238571987187 / 10 ^ 6 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨54, 54, 4311, 19412056863, 93, 4398, 1670398039⟩ =
        Real.exp (54 : ℝ) / (Real.exp ((4311 / 10 ^ 12 / 54 : ℚ) : ℝ) * (1 + ((4311 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 54) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨54, 54, 4311, 19412056863, 93, 4398, 1670398039⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (532048238571987187 / 10 ^ 6 : ℝ) ^ 2 ≤ rowEndpointX ⟨54, 54, 4311, 19412056863, 93, 4398, 1670398039⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 54) (X := rowEndpointX ⟨54, 54, 4311, 19412056863, 93, 4398, 1670398039⟩)
        (δ := ((4311 / 10 ^ 12 : ℚ) : ℝ)) (u := ((4311 / 10 ^ 12 / 54 : ℚ) : ℝ))
        (sq := (532048238571987187 / 10 ^ 6 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 54) (δ := ((4311 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((4311 / 10 ^ 12 / 54 : ℚ) : ℝ)) (X := rowEndpointX ⟨54, 54, 4311, 19412056863, 93, 4398, 1670398039⟩)
      (G := 1 + ((4311 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (532048238571987187 / 10 ^ 6 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 55
    have hB : envelopeB0BudgetS1k 55 = 0.000005 := by norm_num [envelopeB0BudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((4386 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4386 / 10 ^ 12 / 56 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((4386 / 10 ^ 12 / 56 : ℚ) : ℝ) := hu.le
    have hu2 : ((4386 / 10 ^ 12 / 56 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((4386 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (877199247914940686 / 10 ^ 6 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨55, 56, 4386, 19757119193, 93, 4445, 1770251249⟩ =
        Real.exp (55 : ℝ) / (Real.exp ((4386 / 10 ^ 12 / 56 : ℚ) : ℝ) * (1 + ((4386 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 55) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨55, 56, 4386, 19757119193, 93, 4445, 1770251249⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (877199247914940686 / 10 ^ 6 : ℝ) ^ 2 ≤ rowEndpointX ⟨55, 56, 4386, 19757119193, 93, 4445, 1770251249⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 55) (X := rowEndpointX ⟨55, 56, 4386, 19757119193, 93, 4445, 1770251249⟩)
        (δ := ((4386 / 10 ^ 12 : ℚ) : ℝ)) (u := ((4386 / 10 ^ 12 / 56 : ℚ) : ℝ))
        (sq := (877199247914940686 / 10 ^ 6 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 56) (δ := ((4386 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((4386 / 10 ^ 12 / 56 : ℚ) : ℝ)) (X := rowEndpointX ⟨55, 56, 4386, 19757119193, 93, 4445, 1770251249⟩)
      (G := 1 + ((4386 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (877199247914940686 / 10 ^ 6 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 56
    have hB : envelopeB0BudgetS1k 56 = 0.000003 := by norm_num [envelopeB0BudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((4508 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4508 / 10 ^ 12 / 59 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((4508 / 10 ^ 12 / 59 : ℚ) : ℝ) := hu.le
    have hu2 : ((4508 / 10 ^ 12 / 59 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((4508 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (1446257058551755270 / 10 ^ 6 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨56, 59, 4508, 20210075547, 93, 4481, 1838818070⟩ =
        Real.exp (56 : ℝ) / (Real.exp ((4508 / 10 ^ 12 / 59 : ℚ) : ℝ) * (1 + ((4508 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 56) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨56, 59, 4508, 20210075547, 93, 4481, 1838818070⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (1446257058551755270 / 10 ^ 6 : ℝ) ^ 2 ≤ rowEndpointX ⟨56, 59, 4508, 20210075547, 93, 4481, 1838818070⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 56) (X := rowEndpointX ⟨56, 59, 4508, 20210075547, 93, 4481, 1838818070⟩)
        (δ := ((4508 / 10 ^ 12 : ℚ) : ℝ)) (u := ((4508 / 10 ^ 12 / 59 : ℚ) : ℝ))
        (sq := (1446257058551755270 / 10 ^ 6 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 59) (δ := ((4508 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((4508 / 10 ^ 12 / 59 : ℚ) : ℝ)) (X := rowEndpointX ⟨56, 59, 4508, 20210075547, 93, 4481, 1838818070⟩)
      (G := 1 + ((4508 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (1446257058551755270 / 10 ^ 6 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 57
    have hB : envelopeB0BudgetS1k 57 = 0.000002 := by norm_num [envelopeB0BudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((4506 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4506 / 10 ^ 12 / 59 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((4506 / 10 ^ 12 / 59 : ℚ) : ℝ) := hu.le
    have hu2 : ((4506 / 10 ^ 12 / 59 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((4506 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (2384474775267187708 / 10 ^ 6 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨57, 59, 4506, 20219045843, 93, 4496, 1886389443⟩ =
        Real.exp (57 : ℝ) / (Real.exp ((4506 / 10 ^ 12 / 59 : ℚ) : ℝ) * (1 + ((4506 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 57) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨57, 59, 4506, 20219045843, 93, 4496, 1886389443⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (2384474775267187708 / 10 ^ 6 : ℝ) ^ 2 ≤ rowEndpointX ⟨57, 59, 4506, 20219045843, 93, 4496, 1886389443⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 57) (X := rowEndpointX ⟨57, 59, 4506, 20219045843, 93, 4496, 1886389443⟩)
        (δ := ((4506 / 10 ^ 12 : ℚ) : ℝ)) (u := ((4506 / 10 ^ 12 / 59 : ℚ) : ℝ))
        (sq := (2384474775267187708 / 10 ^ 6 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 59) (δ := ((4506 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((4506 / 10 ^ 12 / 59 : ℚ) : ℝ)) (X := rowEndpointX ⟨57, 59, 4506, 20219045843, 93, 4496, 1886389443⟩)
      (G := 1 + ((4506 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (2384474775267187708 / 10 ^ 6 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · norm_num at hlow
  · norm_num at hlow
  · norm_num at hlow
  · norm_num at hlow


/-- LEAF: pages 8 and 9 Lemma 2.6, displays 2.52 to 2.55, Sigma1: the zeros with absolute
ordinate above T0 = 1132491 and at most the printed T1 of the row contribute at most B1 X^(-1/2)
with B1 = S12 of display 2.54 from the Rosser upper count at T1 and display 2.25. Rows of log
index at most 57 of Table 2 on page 13. Class HARD. -/
theorem envelope_sigma1_low_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ 1132491 ∧ |ρ.1.im| ≤ (r.height : ℝ)),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ envelopeB1BudgetS1k r.logIndex := by
  classical
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- log index 0
    have hδ : (0 : ℝ) < ((35800/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((35800/10^12/5 : ℚ) : ℝ) := by norm_num
    have hu1 : ((35800/10^12/5 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩ := by
      rw [rowEndpointX_eq_evenBase_S1k]
      positivity
    have hT1 : (1132491 : ℝ) < ((272519712 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((272519712 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((35800/10^12 : ℚ) : ℝ)/2) / (2 + ((35800/10^12/5 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((35800/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((35800/10^12/5 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((35800/10^12 : ℚ) : ℝ)/2) / (2 + ((35800/10^12/5 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (1/2000000000 : ℝ) * ((1 + ((35800/10^12/5 : ℚ) : ℝ)/2 + ((35800/10^12/5 : ℚ) : ℝ)^2) * (1 + ((35800/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩) ^ (-(1 / 2) : ℝ) ≤ (1/2000000000 : ℝ) * ((1 + ((35800/10^12/5 : ℚ) : ℝ)/2 + ((35800/10^12/5 : ℚ) : ℝ)^2) * (1 + ((35800/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_evenBase_S1k]
      exact endpointX_evenBase_rpow_le_S1k hδ hu hu1 rfl
    have hlog : Real.log ((((272519712 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (17 + 146336113/250000000 : ℝ) :=
      log_ratio_le_S1k (T := (((272519712 : ℕ) : ℝ) + 1)) (by norm_num) (k := 17)
        (f := 0.58534445200000000000) (c := (17 + 146336113/250000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((272519712 : ℕ) : ℝ) + 1) + Task259.countRemainder (((272519712 : ℕ) : ℝ) + 1) - 2001052 ≤
        (272519712+1 : ℝ)/(2*3.14159265358979323846) * ((17 + 146336113/250000000) - 1) + 7/8 + 0.137*(17 + 146336113/250000000) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((272519712 : ℕ) : ℝ) + 1))
        (c := (17 + 146336113/250000000 : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 5) (δ := ((35800/10^12 : ℚ) : ℝ)) (u := ((35800/10^12/5 : ℚ) : ℝ)) (X := rowEndpointX ⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩)
      (T1 := ((272519712 : ℕ) : ℝ)) (G := 2 * (1 + ((35800/10^12 : ℚ) : ℝ)/2) / (2 + ((35800/10^12/5 : ℚ) : ℝ)/2)) (Xm := (1/2000000000 : ℝ) * ((1 + ((35800/10^12/5 : ℚ) : ℝ)/2 + ((35800/10^12/5 : ℚ) : ℝ)^2) * (1 + ((35800/10^12 : ℚ) : ℝ)/2))) (Cup := (272519712+1 : ℝ)/(2*3.14159265358979323846) * ((17 + 146336113/250000000) - 1) + 7/8 + 0.137*(17 + 146336113/250000000) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1BudgetS1k]

  · -- log index 43
    have hδ : (0 : ℝ) < ((33490/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((33490/10^12/5 : ℚ) : ℝ) := by norm_num
    have hu1 : ((33490/10^12/5 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨43, 5, 33490, 291316980, 92, 2147, 38753947⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 43) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((291316980 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((291316980 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((33490/10^12 : ℚ) : ℝ)/2) / (2 + ((33490/10^12/5 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((33490/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((33490/10^12/5 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((33490/10^12 : ℚ) : ℝ)/2) / (2 + ((33490/10^12/5 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^43 * ((1 + ((33490/10^12/5 : ℚ) : ℝ)/2 + ((33490/10^12/5 : ℚ) : ℝ)^2) * (1 + ((33490/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨43, 5, 33490, 291316980, 92, 2147, 38753947⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^43 * ((1 + ((33490/10^12/5 : ℚ) : ℝ)/2 + ((33490/10^12/5 : ℚ) : ℝ)^2) * (1 + ((33490/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 43) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 43) (L := (43 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((291316980 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (17 + 163011363/250000000 : ℝ) :=
      log_ratio_le_S1k (T := (((291316980 : ℕ) : ℝ) + 1)) (by norm_num) (k := 17)
        (f := 0.65204545200000000000) (c := (17 + 163011363/250000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((291316980 : ℕ) : ℝ) + 1) + Task259.countRemainder (((291316980 : ℕ) : ℝ) + 1) - 2001052 ≤
        (291316980+1 : ℝ)/(2*3.14159265358979323846) * ((17 + 163011363/250000000) - 1) + 7/8 + 0.137*(17 + 163011363/250000000) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((291316980 : ℕ) : ℝ) + 1))
        (c := (17 + 163011363/250000000 : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 5) (δ := ((33490/10^12 : ℚ) : ℝ)) (u := ((33490/10^12/5 : ℚ) : ℝ)) (X := rowEndpointX ⟨43, 5, 33490, 291316980, 92, 2147, 38753947⟩)
      (T1 := ((291316980 : ℕ) : ℝ)) (G := 2 * (1 + ((33490/10^12 : ℚ) : ℝ)/2) / (2 + ((33490/10^12/5 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^43 * ((1 + ((33490/10^12/5 : ℚ) : ℝ)/2 + ((33490/10^12/5 : ℚ) : ℝ)^2) * (1 + ((33490/10^12 : ℚ) : ℝ)/2))) (Cup := (291316980+1 : ℝ)/(2*3.14159265358979323846) * ((17 + 163011363/250000000) - 1) + 7/8 + 0.137*(17 + 163011363/250000000) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1BudgetS1k]

  · -- log index 44
    have hδ : (0 : ℝ) < ((23300/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((23300/10^12/6 : ℚ) : ℝ) := by norm_num
    have hu1 : ((23300/10^12/6 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨44, 6, 23300, 488509984, 92, 2324, 61162616⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 44) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((488509984 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((488509984 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((23300/10^12 : ℚ) : ℝ)/2) / (2 + ((23300/10^12/6 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((23300/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((23300/10^12/6 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((23300/10^12 : ℚ) : ℝ)/2) / (2 + ((23300/10^12/6 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^44 * ((1 + ((23300/10^12/6 : ℚ) : ℝ)/2 + ((23300/10^12/6 : ℚ) : ℝ)^2) * (1 + ((23300/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨44, 6, 23300, 488509984, 92, 2324, 61162616⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^44 * ((1 + ((23300/10^12/6 : ℚ) : ℝ)/2 + ((23300/10^12/6 : ℚ) : ℝ)^2) * (1 + ((23300/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 44) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 44) (L := (44 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((488509984 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (18 + 42248353/250000000 : ℝ) :=
      log_ratio_le_S1k (T := (((488509984 : ℕ) : ℝ) + 1)) (by norm_num) (k := 18)
        (f := 0.16899341200000000000) (c := (18 + 42248353/250000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((488509984 : ℕ) : ℝ) + 1) + Task259.countRemainder (((488509984 : ℕ) : ℝ) + 1) - 2001052 ≤
        (488509984+1 : ℝ)/(2*3.14159265358979323846) * ((18 + 42248353/250000000) - 1) + 7/8 + 0.137*(18 + 42248353/250000000) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((488509984 : ℕ) : ℝ) + 1))
        (c := (18 + 42248353/250000000 : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 6) (δ := ((23300/10^12 : ℚ) : ℝ)) (u := ((23300/10^12/6 : ℚ) : ℝ)) (X := rowEndpointX ⟨44, 6, 23300, 488509984, 92, 2324, 61162616⟩)
      (T1 := ((488509984 : ℕ) : ℝ)) (G := 2 * (1 + ((23300/10^12 : ℚ) : ℝ)/2) / (2 + ((23300/10^12/6 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^44 * ((1 + ((23300/10^12/6 : ℚ) : ℝ)/2 + ((23300/10^12/6 : ℚ) : ℝ)^2) * (1 + ((23300/10^12 : ℚ) : ℝ)/2))) (Cup := (488509984+1 : ℝ)/(2*3.14159265358979323846) * ((18 + 42248353/250000000) - 1) + 7/8 + 0.137*(18 + 42248353/250000000) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1BudgetS1k]

  · -- log index 45
    have hδ : (0 : ℝ) < ((16280/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((16280/10^12/7 : ℚ) : ℝ) := by norm_num
    have hu1 : ((16280/10^12/7 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨45, 7, 16280, 797398875, 92, 2494, 95381241⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 45) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((797398875 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((797398875 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((16280/10^12 : ℚ) : ℝ)/2) / (2 + ((16280/10^12/7 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((16280/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((16280/10^12/7 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((16280/10^12 : ℚ) : ℝ)/2) / (2 + ((16280/10^12/7 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^45 * ((1 + ((16280/10^12/7 : ℚ) : ℝ)/2 + ((16280/10^12/7 : ℚ) : ℝ)^2) * (1 + ((16280/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨45, 7, 16280, 797398875, 92, 2494, 95381241⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^45 * ((1 + ((16280/10^12/7 : ℚ) : ℝ)/2 + ((16280/10^12/7 : ℚ) : ℝ)^2) * (1 + ((16280/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 45) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 45) (L := (45 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((797398875 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (18 + 329494261/500000000 : ℝ) :=
      log_ratio_le_S1k (T := (((797398875 : ℕ) : ℝ) + 1)) (by norm_num) (k := 18)
        (f := 0.65898852200000000000) (c := (18 + 329494261/500000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((797398875 : ℕ) : ℝ) + 1) + Task259.countRemainder (((797398875 : ℕ) : ℝ) + 1) - 2001052 ≤
        (797398875+1 : ℝ)/(2*3.14159265358979323846) * ((18 + 329494261/500000000) - 1) + 7/8 + 0.137*(18 + 329494261/500000000) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((797398875 : ℕ) : ℝ) + 1))
        (c := (18 + 329494261/500000000 : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 7) (δ := ((16280/10^12 : ℚ) : ℝ)) (u := ((16280/10^12/7 : ℚ) : ℝ)) (X := rowEndpointX ⟨45, 7, 16280, 797398875, 92, 2494, 95381241⟩)
      (T1 := ((797398875 : ℕ) : ℝ)) (G := 2 * (1 + ((16280/10^12 : ℚ) : ℝ)/2) / (2 + ((16280/10^12/7 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^45 * ((1 + ((16280/10^12/7 : ℚ) : ℝ)/2 + ((16280/10^12/7 : ℚ) : ℝ)^2) * (1 + ((16280/10^12 : ℚ) : ℝ)/2))) (Cup := (797398875+1 : ℝ)/(2*3.14159265358979323846) * ((18 + 329494261/500000000) - 1) + 7/8 + 0.137*(18 + 329494261/500000000) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1BudgetS1k]

  · -- log index 46
    have hδ : (0 : ℝ) < ((11340/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((11340/10^12/8 : ℚ) : ℝ) := by norm_num
    have hu1 : ((11340/10^12/8 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨46, 8, 11340, 1284120197, 92, 2651, 148306019⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 46) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((1284120197 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((1284120197 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((11340/10^12 : ℚ) : ℝ)/2) / (2 + ((11340/10^12/8 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((11340/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((11340/10^12/8 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((11340/10^12 : ℚ) : ℝ)/2) / (2 + ((11340/10^12/8 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^46 * ((1 + ((11340/10^12/8 : ℚ) : ℝ)/2 + ((11340/10^12/8 : ℚ) : ℝ)^2) * (1 + ((11340/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨46, 8, 11340, 1284120197, 92, 2651, 148306019⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^46 * ((1 + ((11340/10^12/8 : ℚ) : ℝ)/2 + ((11340/10^12/8 : ℚ) : ℝ)^2) * (1 + ((11340/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 46) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 46) (L := (46 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((1284120197 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (19 + 2116603/15625000 : ℝ) :=
      log_ratio_le_S1k (T := (((1284120197 : ℕ) : ℝ) + 1)) (by norm_num) (k := 19)
        (f := 0.13546259200000000000) (c := (19 + 2116603/15625000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((1284120197 : ℕ) : ℝ) + 1) + Task259.countRemainder (((1284120197 : ℕ) : ℝ) + 1) - 2001052 ≤
        (1284120197+1 : ℝ)/(2*3.14159265358979323846) * ((19 + 2116603/15625000) - 1) + 7/8 + 0.137*(19 + 2116603/15625000) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((1284120197 : ℕ) : ℝ) + 1))
        (c := (19 + 2116603/15625000 : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 8) (δ := ((11340/10^12 : ℚ) : ℝ)) (u := ((11340/10^12/8 : ℚ) : ℝ)) (X := rowEndpointX ⟨46, 8, 11340, 1284120197, 92, 2651, 148306019⟩)
      (T1 := ((1284120197 : ℕ) : ℝ)) (G := 2 * (1 + ((11340/10^12 : ℚ) : ℝ)/2) / (2 + ((11340/10^12/8 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^46 * ((1 + ((11340/10^12/8 : ℚ) : ℝ)/2 + ((11340/10^12/8 : ℚ) : ℝ)^2) * (1 + ((11340/10^12 : ℚ) : ℝ)/2))) (Cup := (1284120197+1 : ℝ)/(2*3.14159265358979323846) * ((19 + 2116603/15625000) - 1) + 7/8 + 0.137*(19 + 2116603/15625000) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1BudgetS1k]

  · -- log index 47
    have hδ : (0 : ℝ) < ((8080/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((8080/10^12/9 : ℚ) : ℝ) := by norm_num
    have hu1 : ((8080/10^12/9 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨47, 9, 8080, 1996029891, 92, 2836, 227619375⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 47) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((1996029891 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((1996029891 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((8080/10^12 : ℚ) : ℝ)/2) / (2 + ((8080/10^12/9 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((8080/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((8080/10^12/9 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((8080/10^12 : ℚ) : ℝ)/2) / (2 + ((8080/10^12/9 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^47 * ((1 + ((8080/10^12/9 : ℚ) : ℝ)/2 + ((8080/10^12/9 : ℚ) : ℝ)^2) * (1 + ((8080/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨47, 9, 8080, 1996029891, 92, 2836, 227619375⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^47 * ((1 + ((8080/10^12/9 : ℚ) : ℝ)/2 + ((8080/10^12/9 : ℚ) : ℝ)^2) * (1 + ((8080/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 47) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 47) (L := (47 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((1996029891 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (19 + 144137233/250000000 : ℝ) :=
      log_ratio_le_S1k (T := (((1996029891 : ℕ) : ℝ) + 1)) (by norm_num) (k := 19)
        (f := 0.57654893200000000000) (c := (19 + 144137233/250000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((1996029891 : ℕ) : ℝ) + 1) + Task259.countRemainder (((1996029891 : ℕ) : ℝ) + 1) - 2001052 ≤
        (1996029891+1 : ℝ)/(2*3.14159265358979323846) * ((19 + 144137233/250000000) - 1) + 7/8 + 0.137*(19 + 144137233/250000000) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((1996029891 : ℕ) : ℝ) + 1))
        (c := (19 + 144137233/250000000 : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 9) (δ := ((8080/10^12 : ℚ) : ℝ)) (u := ((8080/10^12/9 : ℚ) : ℝ)) (X := rowEndpointX ⟨47, 9, 8080, 1996029891, 92, 2836, 227619375⟩)
      (T1 := ((1996029891 : ℕ) : ℝ)) (G := 2 * (1 + ((8080/10^12 : ℚ) : ℝ)/2) / (2 + ((8080/10^12/9 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^47 * ((1 + ((8080/10^12/9 : ℚ) : ℝ)/2 + ((8080/10^12/9 : ℚ) : ℝ)^2) * (1 + ((8080/10^12 : ℚ) : ℝ)/2))) (Cup := (1996029891+1 : ℝ)/(2*3.14159265358979323846) * ((19 + 144137233/250000000) - 1) + 7/8 + 0.137*(19 + 144137233/250000000) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1BudgetS1k]

  · -- log index 48
    have hδ : (0 : ℝ) < ((6000/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((6000/10^12/11 : ℚ) : ℝ) := by norm_num
    have hu1 : ((6000/10^12/11 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨48, 11, 6000, 3204848430, 93, 3050, 346582570⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 48) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((3204848430 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((3204848430 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((6000/10^12 : ℚ) : ℝ)/2) / (2 + ((6000/10^12/11 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((6000/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((6000/10^12/11 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((6000/10^12 : ℚ) : ℝ)/2) / (2 + ((6000/10^12/11 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^48 * ((1 + ((6000/10^12/11 : ℚ) : ℝ)/2 + ((6000/10^12/11 : ℚ) : ℝ)^2) * (1 + ((6000/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨48, 11, 6000, 3204848430, 93, 3050, 346582570⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^48 * ((1 + ((6000/10^12/11 : ℚ) : ℝ)/2 + ((6000/10^12/11 : ℚ) : ℝ)^2) * (1 + ((6000/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 48) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 48) (L := (48 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((3204848430 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (20 + 12513393/250000000 : ℝ) :=
      log_ratio_le_S1k (T := (((3204848430 : ℕ) : ℝ) + 1)) (by norm_num) (k := 20)
        (f := 0.050053572000000000000) (c := (20 + 12513393/250000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((3204848430 : ℕ) : ℝ) + 1) + Task259.countRemainder (((3204848430 : ℕ) : ℝ) + 1) - 2001052 ≤
        (3204848430+1 : ℝ)/(2*3.14159265358979323846) * ((20 + 12513393/250000000) - 1) + 7/8 + 0.137*(20 + 12513393/250000000) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((3204848430 : ℕ) : ℝ) + 1))
        (c := (20 + 12513393/250000000 : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 11) (δ := ((6000/10^12 : ℚ) : ℝ)) (u := ((6000/10^12/11 : ℚ) : ℝ)) (X := rowEndpointX ⟨48, 11, 6000, 3204848430, 93, 3050, 346582570⟩)
      (T1 := ((3204848430 : ℕ) : ℝ)) (G := 2 * (1 + ((6000/10^12 : ℚ) : ℝ)/2) / (2 + ((6000/10^12/11 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^48 * ((1 + ((6000/10^12/11 : ℚ) : ℝ)/2 + ((6000/10^12/11 : ℚ) : ℝ)^2) * (1 + ((6000/10^12 : ℚ) : ℝ)/2))) (Cup := (3204848430+1 : ℝ)/(2*3.14159265358979323846) * ((20 + 12513393/250000000) - 1) + 7/8 + 0.137*(20 + 12513393/250000000) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1BudgetS1k]

  · -- log index 49
    have hδ : (0 : ℝ) < ((4682/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4682/10^12/15 : ℚ) : ℝ) := by norm_num
    have hu1 : ((4682/10^12/15 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨49, 15, 4682, 5415123831, 93, 3275, 518958776⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 49) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((5415123831 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((5415123831 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((4682/10^12 : ℚ) : ℝ)/2) / (2 + ((4682/10^12/15 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((4682/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((4682/10^12/15 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((4682/10^12 : ℚ) : ℝ)/2) / (2 + ((4682/10^12/15 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^49 * ((1 + ((4682/10^12/15 : ℚ) : ℝ)/2 + ((4682/10^12/15 : ℚ) : ℝ)^2) * (1 + ((4682/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨49, 15, 4682, 5415123831, 93, 3275, 518958776⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^49 * ((1 + ((4682/10^12/15 : ℚ) : ℝ)/2 + ((4682/10^12/15 : ℚ) : ℝ)^2) * (1 + ((4682/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 49) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 49) (L := (49 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((5415123831 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (20 + 287292261/500000000 : ℝ) :=
      log_ratio_le_S1k (T := (((5415123831 : ℕ) : ℝ) + 1)) (by norm_num) (k := 20)
        (f := 0.57458452200000000000) (c := (20 + 287292261/500000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((5415123831 : ℕ) : ℝ) + 1) + Task259.countRemainder (((5415123831 : ℕ) : ℝ) + 1) - 2001052 ≤
        (5415123831+1 : ℝ)/(2*3.14159265358979323846) * ((20 + 287292261/500000000) - 1) + 7/8 + 0.137*(20 + 287292261/500000000) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((5415123831 : ℕ) : ℝ) + 1))
        (c := (20 + 287292261/500000000 : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 15) (δ := ((4682/10^12 : ℚ) : ℝ)) (u := ((4682/10^12/15 : ℚ) : ℝ)) (X := rowEndpointX ⟨49, 15, 4682, 5415123831, 93, 3275, 518958776⟩)
      (T1 := ((5415123831 : ℕ) : ℝ)) (G := 2 * (1 + ((4682/10^12 : ℚ) : ℝ)/2) / (2 + ((4682/10^12/15 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^49 * ((1 + ((4682/10^12/15 : ℚ) : ℝ)/2 + ((4682/10^12/15 : ℚ) : ℝ)^2) * (1 + ((4682/10^12 : ℚ) : ℝ)/2))) (Cup := (5415123831+1 : ℝ)/(2*3.14159265358979323846) * ((20 + 287292261/500000000) - 1) + 7/8 + 0.137*(20 + 287292261/500000000) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1BudgetS1k]

  · -- log index 50
    have hδ : (0 : ℝ) < ((3889/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((3889/10^12/20 : ℚ) : ℝ) := by norm_num
    have hu1 : ((3889/10^12/20 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨50, 20, 3889, 8466793105, 93, 3543, 753575355⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 50) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((8466793105 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((8466793105 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((3889/10^12 : ℚ) : ℝ)/2) / (2 + ((3889/10^12/20 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((3889/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((3889/10^12/20 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((3889/10^12 : ℚ) : ℝ)/2) / (2 + ((3889/10^12/20 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^50 * ((1 + ((3889/10^12/20 : ℚ) : ℝ)/2 + ((3889/10^12/20 : ℚ) : ℝ)^2) * (1 + ((3889/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨50, 20, 3889, 8466793105, 93, 3543, 753575355⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^50 * ((1 + ((3889/10^12/20 : ℚ) : ℝ)/2 + ((3889/10^12/20 : ℚ) : ℝ)^2) * (1 + ((3889/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 50) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 50) (L := (50 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((8466793105 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (21 + 1346287/62500000 : ℝ) :=
      log_ratio_le_S1k (T := (((8466793105 : ℕ) : ℝ) + 1)) (by norm_num) (k := 21)
        (f := 0.021540592000000000000) (c := (21 + 1346287/62500000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((8466793105 : ℕ) : ℝ) + 1) + Task259.countRemainder (((8466793105 : ℕ) : ℝ) + 1) - 2001052 ≤
        (8466793105+1 : ℝ)/(2*3.14159265358979323846) * ((21 + 1346287/62500000) - 1) + 7/8 + 0.137*(21 + 1346287/62500000) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((8466793105 : ℕ) : ℝ) + 1))
        (c := (21 + 1346287/62500000 : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 20) (δ := ((3889/10^12 : ℚ) : ℝ)) (u := ((3889/10^12/20 : ℚ) : ℝ)) (X := rowEndpointX ⟨50, 20, 3889, 8466793105, 93, 3543, 753575355⟩)
      (T1 := ((8466793105 : ℕ) : ℝ)) (G := 2 * (1 + ((3889/10^12 : ℚ) : ℝ)/2) / (2 + ((3889/10^12/20 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^50 * ((1 + ((3889/10^12/20 : ℚ) : ℝ)/2 + ((3889/10^12/20 : ℚ) : ℝ)^2) * (1 + ((3889/10^12 : ℚ) : ℝ)/2))) (Cup := (8466793105+1 : ℝ)/(2*3.14159265358979323846) * ((21 + 1346287/62500000) - 1) + 7/8 + 0.137*(21 + 1346287/62500000) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1BudgetS1k]

  · -- log index 51
    have hδ : (0 : ℝ) < ((3625/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((3625/10^12/28 : ℚ) : ℝ) := by norm_num
    have hu1 : ((3625/10^12/28 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨51, 28, 3625, 12399463961, 93, 3849, 1037917449⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 51) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((12399463961 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((12399463961 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((3625/10^12 : ℚ) : ℝ)/2) / (2 + ((3625/10^12/28 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((3625/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((3625/10^12/28 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((3625/10^12 : ℚ) : ℝ)/2) / (2 + ((3625/10^12/28 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^51 * ((1 + ((3625/10^12/28 : ℚ) : ℝ)/2 + ((3625/10^12/28 : ℚ) : ℝ)^2) * (1 + ((3625/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨51, 28, 3625, 12399463961, 93, 3849, 1037917449⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^51 * ((1 + ((3625/10^12/28 : ℚ) : ℝ)/2 + ((3625/10^12/28 : ℚ) : ℝ)^2) * (1 + ((3625/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 51) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 51) (L := (51 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((12399463961 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (21 + 201521011/500000000 : ℝ) :=
      log_ratio_le_S1k (T := (((12399463961 : ℕ) : ℝ) + 1)) (by norm_num) (k := 21)
        (f := 0.40304202200000000000) (c := (21 + 201521011/500000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((12399463961 : ℕ) : ℝ) + 1) + Task259.countRemainder (((12399463961 : ℕ) : ℝ) + 1) - 2001052 ≤
        (12399463961+1 : ℝ)/(2*3.14159265358979323846) * ((21 + 201521011/500000000) - 1) + 7/8 + 0.137*(21 + 201521011/500000000) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((12399463961 : ℕ) : ℝ) + 1))
        (c := (21 + 201521011/500000000 : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 28) (δ := ((3625/10^12 : ℚ) : ℝ)) (u := ((3625/10^12/28 : ℚ) : ℝ)) (X := rowEndpointX ⟨51, 28, 3625, 12399463961, 93, 3849, 1037917449⟩)
      (T1 := ((12399463961 : ℕ) : ℝ)) (G := 2 * (1 + ((3625/10^12 : ℚ) : ℝ)/2) / (2 + ((3625/10^12/28 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^51 * ((1 + ((3625/10^12/28 : ℚ) : ℝ)/2 + ((3625/10^12/28 : ℚ) : ℝ)^2) * (1 + ((3625/10^12 : ℚ) : ℝ)/2))) (Cup := (12399463961+1 : ℝ)/(2*3.14159265358979323846) * ((21 + 201521011/500000000) - 1) + 7/8 + 0.137*(21 + 201521011/500000000) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1BudgetS1k]

  · -- log index 52
    have hδ : (0 : ℝ) < ((3803/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((3803/10^12/39 : ℚ) : ℝ) := by norm_num
    have hu1 : ((3803/10^12/39 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨52, 39, 3803, 16139006408, 93, 4127, 1313524036⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 52) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((16139006408 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((16139006408 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((3803/10^12 : ℚ) : ℝ)/2) / (2 + ((3803/10^12/39 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((3803/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((3803/10^12/39 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((3803/10^12 : ℚ) : ℝ)/2) / (2 + ((3803/10^12/39 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^52 * ((1 + ((3803/10^12/39 : ℚ) : ℝ)/2 + ((3803/10^12/39 : ℚ) : ℝ)^2) * (1 + ((3803/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨52, 39, 3803, 16139006408, 93, 4127, 1313524036⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^52 * ((1 + ((3803/10^12/39 : ℚ) : ℝ)/2 + ((3803/10^12/39 : ℚ) : ℝ)^2) * (1 + ((3803/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 52) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 52) (L := (52 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((16139006408 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (21 + 333313941/500000000 : ℝ) :=
      log_ratio_le_S1k (T := (((16139006408 : ℕ) : ℝ) + 1)) (by norm_num) (k := 21)
        (f := 0.66662788200000000000) (c := (21 + 333313941/500000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((16139006408 : ℕ) : ℝ) + 1) + Task259.countRemainder (((16139006408 : ℕ) : ℝ) + 1) - 2001052 ≤
        (16139006408+1 : ℝ)/(2*3.14159265358979323846) * ((21 + 333313941/500000000) - 1) + 7/8 + 0.137*(21 + 333313941/500000000) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((16139006408 : ℕ) : ℝ) + 1))
        (c := (21 + 333313941/500000000 : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 39) (δ := ((3803/10^12 : ℚ) : ℝ)) (u := ((3803/10^12/39 : ℚ) : ℝ)) (X := rowEndpointX ⟨52, 39, 3803, 16139006408, 93, 4127, 1313524036⟩)
      (T1 := ((16139006408 : ℕ) : ℝ)) (G := 2 * (1 + ((3803/10^12 : ℚ) : ℝ)/2) / (2 + ((3803/10^12/39 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^52 * ((1 + ((3803/10^12/39 : ℚ) : ℝ)/2 + ((3803/10^12/39 : ℚ) : ℝ)^2) * (1 + ((3803/10^12 : ℚ) : ℝ)/2))) (Cup := (16139006408+1 : ℝ)/(2*3.14159265358979323846) * ((21 + 333313941/500000000) - 1) + 7/8 + 0.137*(21 + 333313941/500000000) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1BudgetS1k]

  · -- log index 53
    have hδ : (0 : ℝ) < ((4088/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4088/10^12/48 : ℚ) : ℝ) := by norm_num
    have hu1 : ((4088/10^12/48 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨53, 48, 4088, 18290358817, 93, 4301, 1524171138⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 53) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((18290358817 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((18290358817 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((4088/10^12 : ℚ) : ℝ)/2) / (2 + ((4088/10^12/48 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((4088/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((4088/10^12/48 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((4088/10^12 : ℚ) : ℝ)/2) / (2 + ((4088/10^12/48 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^53 * ((1 + ((4088/10^12/48 : ℚ) : ℝ)/2 + ((4088/10^12/48 : ℚ) : ℝ)^2) * (1 + ((4088/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨53, 48, 4088, 18290358817, 93, 4301, 1524171138⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^53 * ((1 + ((4088/10^12/48 : ℚ) : ℝ)/2 + ((4088/10^12/48 : ℚ) : ℝ)^2) * (1 + ((4088/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 53) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 53) (L := (53 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((18290358817 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (21 + 395881431/500000000 : ℝ) :=
      log_ratio_le_S1k (T := (((18290358817 : ℕ) : ℝ) + 1)) (by norm_num) (k := 21)
        (f := 0.79176286200000000000) (c := (21 + 395881431/500000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((18290358817 : ℕ) : ℝ) + 1) + Task259.countRemainder (((18290358817 : ℕ) : ℝ) + 1) - 2001052 ≤
        (18290358817+1 : ℝ)/(2*3.14159265358979323846) * ((21 + 395881431/500000000) - 1) + 7/8 + 0.137*(21 + 395881431/500000000) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((18290358817 : ℕ) : ℝ) + 1))
        (c := (21 + 395881431/500000000 : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 48) (δ := ((4088/10^12 : ℚ) : ℝ)) (u := ((4088/10^12/48 : ℚ) : ℝ)) (X := rowEndpointX ⟨53, 48, 4088, 18290358817, 93, 4301, 1524171138⟩)
      (T1 := ((18290358817 : ℕ) : ℝ)) (G := 2 * (1 + ((4088/10^12 : ℚ) : ℝ)/2) / (2 + ((4088/10^12/48 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^53 * ((1 + ((4088/10^12/48 : ℚ) : ℝ)/2 + ((4088/10^12/48 : ℚ) : ℝ)^2) * (1 + ((4088/10^12 : ℚ) : ℝ)/2))) (Cup := (18290358817+1 : ℝ)/(2*3.14159265358979323846) * ((21 + 395881431/500000000) - 1) + 7/8 + 0.137*(21 + 395881431/500000000) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1BudgetS1k]

  · -- log index 54
    have hδ : (0 : ℝ) < ((4311/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4311/10^12/54 : ℚ) : ℝ) := by norm_num
    have hu1 : ((4311/10^12/54 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨54, 54, 4311, 19412056863, 93, 4398, 1670398039⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 54) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((19412056863 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((19412056863 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((4311/10^12 : ℚ) : ℝ)/2) / (2 + ((4311/10^12/54 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((4311/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((4311/10^12/54 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((4311/10^12 : ℚ) : ℝ)/2) / (2 + ((4311/10^12/54 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^54 * ((1 + ((4311/10^12/54 : ℚ) : ℝ)/2 + ((4311/10^12/54 : ℚ) : ℝ)^2) * (1 + ((4311/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨54, 54, 4311, 19412056863, 93, 4398, 1670398039⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^54 * ((1 + ((4311/10^12/54 : ℚ) : ℝ)/2 + ((4311/10^12/54 : ℚ) : ℝ)^2) * (1 + ((4311/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 54) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 54) (L := (54 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((19412056863 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (21 + 425641571/500000000 : ℝ) :=
      log_ratio_le_S1k (T := (((19412056863 : ℕ) : ℝ) + 1)) (by norm_num) (k := 21)
        (f := 0.85128314200000000000) (c := (21 + 425641571/500000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((19412056863 : ℕ) : ℝ) + 1) + Task259.countRemainder (((19412056863 : ℕ) : ℝ) + 1) - 2001052 ≤
        (19412056863+1 : ℝ)/(2*3.14159265358979323846) * ((21 + 425641571/500000000) - 1) + 7/8 + 0.137*(21 + 425641571/500000000) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((19412056863 : ℕ) : ℝ) + 1))
        (c := (21 + 425641571/500000000 : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 54) (δ := ((4311/10^12 : ℚ) : ℝ)) (u := ((4311/10^12/54 : ℚ) : ℝ)) (X := rowEndpointX ⟨54, 54, 4311, 19412056863, 93, 4398, 1670398039⟩)
      (T1 := ((19412056863 : ℕ) : ℝ)) (G := 2 * (1 + ((4311/10^12 : ℚ) : ℝ)/2) / (2 + ((4311/10^12/54 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^54 * ((1 + ((4311/10^12/54 : ℚ) : ℝ)/2 + ((4311/10^12/54 : ℚ) : ℝ)^2) * (1 + ((4311/10^12 : ℚ) : ℝ)/2))) (Cup := (19412056863+1 : ℝ)/(2*3.14159265358979323846) * ((21 + 425641571/500000000) - 1) + 7/8 + 0.137*(21 + 425641571/500000000) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1BudgetS1k]

  · -- log index 55
    have hδ : (0 : ℝ) < ((4386/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4386/10^12/56 : ℚ) : ℝ) := by norm_num
    have hu1 : ((4386/10^12/56 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨55, 56, 4386, 19757119193, 93, 4445, 1770251249⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 55) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((19757119193 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((19757119193 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((4386/10^12 : ℚ) : ℝ)/2) / (2 + ((4386/10^12/56 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((4386/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((4386/10^12/56 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((4386/10^12 : ℚ) : ℝ)/2) / (2 + ((4386/10^12/56 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^55 * ((1 + ((4386/10^12/56 : ℚ) : ℝ)/2 + ((4386/10^12/56 : ℚ) : ℝ)^2) * (1 + ((4386/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨55, 56, 4386, 19757119193, 93, 4445, 1770251249⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^55 * ((1 + ((4386/10^12/56 : ℚ) : ℝ)/2 + ((4386/10^12/56 : ℚ) : ℝ)^2) * (1 + ((4386/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 55) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 55) (L := (55 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((19757119193 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (21 + 54306417/62500000 : ℝ) :=
      log_ratio_le_S1k (T := (((19757119193 : ℕ) : ℝ) + 1)) (by norm_num) (k := 21)
        (f := 0.86890267200000000000) (c := (21 + 54306417/62500000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((19757119193 : ℕ) : ℝ) + 1) + Task259.countRemainder (((19757119193 : ℕ) : ℝ) + 1) - 2001052 ≤
        (19757119193+1 : ℝ)/(2*3.14159265358979323846) * ((21 + 54306417/62500000) - 1) + 7/8 + 0.137*(21 + 54306417/62500000) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((19757119193 : ℕ) : ℝ) + 1))
        (c := (21 + 54306417/62500000 : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 56) (δ := ((4386/10^12 : ℚ) : ℝ)) (u := ((4386/10^12/56 : ℚ) : ℝ)) (X := rowEndpointX ⟨55, 56, 4386, 19757119193, 93, 4445, 1770251249⟩)
      (T1 := ((19757119193 : ℕ) : ℝ)) (G := 2 * (1 + ((4386/10^12 : ℚ) : ℝ)/2) / (2 + ((4386/10^12/56 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^55 * ((1 + ((4386/10^12/56 : ℚ) : ℝ)/2 + ((4386/10^12/56 : ℚ) : ℝ)^2) * (1 + ((4386/10^12 : ℚ) : ℝ)/2))) (Cup := (19757119193+1 : ℝ)/(2*3.14159265358979323846) * ((21 + 54306417/62500000) - 1) + 7/8 + 0.137*(21 + 54306417/62500000) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1BudgetS1k]

  · -- log index 56
    have hδ : (0 : ℝ) < ((4508/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4508/10^12/59 : ℚ) : ℝ) := by norm_num
    have hu1 : ((4508/10^12/59 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨56, 59, 4508, 20210075547, 93, 4481, 1838818070⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 56) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((20210075547 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((20210075547 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((4508/10^12 : ℚ) : ℝ)/2) / (2 + ((4508/10^12/59 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((4508/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((4508/10^12/59 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((4508/10^12 : ℚ) : ℝ)/2) / (2 + ((4508/10^12/59 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^56 * ((1 + ((4508/10^12/59 : ℚ) : ℝ)/2 + ((4508/10^12/59 : ℚ) : ℝ)^2) * (1 + ((4508/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨56, 59, 4508, 20210075547, 93, 4481, 1838818070⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^56 * ((1 + ((4508/10^12/59 : ℚ) : ℝ)/2 + ((4508/10^12/59 : ℚ) : ℝ)^2) * (1 + ((4508/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 56) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 56) (L := (56 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((20210075547 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (21 + 222892513/250000000 : ℝ) :=
      log_ratio_le_S1k (T := (((20210075547 : ℕ) : ℝ) + 1)) (by norm_num) (k := 21)
        (f := 0.89157005200000000000) (c := (21 + 222892513/250000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((20210075547 : ℕ) : ℝ) + 1) + Task259.countRemainder (((20210075547 : ℕ) : ℝ) + 1) - 2001052 ≤
        (20210075547+1 : ℝ)/(2*3.14159265358979323846) * ((21 + 222892513/250000000) - 1) + 7/8 + 0.137*(21 + 222892513/250000000) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((20210075547 : ℕ) : ℝ) + 1))
        (c := (21 + 222892513/250000000 : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 59) (δ := ((4508/10^12 : ℚ) : ℝ)) (u := ((4508/10^12/59 : ℚ) : ℝ)) (X := rowEndpointX ⟨56, 59, 4508, 20210075547, 93, 4481, 1838818070⟩)
      (T1 := ((20210075547 : ℕ) : ℝ)) (G := 2 * (1 + ((4508/10^12 : ℚ) : ℝ)/2) / (2 + ((4508/10^12/59 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^56 * ((1 + ((4508/10^12/59 : ℚ) : ℝ)/2 + ((4508/10^12/59 : ℚ) : ℝ)^2) * (1 + ((4508/10^12 : ℚ) : ℝ)/2))) (Cup := (20210075547+1 : ℝ)/(2*3.14159265358979323846) * ((21 + 222892513/250000000) - 1) + 7/8 + 0.137*(21 + 222892513/250000000) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1BudgetS1k]

  · -- log index 57
    have hδ : (0 : ℝ) < ((4506/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4506/10^12/59 : ℚ) : ℝ) := by norm_num
    have hu1 : ((4506/10^12/59 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨57, 59, 4506, 20219045843, 93, 4496, 1886389443⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 57) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((20219045843 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((20219045843 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((4506/10^12 : ℚ) : ℝ)/2) / (2 + ((4506/10^12/59 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((4506/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((4506/10^12/59 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((4506/10^12 : ℚ) : ℝ)/2) / (2 + ((4506/10^12/59 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^57 * ((1 + ((4506/10^12/59 : ℚ) : ℝ)/2 + ((4506/10^12/59 : ℚ) : ℝ)^2) * (1 + ((4506/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨57, 59, 4506, 20219045843, 93, 4496, 1886389443⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^57 * ((1 + ((4506/10^12/59 : ℚ) : ℝ)/2 + ((4506/10^12/59 : ℚ) : ℝ)^2) * (1 + ((4506/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 57) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 57) (L := (57 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((20219045843 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (21 + 446006901/500000000 : ℝ) :=
      log_ratio_le_S1k (T := (((20219045843 : ℕ) : ℝ) + 1)) (by norm_num) (k := 21)
        (f := 0.89201380200000000000) (c := (21 + 446006901/500000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((20219045843 : ℕ) : ℝ) + 1) + Task259.countRemainder (((20219045843 : ℕ) : ℝ) + 1) - 2001052 ≤
        (20219045843+1 : ℝ)/(2*3.14159265358979323846) * ((21 + 446006901/500000000) - 1) + 7/8 + 0.137*(21 + 446006901/500000000) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((20219045843 : ℕ) : ℝ) + 1))
        (c := (21 + 446006901/500000000 : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 59) (δ := ((4506/10^12 : ℚ) : ℝ)) (u := ((4506/10^12/59 : ℚ) : ℝ)) (X := rowEndpointX ⟨57, 59, 4506, 20219045843, 93, 4496, 1886389443⟩)
      (T1 := ((20219045843 : ℕ) : ℝ)) (G := 2 * (1 + ((4506/10^12 : ℚ) : ℝ)/2) / (2 + ((4506/10^12/59 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^57 * ((1 + ((4506/10^12/59 : ℚ) : ℝ)/2 + ((4506/10^12/59 : ℚ) : ℝ)^2) * (1 + ((4506/10^12 : ℚ) : ℝ)/2))) (Cup := (20219045843+1 : ℝ)/(2*3.14159265358979323846) * ((21 + 446006901/500000000) - 1) + 7/8 + 0.137*(21 + 446006901/500000000) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1BudgetS1k]
  · norm_num at hlow
  · norm_num at hlow
  · norm_num at hlow
  · norm_num at hlow


/-- LEAF: page 9 Lemma 2.6, displays 2.56 to 2.58, Sigma2: the zeros with absolute ordinate above
the printed T1 of the row and at most H = 3.061e10 contribute at most B2 X^(-1/2) with B2 from S2
of display 2.41 and display 2.28. Rows of log index at most 57 of Table 2 on page 13.
Class HARD. -/
theorem envelope_sigma2_low_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ (r.height : ℝ) ∧ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ envelopeB2BudgetS1k r.logIndex := by
  sorry

/-- The three budgets add up to at most the envelope budget on every row. -/
theorem envelope_pieces_sum_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57) :
    envelopeB0BudgetS1k r.logIndex + envelopeB1BudgetS1k r.logIndex +
      envelopeB2BudgetS1k r.logIndex ≤ lowRowEnvelopeBudgetS1k r.logIndex := by
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hlow <;> try omega
  all_goals
    simp only [envelopeB0BudgetS1k, envelopeB1BudgetS1k, envelopeB2BudgetS1k,
      lowRowEnvelopeBudgetS1k]
    norm_num

/-- Assembly: the exact statement of endpoint_low_height_envelope_low_S1k from the three pieces
of Lemma 2.6. -/
theorem endpoint_low_height_envelope_low_split_S1k {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ lowRowEnvelopeBudgetS1k r.logIndex := by
  have hp := (tableTwo_parameters r hr)
  have hT0 : (1132491 : ℝ) ≤ r.height := by
    have : 1132491 < r.height := hp.2.2.2.2.2.2.1
    exact_mod_cast this.le
  have hT1 : (r.height : ℝ) ≤ 30610000000 := by
    have : r.height < 30610000000 := hp.2.2.2.2.2.2.2.1
    exact_mod_cast this.le
  set t := s.filter (fun ρ => |ρ.1.im| ≤ 30610000000) with ht
  rw [← Finset.sum_filter_add_sum_filter_not t (fun ρ => |ρ.1.im| ≤ 1132491)]
  set w := t.filter (fun ρ => ¬ |ρ.1.im| ≤ 1132491) with hw
  rw [← Finset.sum_filter_add_sum_filter_not w (fun ρ => |ρ.1.im| ≤ (r.height : ℝ))]
  have e0 : t.filter (fun ρ => |ρ.1.im| ≤ 1132491) = s.filter (fun ρ => |ρ.1.im| ≤ 1132491) := by
    rw [ht, Finset.filter_filter]
    apply Finset.filter_congr
    intro ρ _
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by linarith, h⟩
  have e1 : w.filter (fun ρ => |ρ.1.im| ≤ (r.height : ℝ)) =
      s.filter (fun ρ => ¬ |ρ.1.im| ≤ 1132491 ∧ |ρ.1.im| ≤ (r.height : ℝ)) := by
    rw [hw, ht, Finset.filter_filter, Finset.filter_filter]
    apply Finset.filter_congr
    intro ρ _
    constructor
    · rintro ⟨_, h1, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, h1, h2⟩
  have e2 : w.filter (fun ρ => ¬ |ρ.1.im| ≤ (r.height : ℝ)) =
      s.filter (fun ρ => ¬ |ρ.1.im| ≤ (r.height : ℝ) ∧ |ρ.1.im| ≤ 30610000000) := by
    rw [hw, ht, Finset.filter_filter, Finset.filter_filter]
    apply Finset.filter_congr
    intro ρ _
    constructor
    · rintro ⟨h0, _, h2⟩
      exact ⟨h2, h0⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, fun h' => h1 (h'.trans hT0), h1⟩
  rw [e0, e1, e2]
  have h0 := envelope_sigma0_low_S1k hr hlow s
  have h1 := envelope_sigma1_low_S1k hr hlow s
  have h2 := envelope_sigma2_low_S1k hr hlow s
  have hsum := envelope_pieces_sum_S1k hr hlow
  linarith

#print axioms envelope_pieces_sum_S1k
#print axioms endpoint_low_height_envelope_low_split_S1k

end LeanLab.KadiriLumley2014.Task92
