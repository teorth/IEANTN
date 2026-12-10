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

#print axioms envelope_pieces_sum_S1k

end LeanLab.KadiriLumley2014.Task92
