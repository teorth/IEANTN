/-
P0059 arXiv 1407.7902v1, page 8, Lemma 2.6 and displays 2.50 to 2.58.
The three zero bands in the Table 2 endpoint budget.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.SPLIT_envelope_high_pieces
import LeanLab.KadiriLumley2014.Decomp399a
import LeanLab.HelfgottMajor.ZetaRealSegment1123

namespace LeanLab.KadiriLumley2014.Task92

open Finset Real Task64 Task259
open scoped ComplexConjugate

/-- The strip zeros in the ordinate decomposition of Lemma 2.6 have nonzero ordinate. -/
theorem stripZero_im_ne_zero
    (ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) : (ρ : ℂ).im ≠ 0 := by
  intro h
  have hz : ((ρ : ℂ).re : ℂ) = ρ := Complex.ext (by simp) (by simpa using h.symm)
  exact LeanLab.HelfgottMajor.ZetaRealSegment1123.zeta_ne_zero_of_real ρ.2.2.1 ρ.2.2.2
    (by rw [hz]; exact ρ.2.1)

/-- Pairing the signs in the finite ordinate decomposition of Lemma 2.6. -/
theorem sum_abs_ordinate_le (p : ℝ → Prop) [DecidablePred p]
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
      have hlt : (ρ : ℂ).im < 0 := lt_of_le_of_ne (le_of_not_gt hp) (stripZero_im_ne_zero ρ)
      have hT := (Finset.mem_filter.mp ht).2
      rw [abs_of_neg hlt] at hT
      simpa [stripZeroConjS1k] using And.intro (neg_pos.mpr hlt) hT)
    rw [Finset.sum_image stripZeroConjS1k_injective.injOn] at himage
    simpa only [hconj] using himage
  linarith

/-- Both conjugate zeros have the same summand in display 2.19. -/
theorem zeroSummand_conj {m : ℕ} {δ u X : ℝ} (hδ : 0 ≤ δ)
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
theorem low_height_smoothing_sum_le {m : ℕ} {δ u X N : ℝ}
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
    _ ≤ 2 * (c * N) := sum_abs_ordinate_le (· ≤ 1132491) s _ (zeroSummand_conj hδ) hcount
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
theorem endpoint_inverse_sqrt_le {r : PrintedRow} (hr : r ∈ tableTwo) :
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
      mul_le_mul_of_nonneg_left (endpoint_inverse_sqrt_le hr) (by positivity)
    _ = _ := by ring

/-- Exponential certificates bound the logarithm in the Rosser main term for the middle band. -/
theorem log_ratio_le_of_exp_series {T f : ℝ} {k : ℕ} (hT : 0 < T) (hf : 0 ≤ f)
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
theorem low_height_count_bound_le_budget {r : PrintedRow} (hr : r ∈ tableTwo) :
    4 * (1 + (r.deltaQ : ℝ) / 2) / (Real.exp ((r.uQ : ℝ) / 2) + 1) * 2001100 *
        rowEndpointX r ^ (-(1 / 2) : ℝ) ≤
      if r.logIndex ≤ 57 then envelopeB0BudgetS1k r.logIndex else envelopeB0HighBudgetS1k r.logIndex := by
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right (endpoint_count_factor_le hr) (show 0 ≤ (2001100 : ℝ) by norm_num)).trans ?_
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [PrintedRow.deltaQ, PrintedRow.uQ, envelopeB0BudgetS1k, envelopeB0HighBudgetS1k]

/-- Rosser's upper count at T0, with rational room for the first-band row budgets. -/
private theorem countMain_add_remainder_at_T0_le :
    countMain 1132491 + countRemainder 1132491 ≤ 2001100 := by
  have hlog := log_ratio_le_of_exp_series (T := 1132491) (k := 12) (f := 0.1021)
    (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  exact (countMain_add_remainder_le_of_log (by norm_num) (by norm_num) (by norm_num) hlog).trans (by norm_num)

/-- The two first-band leaves from the same count bound on all twenty rows.
CONDITIONAL ON the verified height and Rosser count in Theorem 3.2. -/
theorem endpoint_sigma0_le_budget {r : PrintedRow} (hr : r ∈ tableTwo)
    (hRH : VerifiedHeight 1132491) (hCount : RosserCountBound)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 1132491),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤
      if r.logIndex ≤ 57 then envelopeB0BudgetS1k r.logIndex else envelopeB0HighBudgetS1k r.logIndex := by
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
  exact (low_height_smoothing_sum_le hδ.le hu hX hRH hc s).trans (low_height_count_bound_le_budget hr)

/-- The third band bound of displays 2.57 and 2.58, with the actual derivative factor.
CONDITIONAL ON the verified height and Rosser count in Theorem 3.2. -/
theorem sigma2_smoothing_sum_le {m : ℕ} {δ u X T : ℝ}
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
        · simp [F, hp])).trans (Task399.power_interval hm hT hTH hCount)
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
    _ ≤ 2 * (c * zeroS2 m T) := sum_abs_ordinate_le (fun y => T < y ∧ y ≤ 30610000000) s _
      (zeroSummand_conj hδ.le) hcount
    _ = _ := by dsimp only [c]; ring

/-- The exact logarithmic polynomial for S1 on page 12 after display 3.7. -/
theorem zeroS1_eq_log_polynomial {T : ℝ} (hT : 0 < T) :
    let A := 1 / (2 * π) + countQ 1132491
    zeroS1 T = A / 2 * Real.log T ^ 2 - A * Real.log (2 * π) * Real.log T +
      A * (-(Real.log 1132491) ^ 2 / 2 + Real.log 1132491 * Real.log (2 * π)) +
        2 * countRemainder 1132491 / 1132491 := by
  have hT0 : (0 : ℝ) < 1132491 := by norm_num
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have hmul : 0 < T * 1132491 := mul_pos hT hT0
  dsimp only
  unfold zeroS1
  rw [Real.log_div hT.ne' hT0.ne', Real.log_div (Real.sqrt_pos.mpr hmul).ne' hπ.ne',
    Real.log_sqrt hmul.le, Real.log_mul hT.ne' hT0.ne']
  ring

/-- Finite counts in the middle band of display 2.54 from the difference of inclusive counts. -/
private theorem count_ordinate_window_le {U V : ℝ} (hUV : U ≤ V)
    (w : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
    (hw : ∀ ρ ∈ w, 0 < (ρ : ℂ).im ∧ U < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ V) :
    ∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) ≤
      Task399.inclusiveCount V - Task399.inclusiveCount U := by
  let F (T : ℝ) (ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) : ℝ :=
    if 0 < (ρ : ℂ).im then (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
      (if (ρ : ℂ).im ≤ T then 1 else 0) else 0
  have hF (T : ℝ) : Summable (F T) := Task399.inclusiveCount_summable T
  have hsub := (hF V).sub (hF U)
  have hnonneg (ρ) : 0 ≤ F V ρ - F U ρ := by
    dsimp [F]
    split_ifs with _ hV hU hU
    · simp
    · simp
    · exact (hV (hU.trans hUV)).elim
    · simp
    · simp
  calc
    _ = ∑ ρ ∈ w, (F V ρ - F U ρ) := by
      apply Finset.sum_congr rfl
      intro ρ hρ
      obtain ⟨hp, hlo, hhi⟩ := hw ρ hρ
      simp [F, hp, not_le.mpr hlo, hhi]
    _ ≤ ∑' ρ, (F V ρ - F U ρ) := hsub.sum_le_tsum w (fun ρ _ => hnonneg ρ)
    _ = _ := (hF V).tsum_sub (hF U)

/-- The count choice in display 2.55 for the middle band in display 2.56.
CONDITIONAL ON the verified height. -/
theorem middle_height_smoothing_sum_le {m : ℕ} {δ u X U V : ℝ}
    (hδ : 0 ≤ δ) (hu : 0 < u) (hX : 0 ≤ X) (hUV : U ≤ V)
    (hRH : VerifiedHeight V)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => U < |ρ.1.im| ∧ |ρ.1.im| ≤ V), zeroSummand m δ u X ρ ≤
      4 * (1 + δ / 2) / (Real.exp (u / 2) + 1) *
        (Task399.inclusiveCount V - Task399.inclusiveCount U) * X ^ (-(1 / 2) : ℝ) := by
  classical
  let c := 2 * (1 + δ / 2) / (Real.exp (u / 2) + 1) * X ^ (-(1 / 2) : ℝ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hb (w : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
      (hw : ∀ ρ ∈ w, 0 < (ρ : ℂ).im ∧ U < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ V) :
      ∑ ρ ∈ w, zeroSummand m δ u X ρ ≤ c * (Task399.inclusiveCount V - Task399.inclusiveCount U) := by
    calc
      _ ≤ ∑ ρ ∈ w, c * (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := by
        apply Finset.sum_le_sum
        intro ρ hρ
        obtain ⟨hpos, _, hhi⟩ := hw ρ hρ
        have hre := hRH ρ ρ.2.1 ρ.2.2.1.le ρ.2.2.2.le hpos.le hhi
        have hG := smoothingG_norm_half m hδ hu hre
        have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2) := by norm_num
        simp only [zeroSummand, hre, hexp]
        calc
          _ ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
              (2 * (1 + δ / 2) / (Real.exp (u / 2) + 1)) * X ^ (-(1 / 2) : ℝ) := by gcongr
          _ = _ := by dsimp only [c]; ring
      _ = c * ∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (count_ordinate_window_le hUV w hw) hc
  calc
    _ ≤ 2 * (c * (Task399.inclusiveCount V - Task399.inclusiveCount U)) :=
      sum_abs_ordinate_le (fun y => U < y ∧ y ≤ V) s _ (zeroSummand_conj hδ) hb
    _ = _ := by dsimp only [c]; ring

/-- A lower count at the left endpoint of display 2.54 that follows from the Rosser error. -/
private theorem countMain_sub_remainder_at_T0_ge :
    2001045 ≤ countMain 1132491 - countRemainder 1132491 := by
  let T : ℝ := 1132491
  have hπ := Real.pi_lt_d20.le
  have hlog : 12.10205 ≤ Real.log (T / (2 * π)) := by
    rw [Real.le_log_iff_exp_le (by dsimp [T]; positivity), le_div_iff₀ (by positivity)]
    have he12 : Real.exp 12 ≤ (2.7182818286 : ℝ) ^ 12 := by
      rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
      exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 12
    have hef : Real.exp 0.10205 ≤ 1.107438843 := by
      have h := (abs_le.mp (Real.exp_bound (x := (0.10205 : ℝ)) (by norm_num) (n := 8) (by norm_num))).2
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    rw [show (12.10205 : ℝ) = 12 + 0.10205 by norm_num, Real.exp_add]
    calc
      _ ≤ (2.7182818286 : ℝ) ^ 12 * 1.107438843 * (2 * 3.14159265358979323847) := by gcongr
      _ ≤ T := by norm_num [T]
  have hL : Real.log T ≤ 14 := by
    rw [Real.log_le_iff_le_exp (by norm_num [T]),
      show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
    exact (by norm_num [T] : T ≤ (2.7182818283 : ℝ) ^ 14).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
  have hLL : Real.log (Real.log T) ≤ 3 := by
    rw [Real.log_le_iff_le_exp (Real.log_pos (by norm_num [T])),
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
    exact hL.trans ((by norm_num : (14 : ℝ) ≤ 2.7 ^ 3).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _))
  change 2001045 ≤ countMain T - countRemainder T
  unfold countMain countRemainder
  have hp : T / (2 * 3.14159265358979323847) * (12.10205 - 1) ≤ T / (2 * π) * (Real.log (T / (2 * π)) - 1) := by
    apply mul_le_mul _ (sub_le_sub_right hlog 1) (by norm_num) (by dsimp [T]; positivity)
    exact div_le_div_of_nonneg_left (by norm_num [T]) (by positivity) (by linarith)
  norm_num [T] at hp
  linarith

set_option maxHeartbeats 5000000 in
/-- The Rosser count difference in display 2.54 fits all twenty middle-band budgets.
CONDITIONAL ON the verified height and Rosser count. -/
theorem endpoint_sigma1_le_budget {r : PrintedRow} (hr : r ∈ tableTwo)
    (hRH : VerifiedHeight (r.height : ℝ)) (hCount : RosserCountBound)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => 1132491 < |ρ.1.im| ∧ |ρ.1.im| ≤ (r.height : ℝ)),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤
      if r.logIndex ≤ 57 then envelopeB1BudgetS1k r.logIndex else envelopeB1HighBudgetS1k r.logIndex := by
  obtain ⟨hδ, hu, _⟩ := row_reals_S10f hr
  have hx : 0 ≤ rowEndpointX r := by
    unfold rowEndpointX PrintedRow.threshold
    split_ifs
    · have hbase : (0 : ℝ) ≤ evenBase := by norm_num [evenBase]
      positivity
    · positivity
  have ⟨_, _, _, _, _, _, hLo, hHi, _⟩ := tableTwo_parameters r hr
  have hlo : (1132491 : ℝ) ≤ r.height := by exact_mod_cast hLo.le
  have hhi : (r.height : ℝ) ≤ 30610000000 := by exact_mod_cast hHi.le
  have hT : (2 : ℝ) ≤ r.height := by linarith
  have hI0 := (abs_le.mp (Task399.inclusive_rosser_bound hCount (T := 1132491) (by norm_num))).1
  have hI1 := (abs_le.mp (Task399.inclusive_rosser_bound hCount (T := (r.height : ℝ)) hT)).2
  have hD : Task399.inclusiveCount (r.height : ℝ) - Task399.inclusiveCount 1132491 ≤
      countMain (r.height : ℝ) + countRemainder (r.height : ℝ) - 2001045 := by
    linarith [countMain_sub_remainder_at_T0_ge]
  have hfirst := middle_height_smoothing_sum_le hδ.le hu hx hlo hRH (m := r.m) s
  let A : ℝ := 2 * (1 + (r.deltaQ : ℝ) / 2) ^ 2 / (1 - (r.uQ : ℝ) / 2) *
    (if r.logIndex = 0 then 1 / 2000000000 else (0.60653065975 : ℝ) ^ r.logIndex)
  have hA := endpoint_count_factor_le hr
  have hfac0 : 0 ≤ 4 * (1 + (r.deltaQ : ℝ) / 2) / (Real.exp ((r.uQ : ℝ) / 2) + 1) *
      rowEndpointX r ^ (-(1 / 2) : ℝ) := by positivity
  suffices ∃ c : ℝ, 17 ≤ c ∧ Real.log ((r.height : ℝ) / (2 * π)) ≤ c ∧
      A * ((r.height : ℝ) / (2 * 3.14159265358979323846) * (c - 1) + 7 / 8 + 8 - 2001045) ≤
        if r.logIndex ≤ 57 then envelopeB1BudgetS1k r.logIndex else envelopeB1HighBudgetS1k r.logIndex by
    obtain ⟨c, hc, hcLog, hnum⟩ := this
    have hcount := countMain_add_remainder_le_of_log hT hhi (by linarith) hcLog
    have hR0 : 0 ≤ (r.height : ℝ) / (2 * 3.14159265358979323846) * (c - 1) + 7 / 8 + 8 - 2001045 := by
      have hRat : (170000 : ℝ) ≤ (r.height : ℝ) / (2 * 3.14159265358979323846) := by
        rw [le_div_iff₀ (by norm_num)]
        linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hRat) (show 0 ≤ c - 17 by linarith)]
    refine hfirst.trans ?_
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_left (hD.trans (sub_le_sub_right hcount _)) hfac0).trans
      ((mul_le_mul_of_nonneg_right hA hR0).trans hnum)
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨17 + 0.585344446, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 17) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨17 + 0.652045450, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 17) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨18 + 0.168993406, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 18) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨18 + 0.658988521, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 18) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨19 + 0.135462588, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 19) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨19 + 0.576548929, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 19) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨20 + 0.050053574, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 20) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨20 + 0.574584524, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 20) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨21 + 0.021540595, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨21 + 0.403042019, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨21 + 0.666627876, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨21 + 0.791762856, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨21 + 0.851283137, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨21 + 0.868902668, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨21 + 0.891570046, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨21 + 0.892013800, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨21 + 0.905592143, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨21 + 0.905810032, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨21 + 0.906027968, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨21 + 0.931317081, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])

end LeanLab.KadiriLumley2014.Task92
