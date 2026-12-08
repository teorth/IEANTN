/-
P0059, Kadiri and Lumley 2014, arXiv 1407.7902v1, page 4 display 2.20, page 5 display 2.28,
page 6 Theorem 2.4, pages 8 and 9 displays 2.47, 2.59 and 2.60, page 9 Theorem 2.7 and page 13
Table 2. SPLIT of table_endpoint_budget_high from SPLIT_table_endpoint_budget.lean,
ROUTE BURST S10 burst-20261124, step tablehigh.

Theorem 2.4 a of the paper is stated for any verified height H. The paper takes Platt's
H = 3.061e10; at that H the corrected tail does not close rows 58, 59, 60 and 150. Here the
verified height of Platt and Trudgian 2021, H2 = 3e12, is used as a second instance of
Theorem 2.4 a. The zero sum zeroError is cut at both heights:
  zeros with absolute ordinate at most 3.061e10, on the line by Platt 2011, summed as in the
  sibling leaf endpoint_low_height_zero_sum;
  zeros with absolute ordinate in the interval from 3.061e10 to 3e12, on the line by Platt and
  Trudgian, bounded by display 2.28 at real part one half and the count of display 2.47;
  zeros above 3e12, bounded by display 2.59 with sigma0 = 1, that is display 2.28 and 2.47
  at H2 with the trivial factor X^(beta - 1) at most 1, with no zero density input.
Uncertified mpmath values at the row endpoint, point iii of the 2026-11-15 falsifier, in units
of the factor (e^u - 1) X of the right side:
  row, budget before zero sum, zeros to 3.061e10, zeros 3.061e10 to 3e12 bound, above 3e12 bound
  58  0.0639936  0.00968638  1.5e-14  2.4e-123
  59  0.0479281  0.00587643  8.9e-15  2.4e-123
  60  0.0414753  0.00356505  5.5e-15  2.4e-123
  150 0.0180448  1.0e-22     2.3e-34  3.8e-129
The budgets below round each value up at the fifth decimal and add 1e-5, and the two upper
ranges get 1e-5 each. Remaining margins 0.05427, 0.04201, 0.03787, 0.01801.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.SPLIT_table_endpoint_budget
import LeanLab.KadiriLumley2014.GIterated92

namespace LeanLab.KadiriLumley2014.Task92
open Real Set MeasureTheory
open Task64
open scoped ComplexConjugate

/-- Per row budget for the zeros of ordinate at most H = 3.061e10 on the four rows 58, 59, 60
and 150 of Table 2 on page 13, display 2.20 route; data only, from the uncertified falsifier
values notes/burst-20261115/scripts/actualzeros_rows/row_16.json to row_19.json. -/
noncomputable def highRowLowZeroBudgetS10 : ℕ → ℝ
  | 58 => 0.00970 | 59 => 0.00589 | 60 => 0.00358 | 150 => 0.00002
  | _ => 0

/-- Page 5 equation 2.23 combined with display 2.28 at k = 0: the exponential quotient
contributes at most (exp (u sigma) + 1) / Im s and the weight transform at most 1 + delta / 2
for 0 < sigma <= 1, so the smoothing transform G of display 2.17 has one power of decay in the
ordinate. This is the k = 0 case of the ordinate decay the three zero-sum leaves need; the
general k case is the display 2.28 factor of SPLIT_endpoint_mid_height_zero_sum_high. -/
private theorem smoothingG_norm_im_S10h (m : ℕ) {δ u : ℝ} (hδ : 0 ≤ δ) (hu : 0 < u)
    {s : ℂ} (hσ0 : 0 < s.re) (hσ1 : s.re ≤ 1) (hτ : 0 < s.im) :
    ‖smoothingG m δ u s‖ ≤
      (1 + δ / 2) * (Real.exp u + 1) / ((Real.exp u - 1) * s.im) := by
  have he : 0 < Real.exp u - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  have hq := exp_quotient_norm_im (s := s) (u := u) hτ
  have hσe : Real.exp (u * s.re) ≤ Real.exp u :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hq2 : ‖(Complex.exp (s * u) - 1) / s‖ ≤ (Real.exp u + 1) / s.im := by
    refine hq.trans ?_
    apply div_le_div_of_nonneg_right _ hτ.le
    linarith
  have hw := weightTransform_norm_le m hδ hσ0 hσ1
  unfold smoothingG
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos he]
  have hdiv : ‖(Complex.exp (s * u) - 1) / s‖ / (Real.exp u - 1) ≤
      ((Real.exp u + 1) / s.im) / (Real.exp u - 1) :=
    div_le_div_of_nonneg_right hq2 he.le
  calc ‖(Complex.exp (s * u) - 1) / s‖ / (Real.exp u - 1) *
        ‖weightTransform m δ (s : ℂ)‖
      ≤ ((Real.exp u + 1) / s.im) / (Real.exp u - 1) * (1 + δ / 2) :=
        mul_le_mul hdiv hw (norm_nonneg _) (by positivity)
    _ = (1 + δ / 2) * (Real.exp u + 1) / ((Real.exp u - 1) * s.im) := by
        field_simp

/-- Page 9 display 2.59 with sigma0 = 1: at an endpoint X at least one and a zero of real part
below one, the trivial factor X ^ (beta - 1) of display 2.28 is at most one, so the absolute
zero term is at most its multiplicity times the smoothing transform. This is the step that
makes the range above the verified height need no zero density input. -/
private theorem zeroSummand_le_order_norm_S10h (m : ℕ) (δ u : ℝ) {X : ℝ} (hX : 1 ≤ X)
    (ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    zeroSummand m δ u X ρ ≤
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * ‖smoothingG m δ u (ρ : ℂ)‖ := by
  have hr : X ^ ((ρ : ℂ).re - 1) ≤ 1 := by
    have h := Real.rpow_le_rpow_of_exponent_le hX
      (show (ρ : ℂ).re - 1 ≤ (0 : ℝ) by linarith [ρ.property.2.2])
    simpa using h
  have h0 : (0 : ℝ) ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * ‖smoothingG m δ u (ρ : ℂ)‖ :=
    by positivity
  unfold zeroSummand
  simpa using mul_le_mul_of_nonneg_left hr h0

/-- The weight transform commutes with conjugation for nonnegative delta, private copy of the
input in Conjugation301 so that these helpers need no new import. -/
private theorem weightTransform_conj_S10t (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℂ) :
    weightTransform m δ (conj s) = conj (weightTransform m δ s) := by
  unfold weightTransform
  rw [map_div₀, Complex.conj_ofReal, ← intervalIntegral.intervalIntegral_conj]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  have hb : 0 < 1 + δ * t := by nlinarith [ht.1]
  have harg : (((1 + δ * t : ℝ) : ℂ)).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hb.le]
    exact Real.pi_ne_zero.symm
  dsimp only
  rw [Complex.cpow_conj _ _ harg, Complex.conj_ofReal, map_mul, Complex.conj_ofReal]

/-- The smoothing transform commutes with conjugation, including at zero u. -/
private theorem smoothingG_conj_S10t (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (u : ℝ) (s : ℂ) :
    smoothingG m δ u (conj s) = conj (smoothingG m δ u s) := by
  have he : Complex.exp (conj s * (u : ℂ)) = conj (Complex.exp (s * u)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp
  unfold smoothingG
  rw [weightTransform_conj_S10t m hδ s, he]
  simp [-Complex.ofReal_exp]

/-- The two norms of a conjugate pair of smoothing transforms agree. -/
private theorem smoothingG_norm_conj_S10t (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (u : ℝ) (s : ℂ) :
    ‖smoothingG m δ u (conj s)‖ = ‖smoothingG m δ u s‖ := by
  rw [smoothingG_conj_S10t m hδ u s, Complex.norm_conj]

/-- The higher factor of the paper's weight is nonnegative. -/
private theorem lambdaHigher_nonneg_S10t (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (0 : ℝ) ≤ lambdaHigher m δ := by
  have h1 : (1 : ℝ) ≤ 1 + δ := by linarith
  have h2 : (1 : ℝ) ≤ (1 + δ) ^ (2 * m + 3) := one_le_pow₀ h1
  have hA : (0 : ℝ) ≤ ((1 + δ) ^ (2 * m + 3) - 1) / (δ * (2 * m + 3)) :=
    div_nonneg (by linarith) (by positivity)
  unfold lambdaHigher
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity)) (by positivity)

/-- The weight transform of the paper's polynomial weight with m + 1 integrations by parts
decays with one extra power of the ordinate. -/
private theorem smoothingG_decay_im_S10t (m : ℕ) {δ u : ℝ} (hδ : 0 < δ) (hu : 0 < u)
    {s : ℂ} (hσ : 0 < s.re) (hσ1 : s.re ≤ 1) (hτ : 0 < s.im) :
    ‖smoothingG m δ u s‖ ≤
      lambdaHigher m δ * (Real.exp u + 1) / ((Real.exp u - 1) * δ ^ m * s.im ^ (m + 1)) := by
  have he : 0 < Real.exp u - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  have hF : 0 ≤ lambdaHigher m δ := lambdaHigher_nonneg_S10t m hδ
  refine (smoothingG_norm_higher_im m hδ hu hσ hσ1 hτ).trans ?_
  have hle1 : higherFactor m δ ≤ lambdaHigher m δ := higher_factor_bound m hδ
  have hexp : Real.exp (u * s.re) ≤ Real.exp u := Real.exp_le_exp.mpr (by nlinarith)
  have hnum : Real.exp (u * s.re) + 1 ≤ Real.exp u + 1 := by linarith
  have hD : 0 ≤ (Real.exp u - 1) * δ ^ m * s.im ^ (m + 1) := by positivity
  apply div_le_div_of_nonneg_right _ hD
  exact mul_le_mul hle1 hnum (by positivity) (by linarith [Real.exp_pos (u * s.re)])

/-- Display 2.28 with the m-fold decay at either sign of the ordinate, the trivial factor
X ^ (beta - 1) at most one for X at least one, and the rank bounded by lambdaHigher. -/
private theorem zeroSummand_le_top_S10t (m : ℕ) {δ u X T : ℝ} (hδ : 0 < δ) (hu : 0 < u)
    (hX : 1 ≤ X) (hT : 1 ≤ T)
    (ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) (hγ : T ≤ |ρ.1.im|) :
    zeroSummand m δ u X ρ ≤
      lambdaHigher m δ * (Real.exp u + 1) / ((Real.exp u - 1) * δ ^ m) *
        ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (m + 1)) := by
  have hγ0 : 0 < |ρ.1.im| := lt_of_lt_of_le (by linarith) hγ
  have hδle : (0 : ℝ) ≤ δ := hδ.le
  have hF : 0 ≤ lambdaHigher m δ := lambdaHigher_nonneg_S10t m hδ
  have key : ∀ s : ℂ, 0 < s.re → s.re < 1 → 0 < s.im →
      ‖smoothingG m δ u s‖ ≤ lambdaHigher m δ * (Real.exp u + 1) /
        ((Real.exp u - 1) * δ ^ m * s.im ^ (m + 1)) :=
    fun s h1 h2 h3 => smoothingG_decay_im_S10t m hδ hu h1 h2.le h3
  have hG : ‖smoothingG m δ u (ρ : ℂ)‖ ≤ lambdaHigher m δ * (Real.exp u + 1) /
      ((Real.exp u - 1) * δ ^ m * |ρ.1.im| ^ (m + 1)) := by
    rcases lt_or_gt_of_ne (abs_pos.mp hγ0) with hneg | hpos
    · have hc := key (conj (ρ : ℂ)) (by simpa using ρ.2.2.1) (by simpa using ρ.2.2.2)
        (by simpa using hneg)
      rw [smoothingG_norm_conj_S10t m hδle u (ρ : ℂ)] at hc
      rw [abs_of_neg hneg]
      simpa using hc
    · rw [abs_of_pos hpos]
      exact key (ρ : ℂ) ρ.2.2.1 ρ.2.2.2 hpos
  have hXp : X ^ ((ρ : ℂ).re - 1) ≤ 1 := by
    have h0 : (ρ : ℂ).re - 1 ≤ 0 := by linarith [ρ.2.2.2]
    have := Real.rpow_le_rpow_of_exponent_le hX h0
    simpa using this
  have hmult : (0 : ℝ) ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := by positivity
  have hD : 0 ≤ (Real.exp u - 1) * δ ^ m * |ρ.1.im| ^ (m + 1) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hu.le)) (pow_nonneg hδ.le _))
      (pow_nonneg (abs_nonneg _) _)
  have hB0 : 0 ≤ lambdaHigher m δ * (Real.exp u + 1) /
      ((Real.exp u - 1) * δ ^ m * |ρ.1.im| ^ (m + 1)) :=
    div_nonneg (mul_nonneg hF (by positivity)) hD
  unfold zeroSummand
  calc (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * ‖smoothingG m δ u (ρ : ℂ)‖ *
        X ^ ((ρ : ℂ).re - 1)
      ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
          (lambdaHigher m δ * (Real.exp u + 1) /
            ((Real.exp u - 1) * δ ^ m * |ρ.1.im| ^ (m + 1))) * 1 := by
        gcongr
    _ = lambdaHigher m δ * (Real.exp u + 1) / ((Real.exp u - 1) * δ ^ m) *
          ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (m + 1)) := by
        have hγp : |ρ.1.im| ^ (m + 1) ≠ 0 := by positivity
        have hδm : δ ^ m ≠ 0 := by positivity
        have he : Real.exp u - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)).ne'
        field_simp

/-- The alternative formula of zeta written as the leading term plus an error controlled by the
integral of u ^ (-Re s - 1), valid without the cut at one. -/
private theorem zeta_alt_error_S10t {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s - (1 + 1 / (s - 1))‖ ≤ ‖s‖ / s.re := by
  have domBound {x : ℝ} (hu : x ∈ Ioi 1) : |Int.fract x| * ‖(x : ℂ) ^ (-s - 1)‖
      ≤ x ^ (-s.re - 1) := by
    rw [mem_Ioi] at hu
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Int.abs_fract]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _) (Int.fract_lt_one x).le
  have domIntegral : Integrable (fun x : ℝ => x ^ (-s.re - 1)) (volume.restrict (Set.Ioi 1)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hnormInt : Integrable
      (fun a : ℝ => ‖(↑(Int.fract a) : ℂ) * (a : ℂ) ^ (-s - 1)‖)
      (volume.restrict (Set.Ioi 1)) := by
    refine domIntegral.mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      simpa [norm_mul, Complex.norm_real] using domBound hx
  have hint : ‖∫ (u : ℝ) in Ioi 1, (↑(Int.fract u) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤ 1 / s.re := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    have hI := integral_Ioi_rpow_of_lt (a := -s.re - 1) (by linarith) one_pos
    simp only [sub_add_cancel, Real.one_rpow, neg_div_neg_eq] at hI
    rw [← hI]
    refine integral_mono_ae hnormInt domIntegral ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa [norm_mul, Complex.norm_real] using domBound hx
  have hmul : ‖s * ∫ (u : ℝ) in Ioi 1, (↑(Int.fract u) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤
      ‖s‖ / s.re := by
    rw [norm_mul, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hint (norm_nonneg _)
  rw [ZetaAltFormula hs hs1, riemannZeta1]
  have hsub : (1 + 1 / (s - 1) - s * ∫ (u : ℝ) in Ioi 1, (↑(Int.fract u) : ℂ) * (u : ℂ) ^ (-s - 1))
      - (1 + 1 / (s - 1)) =
      -(s * ∫ (u : ℝ) in Ioi 1, (↑(Int.fract u) : ℂ) * (u : ℂ) ^ (-s - 1)) := by
    ring
  rw [hsub, norm_neg]
  exact hmul

/-- The value at three halves is at most four. -/
private theorem zeta_three_halves_le_S10t : ‖riemannZeta (3 / 2)‖ ≤ 4 := by
  have hs : (0 : ℝ) < ((3 / 2 : ℂ)).re := by norm_num
  have hs1 : (3 / 2 : ℂ) ≠ 1 := by norm_num
  have h := zeta_alt_error_S10t hs hs1
  have hlead : ‖1 + 1 / ((3 / 2 : ℂ) - 1)‖ ≤ 3 := by
    have hval : (1 : ℂ) + 1 / ((3 / 2 : ℂ) - 1) = 3 := by norm_num
    rw [hval]
    norm_num
  have hsecond : ‖(3 / 2 : ℂ)‖ / ((3 / 2 : ℂ)).re ≤ 1 := by
    have h1 : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by
      rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    have h2 : ((3 / 2 : ℂ)).re = 3 / 2 := by norm_num
    rw [h1, h2]
    norm_num
  have hsplit : riemannZeta (3 / 2) =
      (riemannZeta (3 / 2) - (1 + 1 / ((3 / 2 : ℂ) - 1))) + (1 + 1 / ((3 / 2 : ℂ) - 1)) := by
    ring
  rw [hsplit]
  calc ‖(riemannZeta (3 / 2) - (1 + 1 / ((3 / 2 : ℂ) - 1))) + (1 + 1 / ((3 / 2 : ℂ) - 1))‖
      ≤ ‖riemannZeta (3 / 2) - (1 + 1 / ((3 / 2 : ℂ) - 1))‖ + ‖1 + 1 / ((3 / 2 : ℂ) - 1)‖ :=
        norm_add_le _ _
    _ ≤ 1 + 3 := add_le_add (h.trans hsecond) hlead
    _ = 4 := by norm_num

/-- The value at three is at least one half. -/
private theorem zeta_three_norm_ge_S10t : (1 / 2 : ℝ) ≤ ‖riemannZeta 3‖ := by
  have hs : (0 : ℝ) < ((3 : ℂ)).re := by norm_num
  have hs1 : (3 : ℂ) ≠ 1 := by norm_num
  have h := zeta_alt_error_S10t hs hs1
  have hlead : ‖1 + 1 / ((3 : ℂ) - 1)‖ = 3 / 2 := by
    have hval : (1 : ℂ) + 1 / ((3 : ℂ) - 1) = 3 / 2 := by norm_num
    rw [hval]
    norm_num
  have hsecond : ‖(3 : ℂ)‖ / ((3 : ℂ)).re ≤ 1 := by
    have h1 : ‖(3 : ℂ)‖ = 3 := by
      rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have h2 : ((3 : ℂ)).re = 3 := by norm_num
    rw [h1, h2]
    norm_num
  have hsplit : riemannZeta 3 =
      (riemannZeta 3 - (1 + 1 / ((3 : ℂ) - 1))) + (1 + 1 / ((3 : ℂ) - 1)) := by
    ring
  have hge : ‖1 + 1 / ((3 : ℂ) - 1)‖ ≤
      ‖riemannZeta 3‖ + ‖riemannZeta 3 - (1 + 1 / ((3 : ℂ) - 1))‖ := by
    have hh := norm_sub_le (riemannZeta 3) (riemannZeta 3 - (1 + 1 / ((3 : ℂ) - 1)))
    rwa [show riemannZeta 3 - (riemannZeta 3 - (1 + 1 / ((3 : ℂ) - 1))) =
      1 + 1 / ((3 : ℂ) - 1) by ring] at hh
  linarith [h.trans hsecond, hge]

/-- The positive constant of the Jensen window is at least one tenth. -/
private theorem m0_ge_S10t : (1 / 10 : ℝ) ≤ LeanLab.PNTPort.ZetaZeros.m0 := by
  unfold LeanLab.PNTPort.ZetaZeros.m0
  rw [norm_div]
  have hden : (0 : ℝ) < ‖riemannZeta (3 / 2)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
  rw [le_div_iff₀ hden]
  nlinarith [zeta_three_norm_ge_S10t, zeta_three_halves_le_S10t,
    norm_nonneg (riemannZeta (3 / 2))]

/-- Explicit Jensen window count on the right half of the strip: the zeros of zeta with real part
at least one half within two fifths of the height t, with multiplicity, number at most forty times
the logarithm of the height. -/
private theorem window_count_S10t (t : ℝ) (ht : 3 ≤ |t|) (v : Finset ℂ)
    (hv : ∀ ρ ∈ v, ρ ∈ LeanLab.PNTPort.ZetaZeros.ZW t) :
    ∑ ρ ∈ v, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ 40 * Real.log |t| := by
  classical
  have hfinZ : (SetOfZeros (11 / 15) (LeanLab.PNTPort.ZetaZeros.fz t)).Finite :=
    finiteSetOfZeros_mono (by norm_num : (11 / 15 : ℝ) < 1)
      (LeanLab.PNTPort.ZetaZeros.fz_finite_zeros ht)
  have hfin : (LeanLab.PNTPort.ZetaZeros.ZW t).Finite := by
    apply (hfinZ.image (LeanLab.PNTPort.ZetaZeros.aff t)).subset
    intro ρ hρ
    exact ⟨LeanLab.PNTPort.ZetaZeros.affInv t ρ,
      LeanLab.PNTPort.ZetaZeros.affInv_mem ht hρ, LeanLab.PNTPort.ZetaZeros.aff_affInv t ρ⟩
  have hsub0 : v ⊆ hfin.toFinset := by
    intro ρ hρ
    rw [Set.Finite.mem_toFinset]
    exact hv ρ hρ
  have hinj : Set.InjOn (LeanLab.PNTPort.ZetaZeros.affInv t) (hfin.toFinset : Set ℂ) := by
    intro a _ b _ hab
    have h := congr_arg (LeanLab.PNTPort.ZetaZeros.aff t) hab
    rwa [LeanLab.PNTPort.ZetaZeros.aff_affInv, LeanLab.PNTPort.ZetaZeros.aff_affInv] at h
  have hsub1 : hfin.toFinset.image (LeanLab.PNTPort.ZetaZeros.affInv t) ⊆ hfinZ.toFinset := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨ρ, hρ, rfl⟩ := hz
    rw [Set.Finite.mem_toFinset] at hρ ⊢
    exact LeanLab.PNTPort.ZetaZeros.affInv_mem ht hρ
  have hsum : (∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ)) =
      ∑ z ∈ hfin.toFinset.image (LeanLab.PNTPort.ZetaZeros.affInv t),
        (analyticOrderNatAt (LeanLab.PNTPort.ZetaZeros.fz t) z : ℝ) := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ
    have hm := (LeanLab.PNTPort.ZetaZeros.affInv_mem ht hρ).1
    rw [LeanLab.PNTPort.ZetaZeros.ord_fz ht (by linarith),
      LeanLab.PNTPort.ZetaZeros.aff_affInv]
  have hstep1 : (∑ ρ ∈ v, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
      ∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub0 (fun _ _ _ => Nat.cast_nonneg _)
  have hstep2 : (∑ z ∈ hfin.toFinset.image (LeanLab.PNTPort.ZetaZeros.affInv t),
      (analyticOrderNatAt (LeanLab.PNTPort.ZetaZeros.fz t) z : ℝ)) ≤
      ∑ z ∈ hfinZ.toFinset, (analyticOrderNatAt (LeanLab.PNTPort.ZetaZeros.fz t) z : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ => Nat.cast_nonneg _)
  have hstep3 := LeanLab.PNTPort.ZetaZeros.fz_count ht
  have ht0 : (0 : ℝ) < |t| := by linarith
  have hm0pos : (0 : ℝ) < LeanLab.PNTPort.ZetaZeros.m0 := LeanLab.PNTPort.ZetaZeros.m0_pos
  have hm0 : (1 / 10 : ℝ) ≤ LeanLab.PNTPort.ZetaZeros.m0 := m0_ge_S10t
  have hB : LeanLab.PNTPort.ZetaZeros.Bz t ≤ |t| * 410 := by
    unfold LeanLab.PNTPort.ZetaZeros.Bz
    rw [div_le_iff₀ hm0pos]
    nlinarith [abs_nonneg t, ht, hm0, ht0]
  have hB0 : (0 : ℝ) < LeanLab.PNTPort.ZetaZeros.Bz t := by
    unfold LeanLab.PNTPort.ZetaZeros.Bz
    positivity
  have hlog410 : Real.log 410 ≤ 7 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h7]
    have h27 : (410 : ℝ) ≤ (2.7 : ℝ) ^ 7 := by norm_num
    calc (410 : ℝ) ≤ (2.7 : ℝ) ^ 7 := h27
      _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7) h1 7
  have hlogB : Real.log (LeanLab.PNTPort.ZetaZeros.Bz t) ≤ Real.log |t| + 7 := by
    calc Real.log (LeanLab.PNTPort.ZetaZeros.Bz t) ≤ Real.log (|t| * 410) :=
          Real.log_le_log hB0 hB
      _ = Real.log |t| + Real.log 410 := Real.log_mul ht0.ne' (by norm_num)
      _ ≤ Real.log |t| + 7 := by linarith
  have hl22 : (7 / 29 : ℝ) ≤ Real.log (29 / 22) := by
    have h1 : Real.log (22 / 29) ≤ 22 / 29 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    have h2 : Real.log (29 / 22) = -Real.log (22 / 29) := by
      rw [← Real.log_inv]
      norm_num
    linarith
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    have h := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3)
    rwa [Real.log_exp] at h
  have hlt : Real.log 3 ≤ Real.log |t| := Real.log_le_log (by norm_num) ht
  refine hstep1.trans ?_
  rw [hsum]
  refine hstep2.trans ?_
  refine hstep3.trans ?_
  have hnonneg : (0 : ℝ) ≤ Real.log |t| + 7 := by
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)]
  have hl22pos : (0 : ℝ) < Real.log (29 / 22) := lt_of_lt_of_le (by norm_num) hl22
  refine (div_le_div_of_nonneg_right hlogB hl22pos.le).trans ?_
  refine (div_le_div_of_nonneg_left hnonneg (by norm_num : (0 : ℝ) < 7 / 29) hl22).trans ?_
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 7 / 29)]
  nlinarith [hlt, hlog3]

/-- The zeros of zeta in the window about t, on both halves of the strip, with multiplicity,
number at most a hundred times the logarithm of the height. -/
private theorem window_count_all_S10t (t : ℝ) (ht : 3 ≤ |t|) (v : Finset ℂ)
    (hv : ∀ ρ ∈ v, ρ ∈ LeanLab.PNTPort.ZetaZeros.ZA t) :
    ∑ ρ ∈ v, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ 100 * Real.log |t| := by
  classical
  set f : ℂ → ℝ := fun ρ => (analyticOrderNatAt riemannZeta ρ : ℝ) with hf
  set vR := v.filter (fun ρ => ρ ∈ LeanLab.PNTPort.ZetaZeros.ZW t) with hvR
  set vL := v.filter (fun ρ => ¬ ρ ∈ LeanLab.PNTPort.ZetaZeros.ZW t) with hvL
  have hsplit : (∑ ρ ∈ vR, f ρ) + ∑ ρ ∈ vL, f ρ = ∑ ρ ∈ v, f ρ :=
    Finset.sum_filter_add_sum_filter_not v (fun ρ => ρ ∈ LeanLab.PNTPort.ZetaZeros.ZW t) f
  have hR : (∑ ρ ∈ vR, f ρ) ≤ 40 * Real.log |t| :=
    window_count_S10t t ht vR (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
  have hLmem : ∀ ρ ∈ vL, ρ ∈ LeanLab.PNTPort.ZetaZeros.ZL t := by
    intro ρ hρ
    have h1 : ρ ∈ v := (Finset.mem_filter.mp hρ).1
    have h2 : ¬ ρ ∈ LeanLab.PNTPort.ZetaZeros.ZW t := (Finset.mem_filter.mp hρ).2
    have h3 := hv ρ h1
    rw [LeanLab.PNTPort.ZetaZeros.ZA_eq] at h3
    rcases h3 with h | h
    · exact absurd h h2
    · exact h
  have hL : (∑ ρ ∈ vL, f ρ) ≤ 40 * Real.log |t| := by
    have hinj : Set.InjOn (fun ρ : ℂ => 1 - ρ) (vL : Set ℂ) := by
      intro a _ b _ hab
      simpa using hab
    have heq : (∑ z ∈ vL.image (fun ρ : ℂ => 1 - ρ), f z) = ∑ ρ ∈ vL, f ρ := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro ρ hρ
      have hZL := hLmem ρ hρ
      simp only [hf]
      rw [LeanLab.PNTPort.ZetaZeros.ord_one_sub
        (LeanLab.PNTPort.ZetaZeros.ZL_re_pos ht hZL) (by linarith [hZL.2.1])]
    rw [← heq]
    have hmem2 : ∀ z ∈ vL.image (fun ρ : ℂ => 1 - ρ),
        z ∈ LeanLab.PNTPort.ZetaZeros.ZW (-t) := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨ρ, hρ, rfl⟩ := hz
      exact LeanLab.PNTPort.ZetaZeros.ZL_map ht (hLmem ρ hρ)
    have hres := window_count_S10t (-t) (by rwa [abs_neg]) _ hmem2
    rwa [abs_neg] at hres
  rw [← hsplit]
  have hlog0 : (0 : ℝ) ≤ Real.log |t| := Real.log_nonneg (by linarith)
  linarith

/-- The same window count for the subtype of strip zeros. -/
private theorem strip_window_count_S10t (t : ℝ) (ht : 3 ≤ |t|)
    (w : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
    (hw : ∀ ρ ∈ w, |ρ.1.im - t| ≤ 2 / 5) :
    ∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) ≤ 100 * Real.log |t| := by
  classical
  have hstep : (∑ z ∈ w.image Subtype.val, (analyticOrderNatAt riemannZeta z : ℝ))
      = ∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := by
    refine Finset.sum_image ?_
    intro a _ b _ h
    exact Subtype.ext h
  rw [← hstep]
  refine window_count_all_S10t t ht _ (fun z hz => ?_)
  obtain ⟨ρ, hρ, hzeq⟩ := Finset.mem_image.mp hz
  rw [← hzeq]
  exact ⟨ρ.2.1, hw ρ hρ⟩

/-- The reciprocal power series over a shifted integer tail, by the integral test. -/
private theorem sum_Ico_inv_pow_le_S10t (m : ℕ) (hm : 2 ≤ m) (M : ℕ) :
    (∑ n ∈ Finset.Ico (3000000000000 - 1) (M - 1), (((n + 1 : ℕ)) : ℝ) ^ (-(m : ℝ)))
      ≤ 1 / (((3000000000000 - 1 : ℕ)) : ℝ) ^ (m - 1) := by
  classical
  set N : ℕ := 3000000000000 - 1 with hN
  have hNR : (0 : ℝ) < (N : ℝ) := by
    rw [hN]; norm_num
  have hmR : (1 : ℝ) < (m : ℝ) := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-(m : ℝ)))
      (Icc (N : ℝ) ((M - 1 : ℕ) : ℝ)) := by
    intro x hx y hy hxy
    have hx0 : 0 < x := lt_of_lt_of_le hNR hx.1
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    exact Real.rpow_le_rpow_of_nonpos hx0 hxy (by linarith)
  have hint : IntegrableOn (fun x : ℝ => x ^ (-(m : ℝ))) (Ioi (N : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith : -(m : ℝ) < -1) hNR
  have hnn : ∀ t ∈ Ioi (N : ℝ), 0 ≤ t ^ (-(m : ℝ)) := fun t ht =>
    Real.rpow_nonneg (by linarith [ht.out, hNR] : (0 : ℝ) ≤ t) _
  have hkey := hanti.sum_Ico_le_integral hint hnn
  refine hkey.trans ?_
  have hI := integral_Ioi_rpow_of_lt (a := -(m : ℝ)) (c := (N : ℝ))
    (by linarith : -(m : ℝ) < -1) hNR
  rw [hI]
  rw [show (-(m : ℝ)) + 1 = -((m : ℝ) - 1) by ring]
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hcast : (N : ℝ) ^ (-((m : ℝ) - 1)) = ((N : ℝ) ^ (m - 1))⁻¹ := by
    rw [Real.rpow_neg hNR.le]
    have hexp : ((m : ℝ) - 1) = ((m - 1 : ℕ) : ℝ) := by
      have h1 : 1 ≤ m := le_trans (by norm_num) hm
      push_cast [h1]
      ring
    rw [hexp, Real.rpow_natCast]
  rw [hcast]
  have hpos : (0 : ℝ) < ((N : ℝ) ^ (m - 1))⁻¹ := by positivity
  rw [neg_div_neg_eq]
  rw [div_le_iff₀ hm1]
  rw [inv_eq_one_div]
  have hm2 : (1 : ℝ) ≤ (m : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hpos2 : (0 : ℝ) < 1 / (N : ℝ) ^ (m - 1) := by positivity
  nlinarith [hpos2, hm2]

/-- The tail of the power weight above 3e12, by counting zeros in windows of width 4/5. Every
strip zero of absolute ordinate at least 3e12 lies in the window of width 4/5 centred at
+-(3e12 + 2/5 + (4/5) k) for its window index k, and a window carries at most 100 log of its
height zeros with multiplicity, so the weighted sum is at most 800 / (3e12 + (4/5) k) ^ m. -/
private theorem top_tail_fiber_S10t (m : ℕ)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
    (hγ : ∀ ρ ∈ s, (3000000000000 : ℝ) ≤ |ρ.1.im|) :
    ∑ ρ ∈ s, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (m + 1) ≤
      ∑ k ∈ s.image (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
          ⌊(|ρ.1.im| - 3000000000000) * (5 / 4)⌋₊),
        800 / ((3000000000000 : ℝ) + 4 / 5 * (k : ℝ)) ^ m := by
  classical
  set T : ℝ := 3000000000000 with hTdef
  set K : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} → ℕ :=
    fun ρ => ⌊(|ρ.1.im| - T) * (5 / 4)⌋₊ with hKdef
  have harg : ∀ ρ ∈ s, 0 ≤ (|ρ.1.im| - T) * (5 / 4) := by
    intro ρ hρ
    have h1 : T ≤ |ρ.1.im| := hγ ρ hρ
    nlinarith
  have hKr : ∀ ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1},
      ((K ρ : ℕ) : ℝ) = ((⌊(|ρ.1.im| - T) * (5 / 4)⌋₊ : ℕ) : ℝ) := by
    intro ρ
    rw [hKdef]
  have hlower : ∀ ρ ∈ s, T + 4 / 5 * (K ρ : ℝ) ≤ |ρ.1.im| := by
    intro ρ hρ
    have h1 := Nat.floor_le (harg ρ hρ)
    rw [hKr ρ]
    nlinarith
  have hupper : ∀ ρ ∈ s, |ρ.1.im| < T + 4 / 5 * ((K ρ : ℝ) + 1) := by
    intro ρ hρ
    have h1 := Nat.lt_floor_add_one ((|ρ.1.im| - T) * (5 / 4))
    rw [hKr ρ]
    nlinarith
  have hne : ∀ ρ ∈ s, ρ.1.im ≠ 0 := by
    intro ρ hρ h
    have h1 : T ≤ |ρ.1.im| := hγ ρ hρ
    rw [h] at h1
    simp at h1
    linarith
  have hwin : ∀ ρ ∈ s, |ρ.1.im - (if 0 < ρ.1.im then (T + 2 / 5 + 4 / 5 * (K ρ : ℝ))
      else -(T + 2 / 5 + 4 / 5 * (K ρ : ℝ)))| ≤ 2 / 5 := by
    intro ρ hρ
    have h1 := hlower ρ hρ
    have h2 := hupper ρ hρ
    by_cases hs : 0 < ρ.1.im
    · rw [if_pos hs, abs_le]
      constructor
      · have := abs_of_pos hs
        linarith
      · have := abs_of_pos hs
        linarith
    · rw [if_neg hs, abs_le]
      have hneg : ρ.1.im < 0 := lt_of_le_of_ne (le_of_not_gt hs) (hne ρ hρ)
      constructor
      · have := abs_of_neg hneg
        linarith
      · have := abs_of_neg hneg
        linarith
  rw [← Finset.sum_fiberwise_of_maps_to (t := s.image K) (g := K)
    (f := fun ρ => (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (m + 1))
    (fun ρ hρ => Finset.mem_image_of_mem K hρ)]
  refine Finset.sum_le_sum (fun k hk => ?_)
  obtain ⟨ρ₀, hρ₀s, hk₀⟩ := Finset.mem_image.mp hk
  set c : ℝ := T + 2 / 5 + 4 / 5 * (k : ℝ) with hcdef
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hcpos : 0 ≤ c := by rw [hcdef]; linarith
  have hc3 : (3 : ℝ) ≤ |c| := by
    rw [abs_of_nonneg hcpos, hcdef]
    linarith
  set w : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} :=
    s.filter (fun ρ => K ρ = k) with hwdef
  have hwsub : ∀ ρ ∈ w, ρ ∈ s := fun ρ hρ => (Finset.mem_filter.mp hρ).1
  have hwK : ∀ ρ ∈ w, K ρ = k := fun ρ hρ => (Finset.mem_filter.mp hρ).2
  set wp : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} :=
    w.filter (fun ρ => 0 < ρ.1.im) with hwpdef
  set wm : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} :=
    w.filter (fun ρ => ¬ 0 < ρ.1.im) with hwmdef
  have hsplit : (∑ ρ ∈ wp,
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (m + 1)) +
      ∑ ρ ∈ wm, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (m + 1) =
      ∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (m + 1) := by
    rw [hwpdef, hwmdef]
    exact Finset.sum_filter_add_sum_filter_not w (fun ρ => 0 < ρ.1.im)
      (fun ρ => (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (m + 1))
  have hcntp : (∑ ρ ∈ wp, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)) ≤
      100 * Real.log |c| := by
    refine strip_window_count_S10t c hc3 wp (fun ρ hρ => ?_)
    have h1 : ρ ∈ w := (Finset.mem_filter.mp hρ).1
    have h2 : 0 < ρ.1.im := (Finset.mem_filter.mp hρ).2
    have h3 := hwin ρ (hwsub ρ h1)
    rw [if_pos h2, hwK ρ h1] at h3
    simpa [hcdef] using h3
  have hcntm : (∑ ρ ∈ wm, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)) ≤
      100 * Real.log |c| := by
    suffices h : (∑ ρ ∈ wm, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)) ≤
        100 * Real.log |(-c)| by rwa [abs_neg] at h
    refine strip_window_count_S10t (-c) (by rwa [abs_neg]) wm (fun ρ hρ => ?_)
    have h1 : ρ ∈ w := (Finset.mem_filter.mp hρ).1
    have h2 : ¬ 0 < ρ.1.im := (Finset.mem_filter.mp hρ).2
    have h3 := hwin ρ (hwsub ρ h1)
    rw [if_neg h2, hwK ρ h1] at h3
    simpa [hcdef] using h3
  have hA : (0 : ℝ) < T + 4 / 5 * (k : ℝ) := by
    rw [hTdef]; linarith
  have hwgt : ∀ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (m + 1) ≤
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / (T + 4 / 5 * (k : ℝ)) ^ (m + 1) := by
    intro ρ hρ
    have h1 : T + 4 / 5 * (k : ℝ) ≤ |ρ.1.im| := by
      have := hlower ρ (hwsub ρ hρ)
      rwa [hwK ρ hρ] at this
    have ho : (0 : ℝ) ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := by positivity
    exact div_le_div_of_nonneg_left ho (pow_pos hA _) (pow_le_pow_left₀ hA.le h1 (m + 1))
  have hpf : (∑ ρ ∈ wp, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (m + 1)) ≤
      100 * Real.log |c| / (T + 4 / 5 * (k : ℝ)) ^ (m + 1) := by
    refine (Finset.sum_le_sum (fun ρ hρ => hwgt ρ (Finset.mem_filter.mp hρ).1)).trans ?_
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hcntp (by positivity)
  have hmf : (∑ ρ ∈ wm, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (m + 1)) ≤
      100 * Real.log |c| / (T + 4 / 5 * (k : ℝ)) ^ (m + 1) := by
    refine (Finset.sum_le_sum (fun ρ hρ => hwgt ρ (Finset.mem_filter.mp hρ).1)).trans ?_
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hcntm (by positivity)
  have hceq : |c| = c := abs_of_nonneg hcpos
  have hc2 : c ≤ 2 * (T + 4 / 5 * (k : ℝ)) := by
    rw [hcdef]; linarith
  have hlogc : Real.log |c| ≤ 2 * (T + 4 / 5 * (k : ℝ)) := by
    have hcp : 0 < |c| := by linarith
    have h1 : Real.log |c| ≤ |c| - 1 := Real.log_le_sub_one_of_pos hcp
    linarith
  have hfin : 100 * Real.log |c| / (T + 4 / 5 * (k : ℝ)) ^ (m + 1) +
      100 * Real.log |c| / (T + 4 / 5 * (k : ℝ)) ^ (m + 1) ≤
      800 / (T + 4 / 5 * (k : ℝ)) ^ m := by
    have h2 : 200 * Real.log |c| ≤ 400 * (T + 4 / 5 * (k : ℝ)) := by linarith
    have h3 : (T + 4 / 5 * (k : ℝ)) ^ (m + 1) =
        (T + 4 / 5 * (k : ℝ)) ^ m * (T + 4 / 5 * (k : ℝ)) := pow_succ _ m
    have h4 : (200 * Real.log |c|) / (T + 4 / 5 * (k : ℝ)) ^ (m + 1) ≤
        400 / (T + 4 / 5 * (k : ℝ)) ^ m := by
      rw [h3, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [h2, hA, pow_pos hA m]
    calc 100 * Real.log |c| / (T + 4 / 5 * (k : ℝ)) ^ (m + 1) +
        100 * Real.log |c| / (T + 4 / 5 * (k : ℝ)) ^ (m + 1)
        = (200 * Real.log |c|) / (T + 4 / 5 * (k : ℝ)) ^ (m + 1) := by ring
      _ ≤ 400 / (T + 4 / 5 * (k : ℝ)) ^ m := h4
      _ ≤ 800 / (T + 4 / 5 * (k : ℝ)) ^ m := by
          have h5 : (0 : ℝ) < (T + 4 / 5 * (k : ℝ)) ^ m := by positivity
          gcongr
          norm_num
  calc (∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (m + 1))
      = (∑ ρ ∈ wp, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (m + 1)) +
        ∑ ρ ∈ wm, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (m + 1) :=
        hsplit.symm
    _ ≤ 100 * Real.log |c| / (T + 4 / 5 * (k : ℝ)) ^ (m + 1) +
        100 * Real.log |c| / (T + 4 / 5 * (k : ℝ)) ^ (m + 1) := add_le_add hpf hmf
    _ ≤ 800 / (T + 4 / 5 * (k : ℝ)) ^ m := hfin

/-- The reciprocal power over a shifted integer tail, in natural powers. -/
private theorem sum_Ico_one_div_pow_S10t (m : ℕ) (hm : 2 ≤ m) (M : ℕ) :
    ∑ k ∈ Finset.Ico 3000000000000 (M + 1), (1 : ℝ) / (k : ℝ) ^ m ≤
      1 / (((3000000000000 - 1 : ℕ)) : ℝ) ^ (m - 1) := by
  have h := sum_Ico_inv_pow_le_S10t m hm (M + 1)
  have h1 : ∀ n ∈ Finset.Ico (3000000000000 - 1) ((M + 1) - 1),
      (((n + 1 : ℕ)) : ℝ) ^ (-(m : ℝ)) = (1 : ℝ) / (((n + 1 : ℕ)) : ℝ) ^ m := by
    intro n _
    rw [Real.rpow_neg (Nat.cast_nonneg _), ← Real.rpow_natCast, one_div]
  rw [Finset.sum_congr rfl h1] at h
  have himg : (Finset.Ico (3000000000000 - 1) M).image (fun n => n + 1) =
      Finset.Ico 3000000000000 (M + 1) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨n, ⟨h2, h3⟩, rfl⟩
      omega
    · rintro ⟨h2, h3⟩
      exact ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  rw [← himg, Finset.sum_image]
  · exact h
  · intro a _ b _ hab
    exact Nat.succ_injective hab

/-- The index sum of the window weights: below 3e12 there are at most 3e12 + 1 windows each
contributing at most 800 / 3e12 ^ m, and above it the reciprocal power tail of the integer
test bound applies. -/
private theorem top_tail_sum_S10t (m : ℕ) (hm : 2 ≤ m) (Y : Finset ℕ) :
    ∑ k ∈ Y, 800 / ((3000000000000 : ℝ) + 4 / 5 * (k : ℝ)) ^ m ≤
      800 * (2 / (3000000000000 : ℝ) ^ (m - 1) +
        (5 / 4) ^ m / (((3000000000000 - 1 : ℕ)) : ℝ) ^ (m - 1)) := by
  classical
  set T : ℝ := 3000000000000 with hTdef
  set N : ℕ := 3000000000000 with hNdef
  have hTN : (N : ℝ) = T := by rw [hNdef, hTdef]; norm_num
  have hT0 : (0 : ℝ) < T := by rw [hTdef]; norm_num
  have hm1 : 1 ≤ m := by omega
  have hsplit : (∑ k ∈ Y.filter (fun k => k ≤ N),
        800 / (T + 4 / 5 * (k : ℝ)) ^ m) +
      ∑ k ∈ Y.filter (fun k => ¬ k ≤ N), 800 / (T + 4 / 5 * (k : ℝ)) ^ m =
      ∑ k ∈ Y, 800 / (T + 4 / 5 * (k : ℝ)) ^ m :=
    Finset.sum_filter_add_sum_filter_not Y (fun k => k ≤ N)
      (fun k => 800 / (T + 4 / 5 * (k : ℝ)) ^ m)
  have hp1 : ∑ k ∈ Y.filter (fun k => k ≤ N), 800 / (T + 4 / 5 * (k : ℝ)) ^ m ≤
      800 * (2 / T ^ (m - 1)) := by
    have hterm : ∀ k ∈ Y.filter (fun k => k ≤ N),
        800 / (T + 4 / 5 * (k : ℝ)) ^ m ≤ 800 / T ^ m := by
      intro k hk
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hA : T ≤ T + 4 / 5 * (k : ℝ) := by linarith
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ hT0.le hA m)
    have hcard : ((Y.filter (fun k => k ≤ N)).card : ℝ) ≤ N + 1 := by
      have hsub : Y.filter (fun k => k ≤ N) ⊆ Finset.range (N + 1) := by
        intro k hk
        simp only [Finset.mem_range]
        exact Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2
      have := Finset.card_le_card hsub
      simp only [Finset.card_range] at this
      exact_mod_cast this
    calc ∑ k ∈ Y.filter (fun k => k ≤ N), 800 / (T + 4 / 5 * (k : ℝ)) ^ m
        ≤ ∑ k ∈ Y.filter (fun k => k ≤ N), 800 / T ^ m := Finset.sum_le_sum hterm
      _ = ((Y.filter (fun k => k ≤ N)).card : ℝ) * (800 / T ^ m) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N : ℝ) + 1) * (800 / T ^ m) := by
          refine mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ (2 * T) * (800 / T ^ m) := by
          have h2T : (N : ℝ) + 1 ≤ 2 * T := by rw [hTN]; linarith
          exact mul_le_mul_of_nonneg_right h2T (by positivity)
      _ = 800 * (2 / T ^ (m - 1)) := by
          have hp : T ^ m = T ^ (m - 1) * T := by
            conv_lhs => rw [show m = (m - 1) + 1 from (Nat.sub_add_cancel hm1).symm]
            rw [pow_succ]
          rw [hp]
          field_simp
  have hp2 : ∑ k ∈ Y.filter (fun k => ¬ k ≤ N), 800 / (T + 4 / 5 * (k : ℝ)) ^ m ≤
      800 * ((5 / 4) ^ m / (((3000000000000 - 1 : ℕ)) : ℝ) ^ (m - 1)) := by
    have hterm : ∀ k ∈ Y.filter (fun k => ¬ k ≤ N),
        800 / (T + 4 / 5 * (k : ℝ)) ^ m ≤ 800 * ((5 / 4) ^ m * (1 / (k : ℝ) ^ m)) := by
      intro k hk
      have hk1 : 1 ≤ k := by
        have := (Finset.mem_filter.mp hk).2
        omega
      have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
      have hq : (0 : ℝ) < 4 / 5 * (k : ℝ) := by linarith
      have hA : 4 / 5 * (k : ℝ) ≤ T + 4 / 5 * (k : ℝ) := by linarith
      have hstep : 1 / (T + 4 / 5 * (k : ℝ)) ^ m ≤ 1 / (4 / 5 * (k : ℝ)) ^ m :=
        div_le_div_of_nonneg_left (by norm_num) (pow_pos hq m)
          (pow_le_pow_left₀ hq.le hA m)
      have hrw : 1 / (4 / 5 * (k : ℝ)) ^ m = (5 / 4) ^ m * (1 / (k : ℝ) ^ m) := by
        rw [mul_pow]
        field_simp
        rw [← mul_pow]
        norm_num
      calc 800 / (T + 4 / 5 * (k : ℝ)) ^ m = 800 * (1 / (T + 4 / 5 * (k : ℝ)) ^ m) := by
            ring
        _ ≤ 800 * (1 / (4 / 5 * (k : ℝ)) ^ m) := by
            exact mul_le_mul_of_nonneg_left hstep (by norm_num)
        _ = 800 * ((5 / 4) ^ m * (1 / (k : ℝ) ^ m)) := by rw [hrw]
    have hsum : ∑ k ∈ Y.filter (fun k => ¬ k ≤ N), (1 : ℝ) / (k : ℝ) ^ m ≤
        1 / (((3000000000000 - 1 : ℕ)) : ℝ) ^ (m - 1) := by
      set Mb := Y.sup id with hMb
      have hsub : Y.filter (fun k => ¬ k ≤ N) ⊆ Finset.Ico N (Mb + 1) := by
        intro k hk
        have hkY : k ∈ Y := (Finset.mem_filter.mp hk).1
        have hk2 : ¬ k ≤ N := (Finset.mem_filter.mp hk).2
        have hle : k ≤ Mb := Finset.le_sup (f := id) hkY
        simp only [Finset.mem_Ico]
        omega
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun k _ _ => by positivity)).trans ?_
      exact sum_Ico_one_div_pow_S10t m hm Mb
    calc ∑ k ∈ Y.filter (fun k => ¬ k ≤ N), 800 / (T + 4 / 5 * (k : ℝ)) ^ m
        ≤ ∑ k ∈ Y.filter (fun k => ¬ k ≤ N), 800 * ((5 / 4) ^ m * (1 / (k : ℝ) ^ m)) :=
          Finset.sum_le_sum hterm
      _ = 800 * (5 / 4) ^ m *
          ∑ k ∈ Y.filter (fun k => ¬ k ≤ N), (1 : ℝ) / (k : ℝ) ^ m := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
      _ ≤ 800 * (5 / 4) ^ m * (1 / (((3000000000000 - 1 : ℕ)) : ℝ) ^ (m - 1)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 800 * ((5 / 4) ^ m / (((3000000000000 - 1 : ℕ)) : ℝ) ^ (m - 1)) := by ring
  calc ∑ k ∈ Y, 800 / (T + 4 / 5 * (k : ℝ)) ^ m
      = (∑ k ∈ Y.filter (fun k => k ≤ N), 800 / (T + 4 / 5 * (k : ℝ)) ^ m) +
        ∑ k ∈ Y.filter (fun k => ¬ k ≤ N), 800 / (T + 4 / 5 * (k : ℝ)) ^ m :=
        hsplit.symm
    _ ≤ 800 * (2 / T ^ (m - 1)) + 800 * ((5 / 4) ^ m /
        (((3000000000000 - 1 : ℕ)) : ℝ) ^ (m - 1)) := add_le_add hp1 hp2
    _ = 800 * (2 / (3000000000000 : ℝ) ^ (m - 1) +
        (5 / 4) ^ m / (((3000000000000 - 1 : ℕ)) : ℝ) ^ (m - 1)) := by
        rw [hTdef]
        ring

/-- Lemma 3.1 of the paper applied to the plain `lambdaHigher` factor: the factorial bound for
the higher divided difference, and the exponential quotient bounded by three over u. -/
private theorem top_lambda_le_S10h (m : ℕ) {δ u q j : ℝ} (hδ : 0 < δ) (hu : 0 < u)
    (hu2 : u ≤ 1 / 2) (hq : 0 ≤ q)
    (hQ : ((1 + δ) ^ (2 * m + 3) - 1) / (δ * (2 * m + 3)) ≤ q ^ 2)
    (hj : 0 < j) (hj2 : j ^ 2 ≤ 2 * m + 1) :
    lambdaHigher m δ * (Real.exp u + 1) / ((Real.exp u - 1) * δ ^ m) ≤
      q * ((2 * m + 1).factorial : ℝ) / ((m.factorial : ℝ) * j) * 3 / (u * δ ^ m) := by
  have hlam : lambdaHigher m δ ≤ q * ((2 * m + 1).factorial : ℝ) / ((m.factorial : ℝ) * j) := by
    unfold lambdaHigher
    have h1 : Real.sqrt (((1 + δ) ^ (2 * m + 3) - 1) / (δ * (2 * m + 3))) ≤ q :=
      (Real.sqrt_le_sqrt hQ).trans_eq (Real.sqrt_sq hq)
    have h2 : j ≤ Real.sqrt (2 * m + 1) := Real.le_sqrt_of_sq_le hj2
    apply div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
      (mul_le_mul_of_nonneg_left h2 (by positivity))
  have he1 : Real.exp u ≤ 1 / (1 - u) :=
    Real.exp_bound_div_one_sub_of_interval hu.le (by linarith)
  have he2 : 1 / (1 - u) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hEu : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
  have hE : (Real.exp u + 1) / ((Real.exp u - 1) * δ ^ m) ≤ 3 / (u * δ ^ m) :=
    div_le_div₀ (by norm_num) (by linarith) (by positivity)
      (mul_le_mul_of_nonneg_right hEu (by positivity))
  have hE0 : 0 ≤ (Real.exp u + 1) / ((Real.exp u - 1) * δ ^ m) := by
    have hpos : 0 < Real.exp u - 1 := lt_of_lt_of_le hu hEu
    positivity
  have hB0 : 0 ≤ q * ((2 * m + 1).factorial : ℝ) / ((m.factorial : ℝ) * j) := by positivity
  rw [mul_div_assoc]
  calc lambdaHigher m δ * ((Real.exp u + 1) / ((Real.exp u - 1) * δ ^ m))
      ≤ (q * ((2 * m + 1).factorial : ℝ) / ((m.factorial : ℝ) * j)) * (3 / (u * δ ^ m)) :=
        mul_le_mul hlam hE hE0 hB0
    _ = _ := by ring

/-- Positivity and smallness of the row parameters. -/
private theorem top_row_reals_S10h {r : PrintedRow} (hr : r ∈ tableTwo) :
    (0 : ℝ) < r.deltaQ ∧ (0 : ℝ) < r.uQ ∧ (r.uQ : ℝ) ≤ 1 / 2 := by
  have hs := table_small_steps r hr
  refine ⟨by exact_mod_cast hs.1, ?_, ?_⟩
  · have h := (Rat.cast_le (K := ℝ)).mpr hs.2.2.1
    have h2 : (0 : ℝ) < ((1 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    linarith
  · have h := (Rat.cast_le (K := ℝ)).mpr hs.2.2.2
    have h2 : ((0.0001 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    linarith

/-- The row endpoint exceeds one on the high rows. -/
private theorem top_row_X_ge_one {r : PrintedRow} (hr : r ∈ tableTwo) (hhigh : 58 ≤ r.logIndex) :
    1 ≤ rowEndpointX r := by
  have hs := table_small_steps r hr
  have hu : (0 : ℝ) < r.uQ := (top_row_reals_S10h hr).2.1
  have hu1 : (r.uQ : ℝ) ≤ 1 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hs.2.2.2
    have h2 : ((0.0001 : ℚ) : ℝ) ≤ 1 := by norm_num
    linarith
  have hδR : (0 : ℝ) < r.deltaQ := by exact_mod_cast hs.1
  have hδ1 : (r.deltaQ : ℝ) ≤ 1 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hs.2.1
    have h2 : ((0.0001 : ℚ) : ℝ) ≤ 1 := by norm_num
    linarith
  unfold rowEndpointX PrintedRow.threshold
  have hne : r.logIndex ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hexpu : Real.exp (r.uQ : ℝ) ≤ 3 := by
    have h := Real.exp_le_exp.mpr hu1
    have h3 := Real.exp_one_lt_d9
    linarith
  have hden : 0 < Real.exp (r.uQ : ℝ) * (1 + (r.deltaQ : ℝ)) := by positivity
  have hthr : (59 : ℝ) ≤ Real.exp (r.logIndex : ℝ) := by
    have h1 := Real.add_one_le_exp (r.logIndex : ℝ)
    have h2 : (58 : ℝ) ≤ r.logIndex := by exact_mod_cast hhigh
    linarith
  rw [le_div_iff₀ hden]
  nlinarith [hthr, hexpu, hδ1, Real.exp_pos (r.uQ : ℝ)]

/-- The numeric tail budget of the top range is below 1e-5 on one row, from the exact rational
check `hnum`. -/
private theorem top_tail_numeric_S10h {r : PrintedRow} (hr : r ∈ tableTwo) (q j : ℚ) (hq : 0 ≤ q)
    (hj : 0 < j)
    (hQ : ((1 + r.deltaQ) ^ (2 * r.m + 3) - 1) / (r.deltaQ * (2 * r.m + 3)) ≤ q ^ 2)
    (hj2 : j ^ 2 ≤ 2 * r.m + 1)
    (hnum : q * ((2 * r.m + 1).factorial : ℚ) / ((r.m.factorial : ℚ) * j) * 3 /
        (r.uQ * r.deltaQ ^ r.m) *
        (800 * (2 / (3000000000000 : ℚ) ^ (r.m - 1) +
          (5 / 4) ^ r.m / (((3000000000000 - 1 : ℕ)) : ℚ) ^ (r.m - 1))) ≤ 1 / 100000) :
    lambdaHigher r.m r.deltaQ * (Real.exp r.uQ + 1) / ((Real.exp r.uQ - 1) * (r.deltaQ : ℝ) ^ r.m) *
        (800 * (2 / (3000000000000 : ℝ) ^ (r.m - 1) +
          (5 / 4) ^ r.m / (((3000000000000 - 1 : ℕ)) : ℝ) ^ (r.m - 1))) ≤ 1 / 100000 := by
  obtain ⟨hδ, hu, hu2⟩ := top_row_reals_S10h hr
  have hC := top_lambda_le_S10h r.m (q := (q : ℝ)) (j := (j : ℝ)) hδ hu hu2
    (by exact_mod_cast hq) (by exact_mod_cast hQ) (by exact_mod_cast hj) (by exact_mod_cast hj2)
  have hN : ((q : ℝ) * ((2 * r.m + 1).factorial : ℝ) / ((r.m.factorial : ℝ) * (j : ℝ)) * 3 /
      ((r.uQ : ℝ) * (r.deltaQ : ℝ) ^ r.m) *
      (800 * (2 / (3000000000000 : ℝ) ^ (r.m - 1) +
        (5 / 4) ^ r.m / (((3000000000000 - 1 : ℕ)) : ℝ) ^ (r.m - 1))) ≤ 1 / 100000) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hnum
    push_cast at h ⊢
    linarith
  exact (mul_le_mul_of_nonneg_right hC (by positivity)).trans hN

/-- Display 2.59 at H = 3e12 for one row: the zeros above the verified height contribute at most
the window tail budget times the size of the smoothing transform. -/
private theorem top_zero_tail_of_number {r : PrintedRow} (hr : r ∈ tableTwo) (hm : 2 ≤ r.m)
    (hδ : (0 : ℝ) < r.deltaQ) (hu : (0 : ℝ) < r.uQ) (hX : 1 ≤ rowEndpointX r)
    (hnum : lambdaHigher r.m r.deltaQ * (Real.exp r.uQ + 1) /
        ((Real.exp r.uQ - 1) * (r.deltaQ : ℝ) ^ r.m) *
        (800 * (2 / (3000000000000 : ℝ) ^ (r.m - 1) +
          (5 / 4) ^ r.m / (((3000000000000 - 1 : ℕ)) : ℝ) ^ (r.m - 1))) ≤ 1 / 100000)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ 3000000000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ 1 / 100000 := by
  classical
  set w : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} :=
    s.filter (fun ρ => ¬ |ρ.1.im| ≤ 3000000000000) with hwdef
  have hγ : ∀ ρ ∈ w, (3000000000000 : ℝ) ≤ |ρ.1.im| := by
    intro ρ hρ
    have h := (Finset.mem_filter.mp hρ).2
    linarith
  have hT1 : (1 : ℝ) ≤ 3000000000000 := by norm_num
  have hpt : ∀ ρ ∈ w, zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤
      (lambdaHigher r.m r.deltaQ * (Real.exp (r.uQ : ℝ) + 1) /
        ((Real.exp (r.uQ : ℝ) - 1) * (r.deltaQ : ℝ) ^ r.m)) *
        ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1)) := by
    intro ρ hρ
    exact zeroSummand_le_top_S10t r.m hδ hu hX hT1 ρ (hγ ρ hρ)
  have he : 0 < Real.exp (r.uQ : ℝ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  have hC : 0 ≤ lambdaHigher r.m r.deltaQ * (Real.exp (r.uQ : ℝ) + 1) /
      ((Real.exp (r.uQ : ℝ) - 1) * (r.deltaQ : ℝ) ^ r.m) := by
    have hF : 0 ≤ lambdaHigher r.m r.deltaQ := lambdaHigher_nonneg_S10t r.m hδ
    positivity
  calc ∑ ρ ∈ w, zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ
      ≤ ∑ ρ ∈ w, (lambdaHigher r.m r.deltaQ * (Real.exp (r.uQ : ℝ) + 1) /
          ((Real.exp (r.uQ : ℝ) - 1) * (r.deltaQ : ℝ) ^ r.m)) *
          ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1)) :=
        Finset.sum_le_sum hpt
    _ = (lambdaHigher r.m r.deltaQ * (Real.exp (r.uQ : ℝ) + 1) /
          ((Real.exp (r.uQ : ℝ) - 1) * (r.deltaQ : ℝ) ^ r.m)) *
        ∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (lambdaHigher r.m r.deltaQ * (Real.exp (r.uQ : ℝ) + 1) /
          ((Real.exp (r.uQ : ℝ) - 1) * (r.deltaQ : ℝ) ^ r.m)) *
        (800 * (2 / (3000000000000 : ℝ) ^ (r.m - 1) +
          (5 / 4) ^ r.m / (((3000000000000 - 1 : ℕ)) : ℝ) ^ (r.m - 1))) := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        exact (top_tail_fiber_S10t r.m w hγ).trans (top_tail_sum_S10t r.m hm (w.image _))
    _ ≤ 1 / 100000 := hnum

/-- LEAF: page 4 display 2.20 for rows 58, 59, 60 and 150 of Table 2 on page 13, the zeros with
ordinate at most H = 3.061e10, all on the critical line by Platt 2011, Theorem 2.4 a. Partial
summation of the size of G of display 2.17 at one half plus i gamma against the Riemann von
Mangoldt count with Rosser's error, input b of Theorem 2.4 and d of Theorem 3.2 on page 11.
Uncertified mpmath values 0.00968638, 0.00587643, 0.00356505 and 1.0e-22, error bar at most
3.3e-12. Class HARD. -/
theorem endpoint_low_height_zero_sum_high_S10 {r : PrintedRow} (hr : r ∈ tableTwo)
    (hhigh : 58 ≤ r.logIndex)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ highRowLowZeroBudgetS10 r.logIndex := by
  sorry

/-- LEAF: page 6 Theorem 2.4 a with the verified height 3e12 of Platt and Trudgian 2021, for
rows 58, 59, 60 and 150 of Table 2 on page 13: the zeros with ordinate between H = 3.061e10 and
3e12 lie on the critical line, so each term is at most the bound 2.28 of page 5 at real part one
half times X^(-1/2), and the count of display 2.47 with the Riemann von Mangoldt error bounds the
sum. Uncertified mpmath bound at most 1.5e-14 on each row. Class HARD. -/
theorem endpoint_mid_height_zero_sum_high_S10 {r : PrintedRow} (hr : r ∈ tableTwo)
    (hhigh : 58 ≤ r.logIndex)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ 30610000000 ∧ |ρ.1.im| ≤ 3000000000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ 1 / 100000 := by
  sorry

/-- LEAF: page 9 display 2.59 and 2.60 with sigma0 = 1 and H = 3e12, for rows 58, 59, 60 and 150
of Table 2 on page 13: every zero above 3e12 is bounded by display 2.28 of page 5 with the
trivial factor X^(beta - 1) at most 1, and the sum of gamma^(-m-1) by S3 of display 2.47 at 3e12.
No zero density input is needed. Uncertified mpmath bound 2.4e-123 on rows 58 to 60 and
3.8e-129 on row 150. Class HARD. -/
theorem endpoint_top_height_zero_tail_high_S10 {r : PrintedRow} (hr : r ∈ tableTwo)
    (hhigh : 58 ≤ r.logIndex)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ 3000000000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ 1 / 100000 := by
  have hr' := hr
  obtain ⟨hδ, hu, hu2⟩ := top_row_reals_S10h hr
  have hX := top_row_X_ge_one hr hhigh
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hhigh <;> try omega
  · exact top_zero_tail_of_number hr' (by norm_num) hδ hu hX
      (top_tail_numeric_S10h hr' (11 / 10) 11 (by norm_num) (by norm_num)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)) s
  · exact top_zero_tail_of_number hr' (by norm_num) hδ hu hX
      (top_tail_numeric_S10h hr' (11 / 10) 11 (by norm_num) (by norm_num)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)) s
  · exact top_zero_tail_of_number hr' (by norm_num) hδ hu hX
      (top_tail_numeric_S10h hr' (11 / 10) 11 (by norm_num) (by norm_num)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)) s
  · exact top_zero_tail_of_number hr' (by norm_num) hδ hu hX
      (top_tail_numeric_S10h hr' (11 / 10) 11 (by norm_num) (by norm_num)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)) s

/-- The beta integral for nonnegative integer exponents, private copy of the input in
WeightMass.lean so that the leaf needs no new import. -/
private theorem integral_nat_beta_S10h (m n : ℕ) :
    (∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ n) =
      (m.factorial : ℝ) * n.factorial / (m + n + 1).factorial := by
  have hs : (0 : ℝ) < ((m : ℂ) + 1).re := by simp; positivity
  have ht : (0 : ℝ) < ((n : ℂ) + 1).re := by simp; positivity
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral hs ht
  have heq : (m : ℂ) + 1 + ((n : ℂ) + 1) = ((m + n + 1 : ℕ) : ℂ) + 1 := by
    push_cast
    ring
  rw [Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    heq, Complex.Gamma_nat_eq_factorial] at h
  have hb : Complex.betaIntegral ((m : ℂ) + 1) ((n : ℂ) + 1) =
      ((∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ n : ℝ) : ℂ) := by
    unfold Complex.betaIntegral
    simp only [add_sub_cancel_right, Complex.cpow_natCast]
    rw [← intervalIntegral.integral_ofReal]
    congr 1
    ext t
    push_cast
    rfl
  rw [hb] at h
  have hr : (m.factorial : ℝ) * n.factorial =
      (m + n + 1).factorial * (∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ n) := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_mul, Complex.ofReal_natCast] using h
  have hf : ((m + n + 1).factorial : ℝ) ≠ 0 := by positivity
  apply (eq_div_iff hf).2
  linarith

/-- Exact mass of the polynomial weight, private copy of WeightMass.weight_mass. -/
private theorem weight_mass_S10h (m : ℕ) :
    (∫ t in (0 : ℝ)..1, weight m t) =
      2 ^ (2 * m) * (m.factorial : ℝ) ^ 2 / (2 * m + 1).factorial := by
  have heq : (fun t : ℝ => weight m t) =
      (fun t => (4 : ℝ) ^ m * (t ^ m * (1 - t) ^ m)) := by
    ext t
    simp only [weight, mul_pow]
    ring
  rw [heq, intervalIntegral.integral_const_mul, integral_nat_beta_S10h]
  have hp : (4 : ℝ) ^ m = 2 ^ (2 * m) := by rw [pow_mul]; norm_num
  rw [hp]
  have hi : m + m + 1 = 2 * m + 1 := by omega
  rw [hi]
  ring

/-- Exact integral of the polynomial weight from 0 to a, by the binomial expansion of
(1 - t)^m; the page 9 weight (4 t (1 - t))^m of display 3.1. -/
private theorem weight_integral_zero_to_S10h (m : ℕ) (a : ℝ) :
    (∫ t in (0 : ℝ)..a, weight m t) =
      4 ^ m * ∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ k * (m.choose k : ℝ) * (a ^ (m + k + 1) / ((m + k + 1 : ℕ) : ℝ)) := by
  have heq : (fun t : ℝ => weight m t) = fun t => ∑ k ∈ Finset.range (m + 1),
      (4 : ℝ) ^ m * ((-1 : ℝ) ^ k * (m.choose k : ℝ) * t ^ (m + k)) := by
    ext t
    rw [← Finset.mul_sum]
    have h1 : weight m t = 4 ^ m * (t ^ m * (-t + 1) ^ m) := by
      unfold weight
      rw [← mul_pow, ← mul_pow]
      ring_nf
    rw [h1, add_pow, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [neg_pow, pow_add]
    ring
  rw [heq, intervalIntegral.integral_finset_sum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow]
    have h0 : (0 : ℝ) ^ (m + k + 1) = 0 := zero_pow (by omega)
    rw [h0]
    push_cast
    ring
  · intro k _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- The normalized endpoint mass tailMass m a over the full mass of display 3.1 is at most c,
given the exact rational inequality, with the binomial coefficient written through
factorials so that the kernel can evaluate it. -/
private theorem tail_ratio_le_of_rat_S10h (m : ℕ) (a c : ℚ)
    (h : 2 * (∑ k ∈ Finset.range (m + 1), (-1 : ℚ) ^ k *
        ((m.factorial / (k.factorial * (m - k).factorial) : ℕ) : ℚ) *
        (a ^ (m + k + 1) / ((m + k + 1 : ℕ) : ℚ))) * ((2 * m + 1).factorial : ℚ) ≤
      c * (m.factorial : ℚ) ^ 2) :
    tailMass m (a : ℝ) / (∫ t in (0 : ℝ)..1, weight m t) ≤ c := by
  have hR := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hR
  have hsum : ∀ k ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ k * (((m.factorial / (k.factorial * (m - k).factorial) : ℕ) : ℝ)) =
      (-1 : ℝ) ^ k * (m.choose k : ℝ) := by
    intro k hk
    rw [Nat.choose_eq_factorial_div_factorial (by simpa [Nat.lt_succ_iff] using hk)]
  rw [div_le_iff₀ (weight_mass_pos m), tailMass_eq_two, weight_integral_zero_to_S10h,
    weight_mass_S10h]
  have hp : (2 : ℝ) ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
  rw [hp]
  have hG : (0 : ℝ) < ((2 * m + 1).factorial : ℝ) := by positivity
  rw [show (c : ℝ) * ((4 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 / ((2 * m + 1).factorial : ℝ)) =
      ((4 : ℝ) ^ m * (c * (m.factorial : ℝ) ^ 2)) / ((2 * m + 1).factorial : ℝ) by ring]
  rw [le_div_iff₀ hG]
  have hS : (∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k *
        (((m.factorial / (k.factorial * (m - k).factorial) : ℕ) : ℝ)) *
        ((a : ℝ) ^ (m + k + 1) / ((m : ℝ) + k + 1))) =
      ∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ k * (m.choose k : ℝ) * ((a : ℝ) ^ (m + k + 1) / ((m + k + 1 : ℕ) : ℝ)) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hsum k hk]
    push_cast
    ring
  rw [hS] at hR
  have h4 := mul_le_mul_of_nonneg_left hR (by positivity : (0 : ℝ) ≤ 4 ^ m)
  linarith

/-- Real form of display 2.64 at the row endpoint: with P = (e^u - 1) X, the left side is at
most P times K / (u s) + 2 (1 + delta) L c / ell + 1 / (2 s^4). -/
private theorem budget_generic_S10h {δ u X L c B ell s K R : ℝ} (hK : 0 ≤ K) (hu : 0 < u)
    (hδ : 0 ≤ δ) (hs : 0 < s) (hsX : s ^ 2 ≤ X) (hthr : Real.exp u * X * (1 + δ) = Real.exp L)
    (hell : 0 < ell) (hlog : ell ≤ Real.log (X * (Real.exp u - 1))) (hL : 0 ≤ L)
    (hR0 : 0 ≤ R) (hR : R ≤ c)
    (hnum : K / (u * s) + 2 * (1 + δ) * L * c / ell + 1 / (2 * s ^ 4) < 1 + δ / 2 - B) :
    K * Real.sqrt X + tailCoefficient δ u X * R + u / (2 * X) <
      (Real.exp u - 1) * X * (1 + δ / 2 - B) := by
  have hE : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
  have hX : 0 < X := lt_of_lt_of_le (by positivity) hsX
  set P := (Real.exp u - 1) * X with hP
  have hPu : u * X ≤ P := mul_le_mul_of_nonneg_right hE hX.le
  have hP0 : 0 < P := lt_of_lt_of_le (mul_pos hu hX) hPu
  have hsq : s ≤ Real.sqrt X := Real.le_sqrt_of_sq_le hsX
  have hsqsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX.le
  have hc0 : 0 ≤ c := hR0.trans hR
  -- term one
  have h1 : K * Real.sqrt X ≤ P * (K / (u * s)) := by
    rw [mul_div_assoc', le_div_iff₀ (mul_pos hu hs)]
    have : u * s * Real.sqrt X ≤ P := by
      have hq : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
      nlinarith [mul_le_mul_of_nonneg_left hsq (mul_nonneg hu.le hq)]
    nlinarith [mul_le_mul_of_nonneg_left this hK]
  -- term two
  have htc : tailCoefficient δ u X = P * (2 * (1 + δ) * (L / Real.log (X * (Real.exp u - 1)))) := by
    unfold tailCoefficient
    rw [hthr, Real.log_exp, hP]
    ring
  have hlogpos : 0 < Real.log (X * (Real.exp u - 1)) := lt_of_lt_of_le hell hlog
  have hdiv : L / Real.log (X * (Real.exp u - 1)) ≤ L / ell :=
    div_le_div_of_nonneg_left hL hell hlog
  have hq0 : 0 ≤ L / Real.log (X * (Real.exp u - 1)) := div_nonneg hL hlogpos.le
  have h2 : tailCoefficient δ u X * R ≤ P * (2 * (1 + δ) * L * c / ell) := by
    rw [htc]
    have hA : 2 * (1 + δ) * (L / Real.log (X * (Real.exp u - 1))) * R ≤
        2 * (1 + δ) * (L / ell) * c := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hdiv (by positivity)) hR hR0
      positivity
    have : 2 * (1 + δ) * L * c / ell = 2 * (1 + δ) * (L / ell) * c := by ring
    rw [this, mul_assoc]
    exact mul_le_mul_of_nonneg_left hA hP0.le
  -- term three
  have h3 : u / (2 * X) ≤ P * (1 / (2 * s ^ 4)) := by
    rw [div_le_iff₀ (by positivity)]
    have hs4 : s ^ 4 ≤ X * X := by nlinarith [sq_nonneg s]
    have : u * (s ^ 4) ≤ P * X := by
      nlinarith [mul_le_mul_of_nonneg_left hs4 hu.le, mul_le_mul_of_nonneg_right hPu hX.le]
    have hs4p : 0 < s ^ 4 := by positivity
    rw [show P * (1 / (2 * s ^ 4)) * (2 * X) = P * X / s ^ 4 by field_simp]
    rw [le_div_iff₀ hs4p]
    nlinarith
  have hsum := add_le_add (add_le_add h1 h2) h3
  have hlt := mul_lt_mul_of_pos_left hnum hP0
  linarith

/-- Real form of the row facts: from u at least 2^(-34), sqrt X at least s through
2.718^n, and the rational budget, the display 2.64 inequality at X = e^n / (e^u (1 + delta)). -/
private theorem budget_from_facts_S10h {δ u X L s c B R K : ℝ} {n : ℕ} (hLn : L = n)
    (hXeq : X = Real.exp L / (Real.exp u * (1 + δ))) (hδ0 : 0 ≤ δ) (hu34 : 1 / 2 ^ 34 ≤ u)
    (hu1 : u < 1) (hs0 : 0 < s) (hsX : s ^ 2 * (1 + δ) ≤ (2718 / 1000) ^ n * (1 - u))
    (hell : 0 < L - u - δ - 34 * (6931471808 / 10 ^ 10)) (hR0 : 0 ≤ R) (hR : R ≤ c)
    (hK : 0 ≤ K)
    (hnum : K / (u * s) + 2 * (1 + δ) * L * c / (L - u - δ - 34 * (6931471808 / 10 ^ 10)) +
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
  have hlogu : -(34 * Real.log 2) ≤ Real.log u := by
    have h1 : Real.log ((1 : ℝ) / 2 ^ 34) ≤ Real.log u := Real.log_le_log (by positivity) hu34
    rw [one_div, Real.log_inv, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hlogE : Real.log u ≤ Real.log (Real.exp u - 1) := Real.log_le_log hu0 hE
  have hl2 := Real.log_two_lt_d9
  have hlog : L - u - δ - 34 * (6931471808 / 10 ^ 10) ≤ Real.log (X * (Real.exp u - 1)) := by
    rw [Real.log_mul hX0.ne' (by linarith), hlogX]
    norm_num at hl2 ⊢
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
  exact budget_generic_S10h hK hu0 hδ0 hs0 hsX' hthr hell hlog
    (by rw [hLn]; positivity) hR0 hR hnum

/-- Per row form of the numeric leaf, from rational facts about one row of Table 2 on page 13. -/

private theorem numeric_of_row_S10h {r : PrintedRow} (hr : r ∈ tableTwo) (hL0 : r.logIndex ≠ 0)
    (c s bQ : ℚ) (hs0 : 0 < s)
    (hratio : 2 * (∑ k ∈ Finset.range (r.m + 1), (-1 : ℚ) ^ k *
        ((r.m.factorial / (k.factorial * (r.m - k).factorial) : ℕ) : ℚ) *
        ((r.aQ + 1 / 10000) ^ (r.m + k + 1) / ((r.m + k + 1 : ℕ) : ℚ))) *
        ((2 * r.m + 1).factorial : ℚ) ≤ c * (r.m.factorial : ℚ) ^ 2)
    (hu34 : 1 / 2 ^ 34 ≤ r.uQ) (hu1 : r.uQ < 1)
    (hsX : s ^ 2 * (1 + r.deltaQ) ≤ (2718 / 1000) ^ r.logIndex * (1 - r.uQ))
    (hell : 0 < (r.logIndex : ℚ) - r.uQ - r.deltaQ - 34 * (6931471808 / 10 ^ 10))
    (hB : highRowLowZeroBudgetS10 r.logIndex = (bQ : ℝ))
    (hnum : (205022 / 10 ^ 8 : ℚ) / (r.uQ * s) +
        2 * (1 + r.deltaQ) * r.logIndex * c /
          ((r.logIndex : ℚ) - r.uQ - r.deltaQ - 34 * (6931471808 / 10 ^ 10)) +
        1 / (2 * s ^ 4) < 1 + r.deltaQ / 2 - (bQ + 1 / 100000 + 1 / 100000)) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 -
          (highRowLowZeroBudgetS10 r.logIndex + 1 / 100000 + 1 / 100000)) := by
  have hs := table_small_steps r hr
  have hrt := tableTwo_rounding_arithmetic r hr
  have hrat := tail_ratio_le_of_rat_S10h r.m (r.aQ + 1 / 10000) c hratio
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
  have f1 : (1 : ℝ) / 2 ^ 34 ≤ (r.uQ : ℝ) := by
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
      34 * (6931471808 / 10 ^ 10) := by
    have := (Rat.cast_lt (K := ℝ)).mpr hell
    push_cast at this
    exact this
  have f5 : (0 : ℝ) ≤ (r.deltaQ : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr hs.1.le
    push_cast at this
    exact this
  have f6 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs0
  refine budget_from_facts_S10h (δ := (r.deltaQ : ℝ)) (u := (r.uQ : ℝ)) (s := (s : ℝ))
    (c := (c : ℝ)) (L := (r.logIndex : ℝ)) (n := r.logIndex) rfl hXeq
    f5 f1 f2 f6 f3 f4 hR0 hrat (by norm_num) ?_
  rw [hB]
  have h := (Rat.cast_lt (K := ℝ)).mpr hnum
  push_cast at h ⊢
  linarith

/-- LEAF: page 9 display 2.64 at the row endpoint with the zero sum replaced by the three
budgets, a finite numeric check over rows 58, 59, 60 and 150 of Table 2 on page 13, using the
weight integrals and the nu term of page 9. Uncertified margins 0.05427, 0.04201, 0.03787 and
0.01801 in units of (e^u - 1) X. Class MEDIUM. -/
theorem endpoint_budget_numeric_high_S10 {r : PrintedRow} (hr : r ∈ tableTwo)
    (hhigh : 58 ≤ r.logIndex) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 -
          (highRowLowZeroBudgetS10 r.logIndex + 1 / 100000 + 1 / 100000)) := by
  have hL0h : r.logIndex ≠ 0 := by omega
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hhigh <;> try omega
  · exact numeric_of_row_S10h (by simp [tableTwo]) (by decide) (27992 / 100000) (3 * 10 ^ 12)
      (97 / 10000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by simp [highRowLowZeroBudgetS10]; norm_num) (by decide +kernel)
  · exact numeric_of_row_S10h (by simp [tableTwo]) (by decide) (28796 / 100000) (6 * 10 ^ 12)
      (589 / 100000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by simp [highRowLowZeroBudgetS10]; norm_num) (by decide +kernel)
  · exact numeric_of_row_S10h (by simp [tableTwo]) (by decide) (29307 / 100000) (10 ^ 13)
      (358 / 100000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by simp [highRowLowZeroBudgetS10]; norm_num) (by decide +kernel)
  · exact numeric_of_row_S10h (by simp [tableTwo]) (by decide) (41459 / 100000) (10 ^ 30)
      (2 / 100000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by simp [highRowLowZeroBudgetS10]; norm_num) (by decide +kernel)


/-- Assembly: the exact statement of table_endpoint_budget_high from the four leaves. -/
theorem table_endpoint_budget_high_split_S10 {r : PrintedRow} (hr : r ∈ tableTwo)
    (hhigh : 58 ≤ r.logIndex) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 - zeroError r.m r.deltaQ r.uQ (rowEndpointX r)) := by
  have hL0 : 0 ≤ highRowLowZeroBudgetS10 r.logIndex := by
    simpa using endpoint_low_height_zero_sum_high_S10 hr hhigh ∅
  have hZ : zeroError r.m r.deltaQ r.uQ (rowEndpointX r) ≤
      highRowLowZeroBudgetS10 r.logIndex + 1 / 100000 + 1 / 100000 := by
    unfold zeroError
    refine tsum_le_of_sum_le' (by linarith) (fun s => ?_)
    rw [← Finset.sum_filter_add_sum_filter_not s (fun ρ => |ρ.1.im| ≤ 30610000000)]
    rw [← Finset.sum_filter_add_sum_filter_not (s.filter (fun ρ => ¬ |ρ.1.im| ≤ 30610000000))
      (fun ρ => |ρ.1.im| ≤ 3000000000000)]
    rw [Finset.filter_filter]
    have h1 := endpoint_low_height_zero_sum_high_S10 hr hhigh s
    have h2 := endpoint_mid_height_zero_sum_high_S10 hr hhigh s
    have h3 := endpoint_top_height_zero_tail_high_S10 hr hhigh
      (s.filter (fun ρ => ¬ |ρ.1.im| ≤ 30610000000))
    linarith
  have hs := table_small_steps r hr
  have hδ : (0 : ℝ) < r.deltaQ := by exact_mod_cast hs.1
  have hu : (0 : ℝ) < r.uQ := by
    have h := (Rat.cast_le (K := ℝ)).mpr hs.2.2.1
    have h2 : (0 : ℝ) < ((1 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    linarith
  have hX : 0 < rowEndpointX r := by
    unfold rowEndpointX
    have := Real.exp_pos (r.uQ : ℝ)
    have hth : 0 < r.threshold := by
      unfold PrintedRow.threshold
      split_ifs
      · norm_num [evenBase]
      · exact Real.exp_pos _
    positivity
  have hE : 0 < Real.exp (r.uQ : ℝ) - 1 := by
    have := Real.add_one_lt_exp hu.ne'
    linarith
  have hP : 0 < (Real.exp r.uQ - 1) * rowEndpointX r := mul_pos hE hX
  refine (endpoint_budget_numeric_high_S10 hr hhigh).trans_le ?_
  apply mul_le_mul_of_nonneg_left _ hP.le
  linarith

#print axioms table_endpoint_budget_high_split_S10

end LeanLab.KadiriLumley2014.Task92
