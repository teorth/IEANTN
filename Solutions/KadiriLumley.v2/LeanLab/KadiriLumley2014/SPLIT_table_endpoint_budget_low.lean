/-
P0059, Kadiri and Lumley 2014, arXiv 1407.7902v1, page 4 display 2.20, page 9 Theorem 2.7
and page 13 Table 2. SPLIT of table_endpoint_budget_low from SPLIT_table_endpoint_budget.lean,
ROUTE BURST S98 burst-20261122.
The zero sum zeroError is split at the verified height H = 3.061e10 of Platt 2011 into
the zeros with absolute ordinate at most H and the rest, each bounded by a per row budget.
The budgets are the point iii values SigmaLow and SigmaHigh_CORRECTED of the uncertified
mpmath falsifier, notes/burst-20261115/scripts/actualzeros_rows/row_00 to row_15.json,
each rounded up at the fifth decimal and then raised by 1e-5.
Per row, log index, low budget, high budget, remaining numeric margin:
  log 4e18 0.58620 0.02561 0.27479,  43 0.57871 0.03815 0.26500,
  44 0.56710 0.01118 0.30465,  45 0.54479 0.00764 0.32496,
  46 0.51919 0.01257 0.33633,  47 0.47893 0.03821 0.32344,
  48 0.44157 0.03820 0.34368,  49 0.40912 0.01473 0.41037,
  50 0.35074 0.02260 0.42702,  51 0.27324 0.03496 0.41318,
  52 0.18750 0.04548 0.34622,  53 0.11754 0.05308 0.23918,
  54 0.07173 0.05622 0.14562,  55 0.04355 0.05902 0.07792,
  56 0.02638 0.05819 0.03827,  57 0.01602 0.05926 0.01069.
The margin is the falsifier's budget_before_zero_sum minus both budgets, in units of
the factor (e^u - 1) X of the right side.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.SPLIT_table_endpoint_budget

namespace LeanLab.KadiriLumley2014.Task92
open Real Set MeasureTheory
open Task64

/-- Per row budget for the zeros of ordinate at most H, by log index; data only. -/
noncomputable def lowZeroBudget : ℕ → ℝ
  | 0 => 0.58620 | 43 => 0.57871 | 44 => 0.56710 | 45 => 0.54479
  | 46 => 0.51919 | 47 => 0.47893 | 48 => 0.44157 | 49 => 0.40912
  | 50 => 0.35074 | 51 => 0.27324 | 52 => 0.18750 | 53 => 0.11754
  | 54 => 0.07173 | 55 => 0.04355 | 56 => 0.02638 | 57 => 0.01602
  | _ => 0

/-- Per row budget for the zeros of ordinate above H, by log index; data only. -/
noncomputable def highZeroBudget : ℕ → ℝ
  | 0 => 0.02561 | 43 => 0.03815 | 44 => 0.01118 | 45 => 0.00764
  | 46 => 0.01257 | 47 => 0.03821 | 48 => 0.03820 | 49 => 0.01473
  | 50 => 0.02260 | 51 => 0.03496 | 52 => 0.04548 | 53 => 0.05308
  | 54 => 0.05622 | 55 => 0.05902 | 56 => 0.05819 | 57 => 0.05926
  | _ => 0

/-- LEAF: page 4 display 2.20, the zeros with ordinate at most H = 3.061e10, all on the
critical line by Platt 2011. Partial summation of the size of G of display 2.17 at one half
plus i gamma against the Riemann von Mangoldt count with Rosser's error, input d of
Theorem 3.2 on page 11. Uncertified mpmath value row 57 0.0160007, log 4e18 0.586181,
error bar at most 6.4e-9. Class HARD. -/
theorem endpoint_low_height_zero_sum {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ lowZeroBudget r.logIndex := by
  have hB : 0 ≤ lowZeroBudget r.logIndex := by
    simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hlow <;> try omega
    all_goals
      simp only [lowZeroBudget]
      norm_num
  by_cases hs : s.filter (fun ρ => |ρ.1.im| ≤ 30610000000) = ∅
  · rw [hs, Finset.sum_empty]
    exact hB
  sorry

/-- LEAF: pages 7 to 9, the zeros with ordinate above H = 3.061e10, bounded by B3 of
display 2.39, B42 and B41 of Lemma 2.6 with S5 of display 2.44 corrected to R0 over
log X0 as in the Faber and Kadiri corrigendum, zero free region and density input of
Theorem 3.2. Uncertified mpmath value row 57 0.0592478, log 4e18 0.0255956. Class HARD. -/
theorem endpoint_high_height_zero_tail {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ highZeroBudget r.logIndex := by
  sorry

/- Route for the MEDIUM leaf endpoint_budget_numeric: it is the lab route of burst S1
PROVE_endpoint_budget_numeric_low.lean (endpoint_budget_numeric_proved_S1k, identical statement),
which rests on burst S10 PROVE_table_numeric_env_high.lean and on the CODEX task64 weight mass
WeightMass.lean. Those modules are copied below with private markers and a scoped open, so that
this file needs no new import; still only `sorry` proofs change. -/
section NumericLeafHelpers
open Finset intervalIntegral

private theorem integral_nat_beta (m n : ℕ) :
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

/-- Exact mass formula used in Section 3.1. -/
private theorem weight_mass (m : ℕ) :
    (∫ t in (0 : ℝ)..1, weight m t) =
      2 ^ (2 * m) * (m.factorial : ℝ) ^ 2 / (2 * m + 1).factorial := by
  have heq : (fun t : ℝ => weight m t) =
      (fun t => (4 : ℝ) ^ m * (t ^ m * (1 - t) ^ m)) := by
    ext t
    simp only [weight, mul_pow]
    ring
  rw [heq, intervalIntegral.integral_const_mul, integral_nat_beta]
  have hp : (4 : ℝ) ^ m = 2 ^ (2 * m) := by rw [pow_mul]; norm_num
  rw [hp]
  have hi : m + m + 1 = 2 * m + 1 := by omega
  rw [hi]
  ring

private theorem weight_integral_zero_to_S10e (m : ℕ) (a : ℝ) :
    (∫ t in (0 : ℝ)..a, weight m t) =
      4 ^ m * ∑ k ∈ range (m + 1),
        (-1 : ℝ) ^ k * (m.choose k : ℝ) * (a ^ (m + k + 1) / ((m + k + 1 : ℕ) : ℝ)) := by
  have heq : (fun t : ℝ => weight m t) = fun t => ∑ k ∈ range (m + 1),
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
private theorem tail_ratio_le_of_rat_S10e (m : ℕ) (a c : ℚ)
    (h : 2 * (∑ k ∈ range (m + 1), (-1 : ℚ) ^ k *
        ((m.factorial / (k.factorial * (m - k).factorial) : ℕ) : ℚ) *
        (a ^ (m + k + 1) / ((m + k + 1 : ℕ) : ℚ))) * ((2 * m + 1).factorial : ℚ) ≤
      c * (m.factorial : ℚ) ^ 2) :
    tailMass m (a : ℝ) / (∫ t in (0 : ℝ)..1, weight m t) ≤ c := by
  have hR := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hR
  have hsum : ∀ k ∈ range (m + 1),
      (-1 : ℝ) ^ k * (((m.factorial / (k.factorial * (m - k).factorial) : ℕ) : ℝ)) =
      (-1 : ℝ) ^ k * (m.choose k : ℝ) := by
    intro k hk
    rw [Nat.choose_eq_factorial_div_factorial (by simpa [Nat.lt_succ_iff] using hk)]
  rw [div_le_iff₀ (weight_mass_pos m), tailMass_eq_two, weight_integral_zero_to_S10e,
    weight_mass]
  have hp : (2 : ℝ) ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
  rw [hp]
  have hG : (0 : ℝ) < ((2 * m + 1).factorial : ℝ) := by positivity
  rw [show (c : ℝ) * ((4 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 / ((2 * m + 1).factorial : ℝ)) =
      ((4 : ℝ) ^ m * (c * (m.factorial : ℝ) ^ 2)) / ((2 * m + 1).factorial : ℝ) by ring]
  rw [le_div_iff₀ hG]
  have hS : (∑ k ∈ range (m + 1), (-1 : ℝ) ^ k *
        (((m.factorial / (k.factorial * (m - k).factorial) : ℕ) : ℝ)) *
        ((a : ℝ) ^ (m + k + 1) / ((m : ℝ) + k + 1))) =
      ∑ k ∈ range (m + 1),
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
private theorem budget_generic_S10e {δ u X L c B ell s K R : ℝ} (hK : 0 ≤ K) (hu : 0 < u)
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
private theorem budget_from_facts_S10e {δ u X L s c B R K : ℝ} {n : ℕ} (hLn : L = n)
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
  exact budget_generic_S10e hK hu0 hδ0 hs0 hsX' hthr hell hlog
    (by rw [hLn]; positivity) hR0 hR hnum

/-- Per row form of the numeric leaf, from rational facts about one row of Table 2 on page 13. -/

private theorem numeric_low_of_row_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hL0 : r.logIndex ≠ 0)
    (c s bQ : ℚ) (hs0 : 0 < s)
    (hratio : 2 * (∑ k ∈ range (r.m + 1), (-1 : ℚ) ^ k *
        ((r.m.factorial / (k.factorial * (r.m - k).factorial) : ℕ) : ℚ) *
        ((r.aQ + 1 / 10000) ^ (r.m + k + 1) / ((r.m + k + 1 : ℕ) : ℚ))) *
        ((2 * r.m + 1).factorial : ℚ) ≤ c * (r.m.factorial : ℚ) ^ 2)
    (hu34 : 1 / 2 ^ 34 ≤ r.uQ) (hu1 : r.uQ < 1)
    (hsX : s ^ 2 * (1 + r.deltaQ) ≤ (2718 / 1000) ^ r.logIndex * (1 - r.uQ))
    (hell : 0 < (r.logIndex : ℚ) - r.uQ - r.deltaQ - 34 * (6931471808 / 10 ^ 10))
    (hB : lowZeroBudget r.logIndex + highZeroBudget r.logIndex = (bQ : ℝ))
    (hnum : (205022 / 10 ^ 8 : ℚ) / (r.uQ * s) +
        2 * (1 + r.deltaQ) * r.logIndex * c /
          ((r.logIndex : ℚ) - r.uQ - r.deltaQ - 34 * (6931471808 / 10 ^ 10)) +
        1 / (2 * s ^ 4) < 1 + r.deltaQ / 2 - bQ) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 -
          (lowZeroBudget r.logIndex + highZeroBudget r.logIndex)) := by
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
  refine budget_from_facts_S10e (δ := (r.deltaQ : ℝ)) (u := (r.uQ : ℝ)) (s := (s : ℝ))
    (c := (c : ℝ)) (L := (r.logIndex : ℝ)) (n := r.logIndex) rfl hXeq
    f5 f1 f2 f6 f3 f4 hR0 hrat (by norm_num) ?_
  rw [hB]
  have h := (Rat.cast_lt (K := ℝ)).mpr hnum
  push_cast at h ⊢
  linarith

/-- The index L = log (4 10^18) of the first row of Table 2 lies between 61 log 2 and 62 log 2,
with the log 2 bounds of Mathlib. -/
private theorem log_evenBase_bounds_S1k :
    61 * (6931471803 / 10 ^ 10 : ℝ) < Real.log ((evenBase : ℕ) : ℝ) ∧
      Real.log ((evenBase : ℕ) : ℝ) < 62 * (6931471808 / 10 ^ 10 : ℝ) := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have hlo : (2 : ℝ) ^ 61 ≤ ((evenBase : ℕ) : ℝ) := by norm_num [evenBase]
  have hhi : ((evenBase : ℕ) : ℝ) ≤ (2 : ℝ) ^ 62 := by norm_num [evenBase]
  have hl1 := Real.log_le_log (by positivity) hlo
  have hl2 := Real.log_le_log (by norm_num [evenBase]) hhi
  rw [Real.log_pow] at hl1 hl2
  push_cast at hl1 hl2
  constructor
  · norm_num at h1 ⊢; linarith
  · norm_num at h2 ⊢
    nlinarith

/-- Per row form of the numeric leaf for the first row of Table 2 on page 13, threshold 4 10^18,
from rational facts about the row; L = log (4 10^18) enters through log_evenBase_bounds_S1k. -/
private theorem numeric_row0_of_facts_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hL0 : r.logIndex = 0)
    (c s bQ : ℚ) (hs0 : 0 < s)
    (hratio : 2 * (∑ k ∈ range (r.m + 1), (-1 : ℚ) ^ k *
        ((r.m.factorial / (k.factorial * (r.m - k).factorial) : ℕ) : ℚ) *
        ((r.aQ + 1 / 10000) ^ (r.m + k + 1) / ((r.m + k + 1 : ℕ) : ℚ))) *
        ((2 * r.m + 1).factorial : ℚ) ≤ c * (r.m.factorial : ℚ) ^ 2)
    (hu34 : 1 / 2 ^ 34 ≤ r.uQ) (hu1 : r.uQ < 1)
    (hsX : s ^ 2 * (1 + r.deltaQ) ≤ 4 * 10 ^ 18 * (1 - r.uQ))
    (hell : 0 < 61 * (6931471803 / 10 ^ 10 : ℚ) - r.uQ - r.deltaQ - 34 * (6931471808 / 10 ^ 10))
    (hB : lowZeroBudget r.logIndex + highZeroBudget r.logIndex = (bQ : ℝ))
    (hnum : (205022 / 10 ^ 8 : ℚ) / (r.uQ * s) +
        2 * (1 + r.deltaQ) * (62 * (6931471808 / 10 ^ 10)) * c /
          (61 * (6931471803 / 10 ^ 10 : ℚ) - r.uQ - r.deltaQ - 34 * (6931471808 / 10 ^ 10)) +
        1 / (2 * s ^ 4) < 1 + r.deltaQ / 2 - bQ) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 -
          (lowZeroBudget r.logIndex + highZeroBudget r.logIndex)) := by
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
  have f1 : (1 : ℝ) / 2 ^ 34 ≤ u := by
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
  have f4 : 0 < 61 * (6931471803 / 10 ^ 10 : ℝ) - u - δ - 34 * (6931471808 / 10 ^ 10) := by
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
  have hlogu : -(34 * Real.log 2) ≤ Real.log u := by
    have h1 : Real.log ((1 : ℝ) / 2 ^ 34) ≤ Real.log u := Real.log_le_log (by positivity) f1
    rw [one_div, Real.log_inv, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hlogE : Real.log u ≤ Real.log (Real.exp u - 1) := Real.log_le_log hu0 hE
  have hl2 := Real.log_two_lt_d9
  have hLb := log_evenBase_bounds_S1k
  rw [← hLdef] at hLb
  have hlog : 61 * (6931471803 / 10 ^ 10 : ℝ) - u - δ - 34 * (6931471808 / 10 ^ 10) ≤
      Real.log (X * (Real.exp u - 1)) := by
    rw [Real.log_mul hX0.ne' (by linarith), hlogX]
    norm_num at hl2 hLb ⊢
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
        (61 * (6931471803 / 10 ^ 10 : ℝ) - u - δ - 34 * (6931471808 / 10 ^ 10)) ≤
      2 * (1 + δ) * (62 * (6931471808 / 10 ^ 10)) * (c : ℝ) /
        (61 * (6931471803 / 10 ^ 10 : ℝ) - u - δ - 34 * (6931471808 / 10 ^ 10)) := by
    apply div_le_div_of_nonneg_right _ f4.le
    have : L ≤ 62 * (6931471808 / 10 ^ 10 : ℝ) := hLb.2.le
    have h1d : (0 : ℝ) ≤ 2 * (1 + δ) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h1d) hc0
  norm_num at h hmono ⊢
  linarith

/-- PROVED form of the MEDIUM leaf endpoint_budget_numeric_row0 of SPLIT_endpoint_budget_numeric.lean,
page 9 display 2.64 at the endpoint of the Table 2 row log index 4e18 on page 13, identical statement.
Certificate: tail ratio at most 199/6250, sqrt X at least 1999000000, budget 61181/100000. -/
private theorem endpoint_budget_numeric_row0_S1k (r : PrintedRow) (hr : r = ⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 -
          (lowZeroBudget r.logIndex + highZeroBudget r.logIndex)) := by
  subst hr
  exact numeric_row0_of_facts_S1k (by simp [tableTwo]) rfl (199 / 6250) 1999000000 (61181 / 100000)
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (by simp [lowZeroBudget, highZeroBudget]; norm_num) (by decide +kernel)

/-- PROVED form of the MEDIUM leaf endpoint_budget_numeric_row43 of SPLIT_endpoint_budget_numeric.lean,
page 9 display 2.64 at the endpoint of the Table 2 row log index 43 on page 13, identical statement.
Certificate: tail ratio at most 1659/50000, sqrt X at least 2169000000, budget 30843/50000. -/
private theorem endpoint_budget_numeric_row43_S1k (r : PrintedRow) (hr : r = ⟨43, 5, 33490, 291316980, 92, 2147, 38753947⟩) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 -
          (lowZeroBudget r.logIndex + highZeroBudget r.logIndex)) := by
  subst hr
  exact numeric_low_of_row_S1k (by simp [tableTwo]) (by decide) (1659 / 50000) 2169000000
    (30843 / 50000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by simp [lowZeroBudget, highZeroBudget]; norm_num) (by decide +kernel)

/-- PROVED form of the MEDIUM leaf endpoint_budget_numeric_row44 of SPLIT_endpoint_budget_numeric.lean,
page 9 display 2.64 at the endpoint of the Table 2 row log index 44 on page 13, identical statement.
Certificate: tail ratio at most 3273/100000, sqrt X at least 3576000000, budget 14457/25000. -/
private theorem endpoint_budget_numeric_row44_S1k (r : PrintedRow) (hr : r = ⟨44, 6, 23300, 488509984, 92, 2324, 61162616⟩) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 -
          (lowZeroBudget r.logIndex + highZeroBudget r.logIndex)) := by
  subst hr
  exact numeric_low_of_row_S1k (by simp [tableTwo]) (by decide) (3273 / 100000) 3576000000
    (14457 / 25000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by simp [lowZeroBudget, highZeroBudget]; norm_num) (by decide +kernel)

/-- PROVED form of the MEDIUM leaf endpoint_budget_numeric_row45 of SPLIT_endpoint_budget_numeric.lean,
page 9 display 2.64 at the endpoint of the Table 2 row log index 45 on page 13, identical statement.
Certificate: tail ratio at most 3419/100000, sqrt X at least 5896000000, budget 55243/100000. -/
private theorem endpoint_budget_numeric_row45_S1k (r : PrintedRow) (hr : r = ⟨45, 7, 16280, 797398875, 92, 2494, 95381241⟩) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 -
          (lowZeroBudget r.logIndex + highZeroBudget r.logIndex)) := by
  subst hr
  exact numeric_low_of_row_S1k (by simp [tableTwo]) (by decide) (3419 / 100000) 5896000000
    (55243 / 100000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by simp [lowZeroBudget, highZeroBudget]; norm_num) (by decide +kernel)

/-- PROVED form of the MEDIUM leaf endpoint_budget_numeric_row46 of SPLIT_endpoint_budget_numeric.lean,
page 9 display 2.64 at the endpoint of the Table 2 row log index 46 on page 13, identical statement.
Certificate: tail ratio at most 3671/100000, sqrt X at least 9721000000, budget 6647/12500. -/
private theorem endpoint_budget_numeric_row46_S1k (r : PrintedRow) (hr : r = ⟨46, 8, 11340, 1284120197, 92, 2651, 148306019⟩) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 -
          (lowZeroBudget r.logIndex + highZeroBudget r.logIndex)) := by
  subst hr
  exact numeric_low_of_row_S1k (by simp [tableTwo]) (by decide) (3671 / 100000) 9721000000
    (6647 / 12500) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by simp [lowZeroBudget, highZeroBudget]; norm_num) (by decide +kernel)

/-- PROVED form of the MEDIUM leaf endpoint_budget_numeric_row47 of SPLIT_endpoint_budget_numeric.lean,
page 9 display 2.64 at the endpoint of the Table 2 row log index 47 on page 13, identical statement.
Certificate: tail ratio at most 887/20000, sqrt X at least 16020000000, budget 25857/50000. -/
private theorem endpoint_budget_numeric_row47_S1k (r : PrintedRow) (hr : r = ⟨47, 9, 8080, 1996029891, 92, 2836, 227619375⟩) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 -
          (lowZeroBudget r.logIndex + highZeroBudget r.logIndex)) := by
  subst hr
  exact numeric_low_of_row_S1k (by simp [tableTwo]) (by decide) (887 / 20000) 16020000000
    (25857 / 50000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by simp [lowZeroBudget, highZeroBudget]; norm_num) (by decide +kernel)

/-- PROVED form of the MEDIUM leaf endpoint_budget_numeric_row48 of SPLIT_endpoint_budget_numeric.lean,
page 9 display 2.64 at the endpoint of the Table 2 row log index 48 on page 13, identical statement.
Certificate: tail ratio at most 2451/50000, sqrt X at least 26420000000, budget 47977/100000. -/
private theorem endpoint_budget_numeric_row48_S1k (r : PrintedRow) (hr : r = ⟨48, 11, 6000, 3204848430, 93, 3050, 346582570⟩) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 -
          (lowZeroBudget r.logIndex + highZeroBudget r.logIndex)) := by
  subst hr
  exact numeric_low_of_row_S1k (by simp [tableTwo]) (by decide) (2451 / 50000) 26420000000
    (47977 / 100000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by simp [lowZeroBudget, highZeroBudget]; norm_num) (by decide +kernel)

/-- PROVED form of the MEDIUM leaf endpoint_budget_numeric_row49 of SPLIT_endpoint_budget_numeric.lean,
page 9 display 2.64 at the endpoint of the Table 2 row log index 49 on page 13, identical statement.
Certificate: tail ratio at most 4583/100000, sqrt X at least 43560000000, budget 8477/20000. -/
private theorem endpoint_budget_numeric_row49_S1k (r : PrintedRow) (hr : r = ⟨49, 15, 4682, 5415123831, 93, 3275, 518958776⟩) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 -
          (lowZeroBudget r.logIndex + highZeroBudget r.logIndex)) := by
  subst hr
  exact numeric_low_of_row_S1k (by simp [tableTwo]) (by decide) (4583 / 100000) 43560000000
    (8477 / 20000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by simp [lowZeroBudget, highZeroBudget]; norm_num) (by decide +kernel)

/-- PROVED form of the MEDIUM leaf endpoint_budget_numeric_row50 of SPLIT_endpoint_budget_numeric.lean,
page 9 display 2.64 at the endpoint of the Table 2 row log index 50 on page 13, identical statement.
Certificate: tail ratio at most 2757/50000, sqrt X at least 71810000000, budget 18667/50000. -/
private theorem endpoint_budget_numeric_row50_S1k (r : PrintedRow) (hr : r = ⟨50, 20, 3889, 8466793105, 93, 3543, 753575355⟩) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 -
          (lowZeroBudget r.logIndex + highZeroBudget r.logIndex)) := by
  subst hr
  exact numeric_low_of_row_S1k (by simp [tableTwo]) (by decide) (2757 / 50000) 71810000000
    (18667 / 50000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by simp [lowZeroBudget, highZeroBudget]; norm_num) (by decide +kernel)

/-- PROVED form of the MEDIUM leaf endpoint_budget_numeric_row51 of SPLIT_endpoint_budget_numeric.lean,
page 9 display 2.64 at the endpoint of the Table 2 row log index 51 on page 13, identical statement.
Certificate: tail ratio at most 7709/100000, sqrt X at least 118400000000, budget 1541/5000. -/
private theorem endpoint_budget_numeric_row51_S1k (r : PrintedRow) (hr : r = ⟨51, 28, 3625, 12399463961, 93, 3849, 1037917449⟩) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 -
          (lowZeroBudget r.logIndex + highZeroBudget r.logIndex)) := by
  subst hr
  exact numeric_low_of_row_S1k (by simp [tableTwo]) (by decide) (7709 / 100000) 118400000000
    (1541 / 5000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by simp [lowZeroBudget, highZeroBudget]; norm_num) (by decide +kernel)

/-- PROVED form of the MEDIUM leaf endpoint_budget_numeric_row52 of SPLIT_endpoint_budget_numeric.lean,
page 9 display 2.64 at the endpoint of the Table 2 row log index 52 on page 13, identical statement.
Certificate: tail ratio at most 11711/100000, sqrt X at least 195200000000, budget 11649/50000. -/
private theorem endpoint_budget_numeric_row52_S1k (r : PrintedRow) (hr : r = ⟨52, 39, 3803, 16139006408, 93, 4127, 1313524036⟩) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 -
          (lowZeroBudget r.logIndex + highZeroBudget r.logIndex)) := by
  subst hr
  exact numeric_low_of_row_S1k (by simp [tableTwo]) (by decide) (11711 / 100000) 195200000000
    (11649 / 50000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by simp [lowZeroBudget, highZeroBudget]; norm_num) (by decide +kernel)

/-- PROVED form of the MEDIUM leaf endpoint_budget_numeric_row53 of SPLIT_endpoint_budget_numeric.lean,
page 9 display 2.64 at the endpoint of the Table 2 row log index 53 on page 13, identical statement.
Certificate: tail ratio at most 8299/50000, sqrt X at least 321800000000, budget 8531/50000. -/
private theorem endpoint_budget_numeric_row53_S1k (r : PrintedRow) (hr : r = ⟨53, 48, 4088, 18290358817, 93, 4301, 1524171138⟩) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 -
          (lowZeroBudget r.logIndex + highZeroBudget r.logIndex)) := by
  subst hr
  exact numeric_low_of_row_S1k (by simp [tableTwo]) (by decide) (8299 / 50000) 321800000000
    (8531 / 50000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by simp [lowZeroBudget, highZeroBudget]; norm_num) (by decide +kernel)

/-- PROVED form of the MEDIUM leaf endpoint_budget_numeric_row54 of SPLIT_endpoint_budget_numeric.lean,
page 9 display 2.64 at the endpoint of the Table 2 row log index 54 on page 13, identical statement.
Certificate: tail ratio at most 20681/100000, sqrt X at least 530500000000, budget 2559/20000. -/
private theorem endpoint_budget_numeric_row54_S1k (r : PrintedRow) (hr : r = ⟨54, 54, 4311, 19412056863, 93, 4398, 1670398039⟩) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 -
          (lowZeroBudget r.logIndex + highZeroBudget r.logIndex)) := by
  subst hr
  exact numeric_low_of_row_S1k (by simp [tableTwo]) (by decide) (20681 / 100000) 530500000000
    (2559 / 20000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by simp [lowZeroBudget, highZeroBudget]; norm_num) (by decide +kernel)

/-- PROVED form of the MEDIUM leaf endpoint_budget_numeric_row55 of SPLIT_endpoint_budget_numeric.lean,
page 9 display 2.64 at the endpoint of the Table 2 row log index 55 on page 13, identical statement.
Certificate: tail ratio at most 23639/100000, sqrt X at least 874700000000, budget 10257/100000. -/
private theorem endpoint_budget_numeric_row55_S1k (r : PrintedRow) (hr : r = ⟨55, 56, 4386, 19757119193, 93, 4445, 1770251249⟩) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 -
          (lowZeroBudget r.logIndex + highZeroBudget r.logIndex)) := by
  subst hr
  exact numeric_low_of_row_S1k (by simp [tableTwo]) (by decide) (23639 / 100000) 874700000000
    (10257 / 100000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by simp [lowZeroBudget, highZeroBudget]; norm_num) (by decide +kernel)

/-- PROVED form of the MEDIUM leaf endpoint_budget_numeric_row56 of SPLIT_endpoint_budget_numeric.lean,
page 9 display 2.64 at the endpoint of the Table 2 row log index 56 on page 13, identical statement.
Certificate: tail ratio at most 12807/50000, sqrt X at least 1442000000000, budget 8457/100000. -/
private theorem endpoint_budget_numeric_row56_S1k (r : PrintedRow) (hr : r = ⟨56, 59, 4508, 20210075547, 93, 4481, 1838818070⟩) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 -
          (lowZeroBudget r.logIndex + highZeroBudget r.logIndex)) := by
  subst hr
  exact numeric_low_of_row_S1k (by simp [tableTwo]) (by decide) (12807 / 50000) 1442000000000
    (8457 / 100000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by simp [lowZeroBudget, highZeroBudget]; norm_num) (by decide +kernel)

/-- PROVED form of the MEDIUM leaf endpoint_budget_numeric_row57 of SPLIT_endpoint_budget_numeric.lean,
page 9 display 2.64 at the endpoint of the Table 2 row log index 57 on page 13, identical statement.
Certificate: tail ratio at most 1689/6250, sqrt X at least 2377000000000, budget 941/12500. -/
private theorem endpoint_budget_numeric_row57_S1k (r : PrintedRow) (hr : r = ⟨57, 59, 4506, 20219045843, 93, 4496, 1886389443⟩) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 -
          (lowZeroBudget r.logIndex + highZeroBudget r.logIndex)) := by
  subst hr
  exact numeric_low_of_row_S1k (by simp [tableTwo]) (by decide) (1689 / 6250) 2377000000000
    (941 / 12500) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by simp [lowZeroBudget, highZeroBudget]; norm_num) (by decide +kernel)

/-- LEAF: page 9 display 2.64 at the row endpoint with the zero sum replaced by the two
per row budgets, a finite numeric check over sixteen rows of Table 2 on page 13, using
the weight integrals and the nu term of page 9. Uncertified margin 0.01069 at row 57,
0.27479 at log 4e18, in units of (e^u - 1) X. Class MEDIUM. -/
theorem endpoint_budget_numeric {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 -
          (lowZeroBudget r.logIndex + highZeroBudget r.logIndex)) := by
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact endpoint_budget_numeric_row0_S1k _ rfl
  · exact endpoint_budget_numeric_row43_S1k _ rfl
  · exact endpoint_budget_numeric_row44_S1k _ rfl
  · exact endpoint_budget_numeric_row45_S1k _ rfl
  · exact endpoint_budget_numeric_row46_S1k _ rfl
  · exact endpoint_budget_numeric_row47_S1k _ rfl
  · exact endpoint_budget_numeric_row48_S1k _ rfl
  · exact endpoint_budget_numeric_row49_S1k _ rfl
  · exact endpoint_budget_numeric_row50_S1k _ rfl
  · exact endpoint_budget_numeric_row51_S1k _ rfl
  · exact endpoint_budget_numeric_row52_S1k _ rfl
  · exact endpoint_budget_numeric_row53_S1k _ rfl
  · exact endpoint_budget_numeric_row54_S1k _ rfl
  · exact endpoint_budget_numeric_row55_S1k _ rfl
  · exact endpoint_budget_numeric_row56_S1k _ rfl
  · exact endpoint_budget_numeric_row57_S1k _ rfl
  all_goals (exfalso; norm_num at hlow)

end NumericLeafHelpers

theorem table_endpoint_budget_low_split {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 - zeroError r.m r.deltaQ r.uQ (rowEndpointX r)) := by
  have hL0 : 0 ≤ lowZeroBudget r.logIndex := by
    simpa using endpoint_low_height_zero_sum hr hlow ∅
  have hH0 : 0 ≤ highZeroBudget r.logIndex := by
    simpa using endpoint_high_height_zero_tail hr hlow ∅
  have hZ : zeroError r.m r.deltaQ r.uQ (rowEndpointX r) ≤
      lowZeroBudget r.logIndex + highZeroBudget r.logIndex := by
    unfold zeroError
    refine tsum_le_of_sum_le' (by linarith) (fun s => ?_)
    rw [← Finset.sum_filter_add_sum_filter_not s (fun ρ => |ρ.1.im| ≤ 30610000000)]
    exact add_le_add (endpoint_low_height_zero_sum hr hlow s)
      (endpoint_high_height_zero_tail hr hlow s)
  have hs := table_small_steps r hr
  have hδ : (0 : ℝ) < r.deltaQ := by exact_mod_cast hs.1
  have hu : (0 : ℝ) < r.uQ := by
    have h := (Rat.cast_le (K := ℝ)).mpr hs.2.2.1
    have h2 : (0 : ℝ) < ((1 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    linarith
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
  refine (endpoint_budget_numeric hr hlow).trans_le ?_
  apply mul_le_mul_of_nonneg_left _ hP.le
  linarith

end LeanLab.KadiriLumley2014.Task92
