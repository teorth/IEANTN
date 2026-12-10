/-
P0059, Kadiri and Lumley 2014, arXiv 1407.7902v1, page 5 display 2.28, page 6 Theorem 2.4 a,
page 7 display 2.47, page 9 display 2.59 with sigma0 = 1, and Table 2 on page 13.
SPLIT of the HARD leaf endpoint_high_height_zero_tail of SPLIT_table_endpoint_budget_low.lean,
the zeros of ordinate above H = 3.061e10 for the sixteen rows of log index at most 57,
ROUTE BURST S1 burst-20261127, unit S1-05.
The route is the one the tablehigh steps of burst-20261124 used for rows 58 to 150: the zeros
between 3.061e10 and 3e12 lie on the critical line by Platt and Trudgian 2021, the existing leaf
verified_height_three_e12_S10, so display 2.28 with X^(-1/2) applies; above 3e12 display 2.28 with
X^(beta - 1) at most 1. Both ranges then need only display 2.47 for the reciprocal powers, here
the new HARD leaf endpoint_power_tail_low_S1k with the constant 2. The B41 term with the
corrected S5 of display 2.44 and the zero density input are no longer used for these rows.
Certified rational products: middle at most 4.5e-11, top at most 1.1e-11, both against 1e-5,
while every highZeroBudget value is at least 0.00764.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.PROVE_endpoint_budget_numeric_low
import LeanLab.KadiriLumley2014.PROOF_power_tail_generic_task4515

namespace LeanLab.KadiriLumley2014.Task92
open Real Set MeasureTheory Finset
open Task64

/-- s^2 is at most the endpoint X = 4 10^18 / (e^u (1 + delta)) of the first row of Table 2 when
s^2 (1 + delta) is at most 4 10^18 (1 - u). -/
theorem sq_le_endpoint_row0_S1k {r : PrintedRow} (hL0 : r.logIndex = 0) {s : ℝ}
    (hδ0 : (0 : ℝ) ≤ r.deltaQ) (hu0 : (0 : ℝ) < r.uQ) (hu1 : (r.uQ : ℝ) < 1)
    (hsX : s ^ 2 * (1 + (r.deltaQ : ℝ)) ≤ 4 * 10 ^ 18 * (1 - (r.uQ : ℝ))) :
    s ^ 2 ≤ rowEndpointX r := by
  have hXeq : rowEndpointX r = 4 * 10 ^ 18 / (Real.exp (r.uQ : ℝ) * (1 + (r.deltaQ : ℝ))) := by
    unfold rowEndpointX PrintedRow.threshold
    rw [if_pos hL0]
    norm_num [evenBase]
  have hden : 0 < Real.exp (r.uQ : ℝ) * (1 + (r.deltaQ : ℝ)) := by positivity
  rw [hXeq, le_div_iff₀ hden]
  have he1 : Real.exp (r.uQ : ℝ) ≤ 1 / (1 - r.uQ) :=
    Real.exp_bound_div_one_sub_of_interval hu0.le hu1
  have h1u : 0 < 1 - (r.uQ : ℝ) := by linarith
  have hs2 : (0 : ℝ) ≤ s ^ 2 * (1 + (r.deltaQ : ℝ)) := by positivity
  have h3 : s ^ 2 * (1 + (r.deltaQ : ℝ)) * Real.exp (r.uQ : ℝ) ≤
      s ^ 2 * (1 + (r.deltaQ : ℝ)) * (1 / (1 - r.uQ)) :=
    mul_le_mul_of_nonneg_left he1 hs2
  have h2 : s ^ 2 * (1 + (r.deltaQ : ℝ)) * (1 / (1 - r.uQ)) ≤ 4 * 10 ^ 18 := by
    rw [mul_one_div, div_le_iff₀ h1u]
    linarith
  nlinarith

/-- Middle numeric bound for the first row of Table 2, as mid_numeric_of_row_S10f with the
threshold 4 10^18 in place of e^L. -/
theorem mid_numeric_row0_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hL0 : r.logIndex = 0)
    (q j s : ℚ) (hq : 0 ≤ q) (hj : 0 < j) (hs0 : 0 < s)
    (hQ : ((1 + r.deltaQ) ^ (2 * r.m + 3) - 1) / (r.deltaQ * (2 * r.m + 3)) ≤ q ^ 2)
    (hj2 : j ^ 2 ≤ 2 * r.m + 1)
    (hsX : s ^ 2 * (1 + r.deltaQ) ≤ 4 * 10 ^ 18 * (1 - r.uQ))
    (hnum : q * ((2 * r.m + 1).factorial : ℚ) / ((r.m.factorial : ℚ) * j) * 3 /
        (r.uQ * r.deltaQ ^ r.m) * (1 / (30610000000 : ℚ) ^ r.m) * (1 / s) ≤ 1 / 100000) :
    higherFactor r.m r.deltaQ * (Real.exp r.uQ + 1) / ((Real.exp r.uQ - 1) * (r.deltaQ : ℝ) ^ r.m) *
        (1 / (30610000000 : ℝ) ^ r.m) * rowEndpointX r ^ ((1 : ℝ) / 2 - 1) ≤ 1 / 100000 := by
  obtain ⟨hδ, hu, hu2⟩ := row_reals_S10f hr
  have hC := factor_le_S10f r.m (q := (q : ℝ)) (j := (j : ℝ)) hδ hu hu2 (by exact_mod_cast hq)
    (by exact_mod_cast hQ) (by exact_mod_cast hj) (by exact_mod_cast hj2)
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs0
  have hsq : (s : ℝ) ^ 2 ≤ rowEndpointX r := by
    refine sq_le_endpoint_row0_S1k hL0 hδ.le hu (by linarith) ?_
    have h := (Rat.cast_le (K := ℝ)).mpr hsX
    push_cast at h ⊢
    linarith
  have hXs := rpow_half_le_S10f hsR hsq
  have hN : ((q : ℝ) * ((2 * r.m + 1).factorial : ℝ) / ((r.m.factorial : ℝ) * j) * 3 /
      ((r.uQ : ℝ) * (r.deltaQ : ℝ) ^ r.m) * (1 / (30610000000 : ℝ) ^ r.m) * (1 / (s : ℝ)) ≤
        1 / 100000) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hnum
    push_cast at h ⊢
    linarith
  have hA := mul_le_mul_of_nonneg_right hC (by positivity :
    (0 : ℝ) ≤ 1 / (30610000000 : ℝ) ^ r.m)
  have hA0 : 0 ≤ higherFactor r.m r.deltaQ * (Real.exp r.uQ + 1) /
      ((Real.exp r.uQ - 1) * (r.deltaQ : ℝ) ^ r.m) * (1 / (30610000000 : ℝ) ^ r.m) := by
    have he : 0 < Real.exp (r.uQ : ℝ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
    have := higherFactor_nonneg_S10 r.m hδ.le
    positivity
  have hB0 := hA0.trans hA
  exact (mul_le_mul hA hXs (Real.rpow_nonneg (by nlinarith) _) hB0).trans hN

/-- 1 is at most the row endpoint once s^2 is, for s at least 1. -/
theorem one_le_endpoint_of_sq_S1k {r : PrintedRow} {s : ℝ} (hs : 1 ≤ s)
    (hsq : s ^ 2 ≤ rowEndpointX r) : 1 ≤ rowEndpointX r := by
  nlinarith

#print axioms sq_le_endpoint_row0_S1k
#print axioms mid_numeric_row0_S1k
#print axioms one_le_endpoint_of_sq_S1k

end LeanLab.KadiriLumley2014.Task92
