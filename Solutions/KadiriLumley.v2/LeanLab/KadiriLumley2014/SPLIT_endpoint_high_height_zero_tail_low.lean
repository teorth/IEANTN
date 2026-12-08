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

/-- LEAF: page 7 display 2.47 for both signs of the ordinate, at the heights H = 3.061e10 of
Platt 2011 and H = 3e12 of Platt and Trudgian 2021, for the parameter m of the sixteen rows of
log index at most 57 of Table 2 on page 13, where m runs from 5 to 59. From the Riemann von
Mangoldt count with Rosser's error, input b of Theorem 2.4 on page 6, by partial summation.
Uncertified main term twice (log (H / 2 pi) / m + 1 / m^2) / (2 pi), largest at m = 5 and
H = 3e12 with value about 1.73, below the stated 2; the Rosser error adds about 1e-10 relative.
The lab proves a one sign tsum form at 3.061e10 from RosserCountBound as the private power_tail
of ZeroBounds259. Class HARD. -/
theorem endpoint_power_tail_low_S1k {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57) {H : ℝ} (hH : H = 30610000000 ∨ H = 3000000000000)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ H),
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1) ≤
      2 / H ^ r.m := by
  exact endpoint_power_tail_low_task4515 hr hlow hH s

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

/-- Generic assembly for one row: zeros above 3.061e10 split at 3e12, from the pointwise bounds
zeroSummand_le_rpow_S10 and zeroSummand_le_top_S10, the Platt and Trudgian height, the power
tail leaf and the two numeric bounds; the total is at most 4e-5. -/
theorem high_tail_of_facts_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57)
    (hX1 : 1 ≤ rowEndpointX r)
    (hmid : higherFactor r.m r.deltaQ * (Real.exp r.uQ + 1) /
        ((Real.exp r.uQ - 1) * (r.deltaQ : ℝ) ^ r.m) *
        (1 / (30610000000 : ℝ) ^ r.m) * rowEndpointX r ^ ((1 : ℝ) / 2 - 1) ≤ 1 / 100000)
    (htop : higherFactor r.m r.deltaQ * (Real.exp r.uQ + 1) /
        ((Real.exp r.uQ - 1) * (r.deltaQ : ℝ) ^ r.m) *
        (1 / (3000000000000 : ℝ) ^ r.m) ≤ 1 / 100000)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ 4 / 100000 := by
  obtain ⟨hδ, hu, hu2⟩ := row_reals_S10f hr
  have he : 0 < Real.exp (r.uQ : ℝ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  set C := higherFactor r.m r.deltaQ * (Real.exp r.uQ + 1) /
      ((Real.exp r.uQ - 1) * (r.deltaQ : ℝ) ^ r.m) with hCdef
  have hC : 0 ≤ C :=
    div_nonneg (mul_nonneg (higherFactor_nonneg_S10 r.m hδ.le) (by positivity))
      (mul_pos he (pow_pos hδ _)).le
  have hXh : 0 ≤ rowEndpointX r ^ ((1 : ℝ) / 2 - 1) := Real.rpow_nonneg (by linarith) _
  set t := s.filter (fun ρ => ¬ |ρ.1.im| ≤ 30610000000) with ht
  rw [← Finset.sum_filter_add_sum_filter_not t (fun ρ => |ρ.1.im| ≤ 3000000000000)]
  have hmidS : ∑ ρ ∈ t.filter (fun ρ => |ρ.1.im| ≤ 3000000000000),
      zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ 2 / 100000 := by
    have hsub : t.filter (fun ρ => |ρ.1.im| ≤ 3000000000000) =
        (s.filter (fun ρ => |ρ.1.im| ≤ 3000000000000)).filter
          (fun ρ => ¬ |ρ.1.im| ≤ 30610000000) := by
      rw [ht, Finset.filter_filter, Finset.filter_filter]
      exact Finset.filter_congr (fun ρ _ => and_comm)
    rw [hsub]
    calc ∑ ρ ∈ (s.filter (fun ρ => |ρ.1.im| ≤ 3000000000000)).filter
            (fun ρ => ¬ |ρ.1.im| ≤ 30610000000),
          zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ
        ≤ ∑ ρ ∈ (s.filter (fun ρ => |ρ.1.im| ≤ 3000000000000)).filter
            (fun ρ => ¬ |ρ.1.im| ≤ 30610000000),
            C * ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1)) *
              rowEndpointX r ^ ((1 : ℝ) / 2 - 1) := by
          refine Finset.sum_le_sum (fun ρ hρ => ?_)
          have hρ1 := Finset.mem_filter.mp hρ
          have hρ2 := (Finset.mem_filter.mp hρ1.1).2
          have hre := verified_height_three_e12_S10 ρ hρ2
          have h := zeroSummand_le_rpow_S10 r.m (X := rowEndpointX r) hδ hu (by linarith) ρ
            (by linarith [hρ1.2])
          rw [hre] at h
          exact h
      _ = C * (∑ ρ ∈ (s.filter (fun ρ => |ρ.1.im| ≤ 3000000000000)).filter
            (fun ρ => ¬ |ρ.1.im| ≤ 30610000000),
            (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1)) *
              rowEndpointX r ^ ((1 : ℝ) / 2 - 1) := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ C * (2 / (30610000000 : ℝ) ^ r.m) * rowEndpointX r ^ ((1 : ℝ) / 2 - 1) := by
          gcongr
          exact endpoint_power_tail_low_S1k hr hlow (Or.inl rfl) _
      _ = 2 * (C * (1 / (30610000000 : ℝ) ^ r.m) * rowEndpointX r ^ ((1 : ℝ) / 2 - 1)) := by
          ring
      _ ≤ 2 / 100000 := by linarith
  have htopS : ∑ ρ ∈ t.filter (fun ρ => ¬ |ρ.1.im| ≤ 3000000000000),
      zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ 2 / 100000 := by
    calc ∑ ρ ∈ t.filter (fun ρ => ¬ |ρ.1.im| ≤ 3000000000000),
          zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ
        ≤ ∑ ρ ∈ t.filter (fun ρ => ¬ |ρ.1.im| ≤ 3000000000000),
            C * ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1)) := by
          refine Finset.sum_le_sum (fun ρ hρ => ?_)
          have hρ' := (Finset.mem_filter.mp hρ).2
          exact zeroSummand_le_top_S10 r.m hδ hu hX1 ρ (by linarith)
      _ = C * ∑ ρ ∈ t.filter (fun ρ => ¬ |ρ.1.im| ≤ 3000000000000),
            (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C * (2 / (3000000000000 : ℝ) ^ r.m) :=
          mul_le_mul_of_nonneg_left (endpoint_power_tail_low_S1k hr hlow (Or.inr rfl) t) hC
      _ = 2 * (C * (1 / (3000000000000 : ℝ) ^ r.m)) := by ring
      _ ≤ 2 / 100000 := by linarith
  linarith

/-- 1 is at most the row endpoint once s^2 is, for s at least 1. -/
theorem one_le_endpoint_of_sq_S1k {r : PrintedRow} {s : ℝ} (hs : 1 ≤ s)
    (hsq : s ^ 2 ≤ rowEndpointX r) : 1 ≤ rowEndpointX r := by
  nlinarith

/-- Per row form of the split for rows of log index 43 to 57, from rational facts. -/
theorem low_row_tail_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57)
    (hL0 : r.logIndex ≠ 0) (q j s : ℚ) (hq : 0 ≤ q) (hj : 0 < j) (hs1 : 1 ≤ s)
    (hQ : ((1 + r.deltaQ) ^ (2 * r.m + 3) - 1) / (r.deltaQ * (2 * r.m + 3)) ≤ q ^ 2)
    (hj2 : j ^ 2 ≤ 2 * r.m + 1)
    (hsX : s ^ 2 * (1 + r.deltaQ) ≤ (2718 / 1000) ^ r.logIndex * (1 - r.uQ))
    (hmidN : q * ((2 * r.m + 1).factorial : ℚ) / ((r.m.factorial : ℚ) * j) * 3 /
        (r.uQ * r.deltaQ ^ r.m) * (1 / (30610000000 : ℚ) ^ r.m) * (1 / s) ≤ 1 / 100000)
    (htopN : q * ((2 * r.m + 1).factorial : ℚ) / ((r.m.factorial : ℚ) * j) * 3 /
        (r.uQ * r.deltaQ ^ r.m) * (1 / (3000000000000 : ℚ) ^ r.m) ≤ 1 / 100000)
    (hB : (4 / 100000 : ℝ) ≤ highZeroBudget r.logIndex)
    (Z : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ Z.filter (fun ρ => ¬ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ highZeroBudget r.logIndex := by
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
  exact (high_tail_of_facts_S1k hr hlow hX1 hmid htop Z).trans hB

/-- Per row form of the split for the first row of Table 2, threshold 4 10^18. -/
theorem row0_tail_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57)
    (hL0 : r.logIndex = 0) (q j s : ℚ) (hq : 0 ≤ q) (hj : 0 < j) (hs1 : 1 ≤ s)
    (hQ : ((1 + r.deltaQ) ^ (2 * r.m + 3) - 1) / (r.deltaQ * (2 * r.m + 3)) ≤ q ^ 2)
    (hj2 : j ^ 2 ≤ 2 * r.m + 1)
    (hsX : s ^ 2 * (1 + r.deltaQ) ≤ 4 * 10 ^ 18 * (1 - r.uQ))
    (hmidN : q * ((2 * r.m + 1).factorial : ℚ) / ((r.m.factorial : ℚ) * j) * 3 /
        (r.uQ * r.deltaQ ^ r.m) * (1 / (30610000000 : ℚ) ^ r.m) * (1 / s) ≤ 1 / 100000)
    (htopN : q * ((2 * r.m + 1).factorial : ℚ) / ((r.m.factorial : ℚ) * j) * 3 /
        (r.uQ * r.deltaQ ^ r.m) * (1 / (3000000000000 : ℚ) ^ r.m) ≤ 1 / 100000)
    (hB : (4 / 100000 : ℝ) ≤ highZeroBudget r.logIndex)
    (Z : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ Z.filter (fun ρ => ¬ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ highZeroBudget r.logIndex := by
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
  exact (high_tail_of_facts_S1k hr hlow hX1 hmid htop Z).trans hB

/-- Assembly: the exact statement of the HARD leaf endpoint_high_height_zero_tail of
SPLIT_table_endpoint_budget_low.lean, for the sixteen rows of log index at most 57.
CONDITIONAL ON verified_height_three_e12_S10 and endpoint_power_tail_low_S1k. -/
theorem endpoint_high_height_zero_tail_split_S1k {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ highZeroBudget r.logIndex := by
  have hr' := hr
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hlow <;> try omega
  · exact row0_tail_S1k hr' hlow rfl (11 / 10) 3 1999000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by simp [highZeroBudget]; norm_num) s
  · exact low_row_tail_S1k hr' hlow (by decide) (11 / 10) 3 2169000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by simp [highZeroBudget]; norm_num) s
  · exact low_row_tail_S1k hr' hlow (by decide) (11 / 10) 3 3576000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by simp [highZeroBudget]; norm_num) s
  · exact low_row_tail_S1k hr' hlow (by decide) (11 / 10) 3 5896000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by simp [highZeroBudget]; norm_num) s
  · exact low_row_tail_S1k hr' hlow (by decide) (11 / 10) 4 9721000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by simp [highZeroBudget]; norm_num) s
  · exact low_row_tail_S1k hr' hlow (by decide) (11 / 10) 4 16020000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by simp [highZeroBudget]; norm_num) s
  · exact low_row_tail_S1k hr' hlow (by decide) (11 / 10) 4 26420000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by simp [highZeroBudget]; norm_num) s
  · exact low_row_tail_S1k hr' hlow (by decide) (11 / 10) 5 43560000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by simp [highZeroBudget]; norm_num) s
  · exact low_row_tail_S1k hr' hlow (by decide) (11 / 10) 6 71810000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by simp [highZeroBudget]; norm_num) s
  · exact low_row_tail_S1k hr' hlow (by decide) (11 / 10) 7 118400000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by simp [highZeroBudget]; norm_num) s
  · exact low_row_tail_S1k hr' hlow (by decide) (11 / 10) 8 195200000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by simp [highZeroBudget]; norm_num) s
  · exact low_row_tail_S1k hr' hlow (by decide) (11 / 10) 9 321800000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by simp [highZeroBudget]; norm_num) s
  · exact low_row_tail_S1k hr' hlow (by decide) (11 / 10) 10 530500000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by simp [highZeroBudget]; norm_num) s
  · exact low_row_tail_S1k hr' hlow (by decide) (11 / 10) 10 874700000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by simp [highZeroBudget]; norm_num) s
  · exact low_row_tail_S1k hr' hlow (by decide) (11 / 10) 10 1442000000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by simp [highZeroBudget]; norm_num) s
  · exact low_row_tail_S1k hr' hlow (by decide) (11 / 10) 10 2377000000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by simp [highZeroBudget]; norm_num) s

/-- Assembly: the exact statement of table_endpoint_budget_low with the numeric leaf PROVED and
the zeros above 3.061e10 through the split above. CONDITIONAL ON endpoint_low_height_zero_sum,
verified_height_three_e12_S10 and endpoint_power_tail_low_S1k. -/
theorem table_endpoint_budget_low_route_S1k {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 - zeroError r.m r.deltaQ r.uQ (rowEndpointX r)) := by
  have hL0 : 0 ≤ lowZeroBudget r.logIndex := by
    simpa using endpoint_low_height_zero_sum hr hlow ∅
  have hH0 : 0 ≤ highZeroBudget r.logIndex := by
    simpa using endpoint_high_height_zero_tail_split_S1k hr hlow ∅
  have hZ : zeroError r.m r.deltaQ r.uQ (rowEndpointX r) ≤
      lowZeroBudget r.logIndex + highZeroBudget r.logIndex := by
    unfold zeroError
    refine tsum_le_of_sum_le' (by linarith) (fun s => ?_)
    rw [← Finset.sum_filter_add_sum_filter_not s (fun ρ => |ρ.1.im| ≤ 30610000000)]
    exact add_le_add (endpoint_low_height_zero_sum hr hlow s)
      (endpoint_high_height_zero_tail_split_S1k hr hlow s)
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
  refine (endpoint_budget_numeric_proved_S1k hr hlow).trans_le ?_
  apply mul_le_mul_of_nonneg_left _ hP.le
  linarith

/-- Assembly: the exact statement of Task92.table_endpoint_budget of Decomp92.lean for all twenty
rows of Table 2. CONDITIONAL ON six HARD leaves: endpoint_low_height_zero_sum,
endpoint_power_tail_low_S1k, verified_height_three_e12_S10, endpoint_low_height_envelope_high_S10,
endpoint_mid_power_tail_S10 and endpoint_top_power_tail_S10, the last two with the new power tail
leaf being three cases of display 2.47. No B41 term and no zero density input remain. -/
theorem table_endpoint_budget_route_S1k {r : PrintedRow} (hr : r ∈ tableTwo) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 - zeroError r.m r.deltaQ r.uQ (rowEndpointX r)) := by
  by_cases h : r.logIndex ≤ 57
  · exact table_endpoint_budget_low_route_S1k hr h
  · exact table_endpoint_budget_high_numeric_closed_S10f hr (by omega)

#print axioms endpoint_power_tail_low_S1k
#print axioms sq_le_endpoint_row0_S1k
#print axioms mid_numeric_row0_S1k
#print axioms high_tail_of_facts_S1k
#print axioms one_le_endpoint_of_sq_S1k
#print axioms low_row_tail_S1k
#print axioms row0_tail_S1k
#print axioms endpoint_high_height_zero_tail_split_S1k
#print axioms table_endpoint_budget_low_route_S1k
#print axioms table_endpoint_budget_route_S1k

end LeanLab.KadiriLumley2014.Task92
