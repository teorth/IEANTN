/-
P0059, Kadiri and Lumley 2014, arXiv 1407.7902v1, page 9 Theorem 2.7 display 2.64, page 9
display 3.1 for the weight mass, and Table 2 on page 13. ROUTE BURST S1 burst-20261127, unit S1-05.
This file proves the sixteen MEDIUM row leaves of SPLIT_endpoint_budget_numeric.lean, hence the
MEDIUM leaf endpoint_budget_numeric of SPLIT_table_endpoint_budget_low.lean, for the rows of
log index 4e18 and 43 to 57, under new names with identical statements. It then assembles the
statement of Task92.table_endpoint_budget of Decomp92.lean for all twenty rows, CONDITIONAL ON the
HARD zero sum leaves only: endpoint_low_height_zero_sum and endpoint_high_height_zero_tail for the
sixteen low rows, and endpoint_low_height_envelope_high_S10, verified_height_three_e12_S10,
endpoint_mid_power_tail_S10 and endpoint_top_power_tail_S10 for the four high rows.
Method, reusing PROVE_table_numeric_env_high.lean: the tail ratio is an exact rational checked by
decide +kernel, log of (e^u - 1) X is bounded below through u at least 2^(-34) and log 2 below
0.6931471808, and sqrt X at least s through e above 2.718. For the row 4e18 the index L is
log (4 10^18), bounded by 61 log 2 and 62 log 2. The smallest certified margin is about 0.0032
at row 57, in units of (e^u - 1) X.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.SPLIT_endpoint_budget_numeric
import LeanLab.KadiriLumley2014.PROVE_table_numeric_mid_top

namespace LeanLab.KadiriLumley2014.Task92
open Real Set MeasureTheory Finset
open Task64

/-- Per row form of the numeric leaf for rows of log index 43 to 57, from rational facts about
one row of Table 2 on page 13; the zero budget is lowZeroBudget plus highZeroBudget. -/
theorem numeric_low_of_row_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hL0 : r.logIndex ≠ 0)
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
theorem log_evenBase_bounds_S1k :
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
theorem numeric_row0_of_facts_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hL0 : r.logIndex = 0)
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
theorem endpoint_budget_numeric_row0_S1k (r : PrintedRow) (hr : r = ⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩) :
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
theorem endpoint_budget_numeric_row43_S1k (r : PrintedRow) (hr : r = ⟨43, 5, 33490, 291316980, 92, 2147, 38753947⟩) :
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
theorem endpoint_budget_numeric_row44_S1k (r : PrintedRow) (hr : r = ⟨44, 6, 23300, 488509984, 92, 2324, 61162616⟩) :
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
theorem endpoint_budget_numeric_row45_S1k (r : PrintedRow) (hr : r = ⟨45, 7, 16280, 797398875, 92, 2494, 95381241⟩) :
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
theorem endpoint_budget_numeric_row46_S1k (r : PrintedRow) (hr : r = ⟨46, 8, 11340, 1284120197, 92, 2651, 148306019⟩) :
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
theorem endpoint_budget_numeric_row47_S1k (r : PrintedRow) (hr : r = ⟨47, 9, 8080, 1996029891, 92, 2836, 227619375⟩) :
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
theorem endpoint_budget_numeric_row48_S1k (r : PrintedRow) (hr : r = ⟨48, 11, 6000, 3204848430, 93, 3050, 346582570⟩) :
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
theorem endpoint_budget_numeric_row49_S1k (r : PrintedRow) (hr : r = ⟨49, 15, 4682, 5415123831, 93, 3275, 518958776⟩) :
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
theorem endpoint_budget_numeric_row50_S1k (r : PrintedRow) (hr : r = ⟨50, 20, 3889, 8466793105, 93, 3543, 753575355⟩) :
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
theorem endpoint_budget_numeric_row51_S1k (r : PrintedRow) (hr : r = ⟨51, 28, 3625, 12399463961, 93, 3849, 1037917449⟩) :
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
theorem endpoint_budget_numeric_row52_S1k (r : PrintedRow) (hr : r = ⟨52, 39, 3803, 16139006408, 93, 4127, 1313524036⟩) :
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
theorem endpoint_budget_numeric_row53_S1k (r : PrintedRow) (hr : r = ⟨53, 48, 4088, 18290358817, 93, 4301, 1524171138⟩) :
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
theorem endpoint_budget_numeric_row54_S1k (r : PrintedRow) (hr : r = ⟨54, 54, 4311, 19412056863, 93, 4398, 1670398039⟩) :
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
theorem endpoint_budget_numeric_row55_S1k (r : PrintedRow) (hr : r = ⟨55, 56, 4386, 19757119193, 93, 4445, 1770251249⟩) :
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
theorem endpoint_budget_numeric_row56_S1k (r : PrintedRow) (hr : r = ⟨56, 59, 4508, 20210075547, 93, 4481, 1838818070⟩) :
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
theorem endpoint_budget_numeric_row57_S1k (r : PrintedRow) (hr : r = ⟨57, 59, 4506, 20219045843, 93, 4496, 1886389443⟩) :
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

/-- PROVED form of the MEDIUM leaf endpoint_budget_numeric of SPLIT_table_endpoint_budget_low.lean,
page 9 display 2.64 at the row endpoint for the sixteen rows of log index at most 57 of Table 2
on page 13, with the identical statement. -/
theorem endpoint_budget_numeric_proved_S1k {r : PrintedRow} (hr : r ∈ tableTwo)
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

/-- Assembly: the exact statement of table_endpoint_budget_low, with the numeric leaf now PROVED.
CONDITIONAL ON the HARD leaves endpoint_low_height_zero_sum and endpoint_high_height_zero_tail. -/
theorem table_endpoint_budget_low_numeric_closed_S1k {r : PrintedRow} (hr : r ∈ tableTwo)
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
  refine (endpoint_budget_numeric_proved_S1k hr hlow).trans_le ?_
  apply mul_le_mul_of_nonneg_left _ hP.le
  linarith

/-- Assembly: the exact statement of Task92.table_endpoint_budget of Decomp92.lean, page 9
display 2.64 and page 13 Table 2, for all twenty rows, with every numeric leaf PROVED.
CONDITIONAL ON the HARD zero sum leaves endpoint_low_height_zero_sum,
endpoint_high_height_zero_tail, endpoint_low_height_envelope_high_S10,
verified_height_three_e12_S10, endpoint_mid_power_tail_S10 and endpoint_top_power_tail_S10. -/
theorem table_endpoint_budget_numeric_closed_S1k {r : PrintedRow} (hr : r ∈ tableTwo) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 - zeroError r.m r.deltaQ r.uQ (rowEndpointX r)) := by
  by_cases h : r.logIndex ≤ 57
  · exact table_endpoint_budget_low_numeric_closed_S1k hr h
  · exact table_endpoint_budget_high_numeric_closed_S10f hr (by omega)

#print axioms numeric_low_of_row_S1k
#print axioms log_evenBase_bounds_S1k
#print axioms numeric_row0_of_facts_S1k
#print axioms endpoint_budget_numeric_proved_S1k
#print axioms table_endpoint_budget_low_numeric_closed_S1k
#print axioms table_endpoint_budget_numeric_closed_S1k

end LeanLab.KadiriLumley2014.Task92
