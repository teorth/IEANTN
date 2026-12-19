/-
P0059 arXiv 1407.7902v1, page 7 display 2.47 and page 13 Table 2.
Power tails with the published count made an explicit hypothesis.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.SPLIT_endpoint_high_height_zero_tail_low

namespace LeanLab.KadiriLumley2014.Task92

open Real Set MeasureTheory Finset Task64 Task259 Task399
open scoped ComplexConjugate

/-- The power window of display 2.47 with the Rosser count as an explicit premise.
CONDITIONAL ON the Rosser count. -/
private theorem power_window_of_rosser {m : ℕ} (hm : 0 < m)
    {H V C : ℝ} (hH : H = 30610000000 ∨ H = 3000000000000) (hHV : H ≤ V)
    (hCount : RosserCountBound)
    (hN : (1 / (2 * π) + countQ (H - 1)) *
        ((1 + (m : ℝ) * Real.log ((H - 1) / (2 * π))) / ((m : ℝ) ^ 2 * (H - 1) ^ m)) +
      2 * countRemainder (H - 1) * (1 / (H - 1) ^ (m + 1)) ≤ C) :
    positiveZeroSum (fun z => if H ≤ z.im ∧ z.im < V then 1 / z.im ^ (m + 1) else 0) ≤ C := by
  let U := H - 1
  have hH₀ : (30610000000 : ℝ) ≤ H := by rcases hH with rfl | rfl <;> norm_num
  have hU : 1132491 ≤ U := by dsimp [U]; linarith
  have hU₀ : 0 < U := by linarith
  have hUV : U ≤ V := by dsimp [U]; linarith
  let φ (t : ℝ) := 1 / t ^ (m + 1)
  let dφ (t : ℝ) := -((m : ℝ) + 1) / t ^ (m + 2)
  let f (z : ℂ) := if H ≤ z.im ∧ z.im < V then φ z.im else 0
  let g (z : ℂ) := if U < z.im ∧ z.im ≤ V then φ z.im else 0
  have hf := summable_bounded_positive_zero_family V f (by
    intro z hz
    simp [f, not_lt_of_ge hz.le])
  have hg := summable_bounded_positive_zero_family V g (by
    intro z hz
    simp [g, not_le_of_gt hz])
  have hfg : positiveZeroSum f ≤ positiveZeroSum g := by
    apply hf.tsum_le_tsum _ hg
    intro ρ
    by_cases hp : 0 < (ρ : ℂ).im
    · simp only [hp, ite_true]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      by_cases hw : H ≤ (ρ : ℂ).im ∧ (ρ : ℂ).im < V
      · have hw' : U < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ V := ⟨by dsimp [U]; linarith [hw.1], hw.2.le⟩
        simp [f, g, hw, hw']
      · by_cases hw' : U < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ V
        · simp only [f, g, hw, hw', ite_false]
          dsimp [φ]
          positivity
        · simp [f, g, hw, hw']
    · simp [hp]
  have hcon : ContinuousOn φ (Icc U V) := by
    apply continuousOn_const.div (continuousOn_id.pow (m + 1))
    exact fun t ht => pow_ne_zero _ (hU₀.trans_le ht.1).ne'
  have hdcon : ContinuousOn dφ (Icc U V) := by
    apply continuousOn_const.div (continuousOn_id.pow (m + 2))
    exact fun t ht => pow_ne_zero _ (hU₀.trans_le ht.1).ne'
  have hd (t : ℝ) (ht : t ∈ Icc U V) : HasDerivAt φ (dφ t) t :=
    reciprocal_power_derivative m (hU₀.trans_le ht.1)
  have hpos (t : ℝ) (ht : t ∈ Icc U V) : 0 ≤ φ t := by
    have := hU₀.trans_le ht.1
    unfold φ
    positivity
  have hneg (t : ℝ) (ht : t ∈ Icc U V) : dφ t ≤ 0 := by
    have ht0 := hU₀.trans_le ht.1
    unfold dφ
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  have hB := rosser_window_bound_S1k hU hUV hcon hd (hdcon.intervalIntegrable_of_Icc hUV) hpos hneg hCount
  have hπ : 0 < 2 * π := by positivity
  have hlog (t : ℝ) (ht : 1132491 ≤ t) : 0 < Real.log (t / (2 * π)) := by
    apply Real.log_pos
    rw [lt_div_iff₀ hπ]
    linarith [Real.pi_lt_four]
  have hQ : 0 ≤ countQ U := by
    have hlogU := hlog U hU
    have hlogU' := Real.log_pos (show 1 < U by linarith)
    unfold countQ
    positivity
  have hint : (∫ t in U..V, Real.log (t / (2 * π)) * φ t) ≤
      (1 + (m : ℝ) * Real.log (U / (2 * π))) / ((m : ℝ) ^ 2 * U ^ m) := by
    simp_rw [φ, mul_one_div]
    rw [integral_log_div_power_S1k hm hπ hU₀ hUV]
    have hlogV := hlog V (hU.trans hUV)
    have hV₀ := hU₀.trans_le hUV
    exact sub_le_self _ (by positivity)
  have hA : 0 ≤ 1 / (2 * π) + countQ U := by positivity
  have hbound := add_le_add (mul_le_mul_of_nonneg_left hint hA) (le_refl (2 * countRemainder U * φ U))
  exact hfg.trans (hB.trans (hbound.trans hN))

/-- The power tail comparison for every degree at least five at the two verified heights.
CONDITIONAL ON the Rosser count. -/
theorem endpoint_power_tail_of_rosser {m : ℕ} (hm : 5 ≤ m) {H : ℝ}
    (hH : H = 30610000000 ∨ H = 3000000000000) (hCount : RosserCountBound)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ H),
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (m + 1) ≤ 2 / H ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hH₀ : 0 < H := by rcases hH with rfl | rfl <;> norm_num
  let t := s.filter (fun ρ => ¬ |ρ.1.im| ≤ H)
  let a (ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) : ℝ :=
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ 6
  have hbase : ∑ ρ ∈ t, a ρ ≤ 2 / H ^ 5 := by
    have h := power_tail_both_generic_S1k (m := 5) (C := 1 / H ^ 5) hH
      (power_tail_pos_generic_S1k hH (fun _ hV => power_window_of_rosser (m := 5) (by decide) hH hV hCount
        (window_numeric_S1k (by decide) (by decide) hH))) s
    simpa only [mul_one_div, a, t, Nat.reduceAdd] using h
  calc
    _ ≤ ∑ ρ ∈ t, a ρ * (1 / H ^ k) := by
      apply Finset.sum_le_sum
      intro ρ hρ
      have hγ := not_le.mp (Finset.mem_filter.mp hρ).2
      have hγ₀ := hH₀.trans hγ
      have h := pow_le_pow_left₀ hH₀.le hγ.le k
      have h' : 1 / |ρ.1.im| ^ k ≤ 1 / H ^ k :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) h
      have hsplit : 5 + k + 1 = 6 + k := by omega
      rw [hsplit, pow_add, ← div_div]
      simpa only [a, mul_one_div] using mul_le_mul_of_nonneg_left h' (show 0 ≤ a ρ by dsimp [a]; positivity)
    _ = (∑ ρ ∈ t, a ρ) * (1 / H ^ k) := by rw [Finset.sum_mul]
    _ ≤ (2 / H ^ 5) * (1 / H ^ k) := mul_le_mul_of_nonneg_right hbase (by positivity)
    _ = _ := by rw [pow_add]; ring

/-- The both-sign power tail of display 2.47 for the sixteen low rows.
CONDITIONAL ON the Rosser count. -/
theorem endpoint_power_tail_low_of_rosser {r : PrintedRow} (hr : r ∈ tableTwo)
    (hrow : r.logIndex ≤ 57) {H : ℝ} (hH : H = 30610000000 ∨ H = 3000000000000)
    (hCount : RosserCountBound)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ H),
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1) ≤ 2 / H ^ r.m := by
  exact endpoint_power_tail_of_rosser (row_m_bounds_S1k r hr hrow).1 hH hCount s

/-- All Table 2 rows fit the two tail allowances from display 2.47.
CONDITIONAL ON the verified height of Platt and Trudgian and the Rosser count. -/
theorem endpoint_tail_le_of_rosser_height {r : PrintedRow} (hr : r ∈ tableTwo)
    (hRH : VerifiedHeight 3000000000000) (hCount : RosserCountBound)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ 2 / 100000 := by
  classical
  obtain ⟨hδ, hu, hu2⟩ := row_reals_S10f hr
  let F (r : PrintedRow) : ℚ := (11 / 10 : ℚ) * ((2 * r.m + 1).factorial : ℚ) /
    ((r.m.factorial : ℚ) * 3) * 3 / (r.uQ * r.deltaQ ^ r.m)
  have facts : ∀ r ∈ tableTwo, 5 ≤ r.m ∧
      ((1 + r.deltaQ) ^ (2 * r.m + 3) - 1) / (r.deltaQ * (2 * r.m + 3)) ≤ (11 / 10 : ℚ) ^ 2 ∧
      (1000000000 : ℚ) ^ 2 * (1 + r.deltaQ) ≤
        (if r.logIndex = 0 then 4 * 10 ^ 18 else (2718 / 1000 : ℚ) ^ r.logIndex) * (1 - r.uQ) ∧
      F r * (1 / (30610000000 : ℚ) ^ r.m) * (1 / 1000000000) ≤ (1 / 200000 : ℚ) ∧
      F r * (1 / (3000000000000 : ℚ) ^ r.m) ≤ (1 / 200000 : ℚ) := by decide +kernel
  obtain ⟨hm, hQ, hs, hnM, hnT⟩ := facts r hr
  have hsq : (1000000000 : ℝ) ^ 2 ≤ rowEndpointX r := by
    by_cases h0 : r.logIndex = 0
    · rw [ite_eq_left h0] at hs
      apply sq_le_endpoint_row0_S1k h0 hδ.le hu (by linarith)
      exact_mod_cast hs
    · rw [ite_eq_right h0] at hs
      apply sq_le_endpoint_S10f h0 hδ.le hu (by linarith)
      have h := (Rat.cast_le (K := ℝ)).mpr hs
      push_cast at h
      exact h
  have hX : 1 ≤ rowEndpointX r := by linarith
  have hS := rpow_half_le_S10f (by norm_num : (0 : ℝ) < 1000000000) hsq
  let C := higherFactor r.m r.deltaQ * (Real.exp r.uQ + 1) /
    ((Real.exp r.uQ - 1) * (r.deltaQ : ℝ) ^ r.m)
  let Xp := rowEndpointX r ^ ((1 : ℝ) / 2 - 1)
  have hC : 0 ≤ C := by
    have hE := sub_nonneg.mpr (Real.one_le_exp hu.le)
    have := higherFactor_nonneg_S10 r.m hδ.le
    dsimp only [C]
    positivity
  have hXp : 0 ≤ Xp := Real.rpow_nonneg (by linarith) _
  have hj : (3 : ℝ) ^ 2 ≤ 2 * (r.m : ℝ) + 1 := by
    have h : (5 : ℝ) ≤ r.m := by exact_mod_cast hm
    norm_num
    linarith
  have hCF : C ≤ (F r : ℝ) := by
    unfold F C
    push_cast
    have h := (Rat.cast_le (K := ℝ)).mpr hQ
    push_cast at h
    exact factor_le_S10f r.m hδ hu hu2 (by norm_num) h (by norm_num) hj
  have hM : C * (1 / (30610000000 : ℝ) ^ r.m) * Xp ≤ 1 / 200000 := by
    have hF : (F r : ℝ) * (1 / (30610000000 : ℝ) ^ r.m) * (1 / 1000000000) ≤ 1 / 200000 := by
      have h := (Rat.cast_le (K := ℝ)).mpr hnM
      push_cast at h
      exact h
    have hb : 0 ≤ (F r : ℝ) * (1 / (30610000000 : ℝ) ^ r.m) := by
      exact mul_nonneg (hC.trans hCF) (by positivity)
    exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCF (by positivity)) hXp).trans
      (mul_le_mul_of_nonneg_left hS hb)).trans hF
  have hT : C * (1 / (3000000000000 : ℝ) ^ r.m) ≤ 1 / 200000 := by
    have hF : (F r : ℝ) * (1 / (3000000000000 : ℝ) ^ r.m) ≤ 1 / 200000 := by
      have h := (Rat.cast_le (K := ℝ)).mpr hnT
      push_cast at h
      exact h
    exact (mul_le_mul_of_nonneg_right hCF (by positivity)).trans hF
  let p (ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) : ℝ :=
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1)
  have hRe (ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
      (hγ : |ρ.1.im| ≤ 3000000000000) : ρ.1.re = 1 / 2 := by
    rcases le_or_gt 0 ρ.1.im with h | h
    · exact hRH ρ.1 ρ.2.1 ρ.2.2.1.le ρ.2.2.2.le h (by rwa [abs_of_nonneg h] at hγ)
    · apply hRH (conj ρ.1) (by rw [riemannZeta_conj, ρ.2.1, map_zero])
      · simpa using ρ.2.2.1.le
      · simpa using ρ.2.2.2.le
      · simpa using h.le
      · simpa [abs_of_neg h] using hγ
  let t := s.filter (fun ρ => ¬ |ρ.1.im| ≤ 30610000000)
  let b := fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => |ρ.1.im| ≤ 3000000000000
  change ∑ ρ ∈ t, zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ 2 / 100000
  rw [← Finset.sum_filter_add_sum_filter_not t b]
  have hmid_count : ∑ ρ ∈ t.filter b, p ρ ≤ 2 / (30610000000 : ℝ) ^ r.m := by
    have h : t.filter b = (s.filter b).filter (fun ρ => ¬ |ρ.1.im| ≤ 30610000000) := by
      dsimp [t]
      rw [Finset.filter_filter, Finset.filter_filter]
      exact Finset.filter_congr (fun _ _ => and_comm)
    rw [h]
    exact endpoint_power_tail_of_rosser hm (Or.inl rfl) hCount _
  have htop_count : ∑ ρ ∈ t.filter (fun ρ => ¬ b ρ), p ρ ≤ 2 / (3000000000000 : ℝ) ^ r.m :=
    endpoint_power_tail_of_rosser hm (Or.inr rfl) hCount t
  have hmid : ∑ ρ ∈ t.filter b, zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ 1 / 100000 := by
    calc
      _ ≤ ∑ ρ ∈ t.filter b, C * p ρ * Xp := by
        apply Finset.sum_le_sum
        intro ρ hρ
        obtain ⟨hlo, hhi⟩ := Finset.mem_filter.mp hρ
        have hγ : 0 < |ρ.1.im| := by linarith [not_le.mp (Finset.mem_filter.mp hlo).2]
        have h := zeroSummand_le_rpow_S10 r.m (X := rowEndpointX r) hδ hu (by linarith) ρ hγ
        rw [hRe ρ hhi] at h
        exact h
      _ = C * (∑ ρ ∈ t.filter b, p ρ) * Xp := by rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ C * (2 / (30610000000 : ℝ) ^ r.m) * Xp :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmid_count hC) hXp
      _ = 2 * (C * (1 / (30610000000 : ℝ) ^ r.m) * Xp) := by ring
      _ ≤ _ := by linarith
  have htop : ∑ ρ ∈ t.filter (fun ρ => ¬ b ρ),
      zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ 1 / 100000 := by
    calc
      _ ≤ ∑ ρ ∈ t.filter (fun ρ => ¬ b ρ), C * p ρ := by
        apply Finset.sum_le_sum
        intro ρ hρ
        have hγ : 0 < |ρ.1.im| := by
          have h : (3000000000000 : ℝ) < |ρ.1.im| := not_le.mp (Finset.mem_filter.mp hρ).2
          linarith
        exact zeroSummand_le_top_S10 r.m hδ hu hX ρ hγ
      _ = C * ∑ ρ ∈ t.filter (fun ρ => ¬ b ρ), p ρ := by rw [Finset.mul_sum]
      _ ≤ C * (2 / (3000000000000 : ℝ) ^ r.m) := mul_le_mul_of_nonneg_left htop_count hC
      _ = 2 * (C * (1 / (3000000000000 : ℝ) ^ r.m)) := by ring
      _ ≤ _ := by linarith
  linarith

end LeanLab.KadiriLumley2014.Task92
