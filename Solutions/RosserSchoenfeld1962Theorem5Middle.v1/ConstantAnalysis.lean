/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic
import IEANTN.Nodes.RosserSchoenfeld1962MertensConstant.v1.Conclusions

open Real Finset Filter
open scoped Topology
open RosserSchoenfeld1962Theorem5.v1 (primeReciprocalSum)
open RosserSchoenfeld1962MertensConstant.v1

namespace RS1962Constant

lemma log_le_sub_inv_half {x : ℝ} (hx : 1 ≤ x) : log x ≤ (x - x⁻¹) / 2 := by
  let f : ℝ → ℝ := fun t => (t - t⁻¹) / 2 - log t
  have hd (t : ℝ) (ht : 1 ≤ t) : HasDerivAt f ((t - 1) ^ 2 / (2 * t ^ 2)) t := by
    have ht0 : t ≠ 0 := ne_of_gt (by linarith)
    convert! (((hasDerivAt_id t).sub ((hasDerivAt_id t).inv ht0)).div_const 2).sub
      (hasDerivAt_log ht0) using 1
    dsimp only [id_eq]
    field_simp
    ring
  have hm : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    positivity
  have h := hm (by simp) hx hx
  dsimp [f] at h
  norm_num at h
  linarith

lemma correction_bounds {x : ℝ} (hx : 2 ≤ x) :
    -(1 / (2 * x * (x - 1))) ≤ log (1 - 1 / x) + 1 / x ∧
      log (1 - 1 / x) + 1 / x ≤ 0 := by
  have hx0 : 0 < x := by linarith
  have hxm : 0 < x - 1 := by linarith
  have hq : 0 < 1 - 1 / x := by apply sub_pos.mpr; apply (div_lt_one hx0).mpr; linarith
  have hid : 1 - 1 / x = (x / (x - 1))⁻¹ := by field_simp
  have hr : 1 ≤ x / (x - 1) := (le_div_iff₀ hxm).mpr (by linarith)
  have hb := log_le_sub_inv_half hr
  have hu := log_le_sub_one_of_pos hq
  constructor
  · rw [hid, log_inv]
    have he : (x / (x - 1) - (x / (x - 1))⁻¹) / 2 - 1 / x =
        1 / (2 * x * (x - 1)) := by field_simp; ring
    linarith
  · linarith

lemma primeCorrection_nonpos (n : ℕ) : primeCorrection n ≤ 0 := by
  by_cases hp : n.Prime
  · simpa [primeCorrection, hp] using (correction_bounds (by exact_mod_cast hp.two_le)).2
  · simp [primeCorrection, hp]

lemma primeCorrection_abs_le (n : ℕ) : |primeCorrection n| ≤ 1 / (n : ℝ) ^ 2 := by
  by_cases hp : n.Prime
  · have hn : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
    have hb := correction_bounds hn
    rw [abs_of_nonpos (primeCorrection_nonpos n)]
    unfold primeCorrection
    simp only [hp, ↓reduceIte]
    have hden : 1 / (2 * (n : ℝ) * (n - 1)) ≤ 1 / (n : ℝ) ^ 2 := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    linarith
  · simp [primeCorrection, hp]

lemma primeCorrection_summable : Summable primeCorrection := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _
    (summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ)))
  intro n
  simpa only [Real.norm_eq_abs] using primeCorrection_abs_le n

noncomputable def gammaLower (n : ℕ) : ℝ :=
  harmonic (n + 1) - log (n + 1 : ℕ) - 1 / (2 * ((n + 1 : ℕ) : ℝ))

lemma gammaLower_monotone : Monotone gammaLower := by
  apply monotone_nat_of_le_succ
  intro n
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hn2 : (0 : ℝ) < n + 2 := by positivity
  have hq : 1 ≤ ((n : ℝ) + 2) / (n + 1) := (le_div_iff₀ hn).mpr (by linarith)
  have hlog := log_le_sub_inv_half hq
  rw [log_div hn2.ne' hn.ne'] at hlog
  have he : (((n : ℝ) + 2) / (n + 1) - (((n : ℝ) + 2) / (n + 1))⁻¹) / 2 =
      1 / (n + 2) + 1 / (2 * (n + 1)) - 1 / (2 * (n + 2)) := by
    field_simp
    ring
  rw [he] at hlog
  simp only [gammaLower, harmonic_succ, Rat.cast_add, Nat.cast_add, Nat.cast_one]
  push_cast
  rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
  simp only [one_div] at hlog ⊢
  linarith

lemma gammaLower_tendsto : Tendsto gammaLower atTop (𝓝 eulerMascheroniConstant) := by
  unfold gammaLower
  have hh := tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
  have hn : Tendsto (fun n : ℕ => (n + 1 : ℕ) : ℕ → ℝ) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hi : Tendsto (fun n : ℕ => (1 : ℝ) / (2 * ((n + 1 : ℕ) : ℝ))) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (hn.const_mul_atTop (by norm_num))
  simpa only [gammaLower, Function.comp_apply, sub_zero] using hh.sub hi

lemma gamma_lower_bound (n : ℕ) (hn : 1 ≤ n) :
    (harmonic n : ℝ) - log n - 1 / (2 * (n : ℝ)) ≤ eulerMascheroniConstant := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact gammaLower_monotone.ge_of_tendsto gammaLower_tendsto k

lemma primeCorrection_lower (n : ℕ) (hn : 2 ≤ n) :
    -(1 / (2 * (n : ℝ) * (n - 1))) ≤ primeCorrection n := by
  by_cases hp : n.Prime
  · simpa [primeCorrection, hp] using (correction_bounds (by exact_mod_cast hn)).1
  · simp only [primeCorrection, hp, ↓reduceIte]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : 0 < (n : ℝ) - 1 := by linarith
    apply neg_nonpos.mpr
    positivity

lemma primeCorrection_even (k : ℕ) :
    primeCorrection (2 * k) = if k = 1 then primeCorrection 2 else 0 := by
  by_cases hk : k = 1
  · subst k; norm_num
  · have hp : ¬ (2 * k).Prime := by simp [Nat.prime_mul_iff, hk]
    simp [primeCorrection, hk, hp]

lemma sum_range_even_odd (f : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ range (2 * m), f i) =
      (∑ i ∈ range m, f (2 * i)) + ∑ i ∈ range m, f (2 * i + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, show 2 * m + 2 = (2 * m + 1) + 1 by omega,
      sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih]
    ring

lemma odd_correction_lower (k : ℕ) (hk : 1 ≤ k) :
    1 / (4 * (2 * (k : ℝ) + 1)) - 1 / (4 * (2 * k - 1)) ≤
      primeCorrection (2 * k + 1) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 0 < 2 * (k : ℝ) - 1 := by linarith
  have hb := primeCorrection_lower (2 * k + 1) (by omega)
  push_cast at hb
  have hden : 1 / (2 * (2 * (k : ℝ) + 1) * (2 * k + 1 - 1)) ≤
      1 / (2 * (2 * k + 1) * (2 * k - 1)) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have he : 1 / (4 * (2 * (k : ℝ) + 1)) - 1 / (4 * (2 * k - 1)) =
      -(1 / (2 * (2 * k + 1) * (2 * k - 1))) := by
    field_simp
    ring
  rw [he]
  linarith

lemma odd_partial_lower (M : ℕ) (hM : 1 ≤ M) : ∀ K : ℕ, M ≤ K →
    (∑ i ∈ range M, primeCorrection (2 * i + 1)) - 1 / (4 * (2 * (M : ℝ) - 1)) +
      1 / (4 * (2 * (K : ℝ) - 1)) ≤ ∑ i ∈ range K, primeCorrection (2 * i + 1) := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => linarith
  | succ K hK ih =>
    rw [sum_range_succ]
    have hs := odd_correction_lower K (hM.trans hK)
    push_cast
    rw [show 2 * ((K : ℝ) + 1) - 1 = 2 * K + 1 by ring]
    linarith

lemma odd_tail_lower (M : ℕ) (hM : 1 ≤ M) :
    (∑ i ∈ range M, primeCorrection (2 * i + 1)) - 1 / (4 * (2 * (M : ℝ) - 1)) ≤
      ∑' i : ℕ, primeCorrection (2 * i + 1) := by
  have hs : Summable (fun i => primeCorrection (2 * i + 1)) :=
    primeCorrection_summable.comp_injective (by intro a b h; dsimp at h; omega)
  apply ge_of_tendsto hs.hasSum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop M] with K hK
  have hb := odd_partial_lower M hM K hK
  have hkR : (1 : ℝ) ≤ K := by exact_mod_cast hM.trans hK
  have : 0 < 2 * (K : ℝ) - 1 := by linarith
  have hp : 0 ≤ 1 / (4 * (2 * (K : ℝ) - 1)) := by positivity
  linarith

lemma correction_tail_lower (M : ℕ) (hM : 2 ≤ M) :
    (∑ i ∈ range (2 * M), primeCorrection i) - 1 / (4 * (2 * (M : ℝ) - 1)) ≤
      ∑' i : ℕ, primeCorrection i := by
  have he : Summable (fun i => primeCorrection (2 * i)) :=
    primeCorrection_summable.comp_injective (by intro a b h; omega)
  have ho : Summable (fun i => primeCorrection (2 * i + 1)) :=
    primeCorrection_summable.comp_injective (by intro a b h; dsimp at h; omega)
  have het : (∑' i : ℕ, primeCorrection (2 * i)) = primeCorrection 2 := by
    simp_rw [primeCorrection_even]
    simp
  have hef : (∑ i ∈ range M, primeCorrection (2 * i)) = primeCorrection 2 := by
    simp_rw [primeCorrection_even]
    simp [show 1 < M by omega]
  have hall := tsum_even_add_odd he ho
  rw [het] at hall
  rw [sum_range_even_odd, hef, ← hall]
  linarith [odd_tail_lower M (by omega)]

lemma finite_correction_eq (n : ℕ) : (∑ i ∈ range (n + 1), primeCorrection i) =
    log (primeProduct n) + primeReciprocalSum n := by
  rw [primeProduct, log_prod]
  · simp only [primeCorrection, primeReciprocalSum, Nat.floor_natCast,
      Nat.range_succ_eq_Iic, sum_filter]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    split_ifs <;> simp
  · intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    apply ne_of_gt
    apply sub_pos.mpr
    apply (div_lt_one hp0).mpr
    linarith

lemma seriesConstant_lower (M : ℕ) (hM : 2 ≤ M) :
    eulerMascheroniConstant + log (primeProduct (2 * M)) + primeReciprocalSum (2 * M) -
      1 / (4 * (2 * (M : ℝ) - 1)) ≤ seriesConstant := by
  have hz : primeCorrection (2 * M) = 0 := by
    rw [primeCorrection_even]
    simp [show M ≠ 1 by omega]
  have he := finite_correction_eq (2 * M)
  rw [sum_range_succ, hz, add_zero] at he
  have htail := correction_tail_lower M hM
  rw [he] at htail
  push_cast at htail
  unfold seriesConstant
  linarith

end RS1962Constant
