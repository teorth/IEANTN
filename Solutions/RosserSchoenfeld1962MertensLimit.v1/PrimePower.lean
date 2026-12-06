/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import CorrectionSummability
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Real Finset Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_pow
  vonMangoldt_apply_prime vonMangoldt_eq_zero_iff)
open scoped Topology
open RosserSchoenfeld1962MertensConstant.v1
open RosserSchoenfeld1962Theorem5.v1 (primeReciprocalSum)

namespace RS1962Limit

noncomputable def higherPowerTerm (n : ℕ) : ℝ :=
  if n.Prime then 0 else vonMangoldt n / ((n : ℝ) * log n)

lemma higherPowerTerm_nonneg (n : ℕ) : 0 ≤ higherPowerTerm n := by
  unfold higherPowerTerm
  split_ifs
  · exact le_rfl
  · exact div_nonneg vonMangoldt_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))

lemma higherPowerTerm_prime (p : Nat.Primes) : higherPowerTerm p = 0 := by
  simp [higherPowerTerm, p.prop]

lemma higherPowerTerm_pow (p : Nat.Primes) (k : ℕ) :
    higherPowerTerm ((p : ℕ) ^ (k + 2)) = (1 / (p : ℝ)) ^ (k + 2) / (k + 2) := by
  have hp : log (p : ℝ) ≠ 0 := p.prop.log_ne_zero
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  simp only [higherPowerTerm, Nat.Prime.not_prime_pow (by omega : 2 ≤ k + 2),
    ↓reduceIte, vonMangoldt_apply_pow (by omega : k + 2 ≠ 0),
    vonMangoldt_apply_prime p.prop, Nat.cast_pow, log_pow, Nat.cast_add, Nat.cast_ofNat]
  simp only [one_div, inv_pow]
  field_simp

lemma higherPowerTerm_row (p : Nat.Primes) :
    HasSum (fun k : ℕ => higherPowerTerm ((p : ℕ) ^ (k + 2))) (-primeCorrection p) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast p.prop.one_lt
  have hlog := hasSum_pow_div_log_of_abs_lt_one
    (x := 1 / (p : ℝ)) (by rw [abs_of_pos (by positivity)]; exact (div_lt_one (by positivity)).2 hp)
  have htail := (hasSum_nat_add_iff' 1).2 hlog
  convert! htail using 1
  · funext k
    simp only [higherPowerTerm_pow, Nat.cast_add, Nat.cast_one]
    norm_num [show k + 1 + 1 = k + 2 by omega,
      show (k : ℝ) + 1 + 1 = k + 2 by ring]
  · simp only [primeCorrection, p.prop, ite_true, sum_range_one, zero_add,
      Nat.cast_zero, zero_add, pow_one, div_one]
    ring

lemma higherPowerTerm_support : Function.support higherPowerTerm ⊆ {n | IsPrimePow n} := by
  intro n hn
  contrapose! hn
  simp [higherPowerTerm, vonMangoldt_eq_zero_iff.mpr hn]

lemma higherPowerTerm_summable : Summable higherPowerTerm := by
  have hrow (p : Nat.Primes) : Summable (fun k : ℕ => higherPowerTerm ((p : ℕ) ^ (k + 1))) := by
    exact (summable_nat_add_iff 1).1 (by simpa [Nat.add_assoc] using (higherPowerTerm_row p).summable)
  have hsum (p : Nat.Primes) :
      (∑' k : ℕ, higherPowerTerm ((p : ℕ) ^ (k + 1))) = -primeCorrection p := by
    rw [(hrow p).tsum_eq_zero_add]
    simpa [higherPowerTerm_prime, Nat.add_assoc] using (higherPowerTerm_row p).tsum_eq
  have hpairs : Summable (fun pk : Nat.Primes × ℕ => higherPowerTerm ((pk.1 : ℕ) ^ (pk.2 + 1))) := by
    apply (summable_prod_of_nonneg (f := fun pk : Nat.Primes × ℕ =>
      higherPowerTerm ((pk.1 : ℕ) ^ (pk.2 + 1))) (fun _ => higherPowerTerm_nonneg _)).2
    refine ⟨hrow, ?_⟩
    have hs : Summable (fun p : Nat.Primes => -primeCorrection p) :=
      primeCorrection_summable.neg.comp_injective
        (i := fun p : Nat.Primes => (p : ℕ)) Subtype.val_injective
    exact hs.congr (fun p => (hsum p).symm)
  have hsub : Summable (fun n : {n : ℕ // IsPrimePow n} => higherPowerTerm n) := by
    apply (Nat.Primes.prodNatEquiv.summable_iff
      (f := fun n : {n : ℕ // IsPrimePow n} => higherPowerTerm n)).mp
    convert! hpairs using 1
  have hi : Summable (Set.indicator {n : ℕ | IsPrimePow n} higherPowerTerm) :=
    (summable_subtype_iff_indicator (f := higherPowerTerm) (s := {n | IsPrimePow n})).mp hsub
  apply hi.congr
  intro n
  by_cases hn : IsPrimePow n
  · simp [hn]
  · simp [hn, higherPowerTerm, vonMangoldt_eq_zero_iff.mpr hn]


lemma higherPowerTerm_tsum : (∑' n : ℕ, higherPowerTerm n) = -∑' n : ℕ, primeCorrection n := by
  rw [tsum_eq_tsum_primes_add_tsum_primes_of_support_subset_prime_powers
    higherPowerTerm_summable higherPowerTerm_support]
  simp only [higherPowerTerm_prime, tsum_zero, zero_add, (higherPowerTerm_row _).tsum_eq,
    tsum_neg]
  congr 1
  apply tsum_subtype_eq_of_support_subset
  intro n hn
  by_contra hp
  have hnp : ¬n.Prime := fun h => hp h
  exact hn (by simp [primeCorrection, hnp])

end RS1962Limit
