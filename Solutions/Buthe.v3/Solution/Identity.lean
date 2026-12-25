/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Solution.Arithmetic
import Mathlib.NumberTheory.Chebyshev

/-! Multiply the certificate equations by the von Mangoldt function. The floor
terms collect into log factorials; the multiples terms collect into logarithms. -/

namespace Arithmetic

open Finset Chebyshev ArithmeticFunction

private theorem filter_dvd_eq_divisors {N j : ℕ} (hj : 0 < j) (hjN : j ≤ N) :
    (Icc 1 N).filter (fun k => k ∣ j) = j.divisors := by
  ext k
  rw [mem_filter, mem_Icc, Nat.mem_divisors]
  exact ⟨fun h => ⟨h.2, Nat.ne_of_gt hj⟩,
    fun hd => ⟨⟨Nat.pos_of_dvd_of_pos hd.1 hj, (Nat.le_of_dvd hj hd.1).trans hjN⟩, hd.1⟩⟩

private theorem sum_div_log_factorial (N n : ℕ) (hn : n ≤ N) :
    (∑ k ∈ Icc 1 N, vonMangoldt k * (↑(n/k) : ℝ)) =
      Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.succ_div, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      mul_add, mul_ite, mul_one, mul_zero]
    rw [sum_add_distrib, ih (Nat.le_of_succ_le hn), ← sum_filter,
      filter_dvd_eq_divisors (Nat.succ_pos n) hn,
      vonMangoldt_sum, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast Nat.succ_ne_zero n)
        (by exact_mod_cast (Nat.factorial_pos n).ne'), add_comm]

theorem sum_floors_log (B N c : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, vonMangoldt k * (floors (bit c) (N/k) B : ℝ)) =
      ∑ d ∈ Finset.Icc 1 B, (bit c d : ℝ) * Real.log ((N/d).factorial : ℝ) := by
  induction B with
  | zero => simp [floors]
  | succ B ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos B)]
    simp only [floors, Nat.cast_add, Nat.cast_mul, mul_add]
    rw [sum_add_distrib, ih, add_comm, ← sum_div_log_factorial N _ (Nat.div_le_self N _),
      mul_sum]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm k, ← Nat.div_div_eq_div_mul, mul_left_comm]

private theorem foldSum_cast_Icc (f : ℕ → ℕ) (n : ℕ) :
    (foldSum f 0 n : ℝ) = ∑ i ∈ Icc 1 n, (f i : ℝ) := by
  induction n with
  | zero => simp [foldSum]
  | succ n ih =>
    rw [foldSum, Nat.zero_add, Nat.cast_add, ih, sum_Icc_succ_top (by omega), add_comm]

private theorem mults_cast_sum (B U k : ℕ) (hk : 0 < k) :
    (mults B U k : ℝ) = ∑ j ∈ Icc 1 B, if k ∣ j then (dig U j : ℝ) else 0 := by
  rw [mults, foldSum_cast_Icc, ← sum_filter]
  refine sum_bij (fun i _ => i * k) ?_ ?_ ?_ (by intros; rfl)
  · intro i hi
    obtain ⟨hi, hiB⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hi hk, (Nat.le_div_iff_mul_le hk).mp hiB⟩,
      dvd_mul_left k i⟩
  · intro i _ j _ hij
    exact Nat.eq_of_mul_eq_mul_right hk hij
  · intro j hj
    obtain ⟨hj, hd⟩ := mem_filter.mp hj
    obtain ⟨hj, hjB⟩ := mem_Icc.mp hj
    exact ⟨j / k, mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hj hd) hk,
      Nat.div_le_div_right hjB⟩, Nat.div_mul_cancel hd⟩

theorem sum_mults_log (B N U : ℕ) (h : B ≤ N) :
    (∑ k ∈ Finset.Icc 1 N, vonMangoldt k * (mults B U k : ℝ)) =
      ∑ j ∈ Finset.Icc 1 B, (dig U j : ℝ) * Real.log j := by
  calc
    _ = ∑ k ∈ Icc 1 N, ∑ j ∈ Icc 1 B,
          if k ∣ j then (dig U j : ℝ) * vonMangoldt k else 0 := by
      refine sum_congr rfl fun k hk => ?_
      rw [mul_comm, mults_cast_sum B U k (mem_Icc.mp hk).1, sum_mul]
      simp only [ite_mul, zero_mul]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨hj, hjB⟩ := mem_Icc.mp hj
      rw [← sum_filter, filter_dvd_eq_divisors hj (hjB.trans h), ← mul_sum, vonMangoldt_sum]

private lemma psi_nat_sum (n : ℕ) :
    psi n = ∑ k ∈ Icc 1 n, vonMangoldt k := by
  rw [psi, Nat.floor_natCast]
  rfl

private lemma psi_cutoff {m n : ℕ} (hm : m ≤ n) :
    psi m = ∑ k ∈ Icc 1 n, vonMangoldt k * (if k ≤ m then 1 else 0 : ℝ) := by
  rw [psi_nat_sum]
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
  congr 1
  ext k
  simp only [mem_filter, mem_Icc]
  omega

private lemma theta_bound {B R N : ℕ} (hb : B*B ≤ N) (hr : R^3 ≤ N) :
    theta N ≤ psi N - psi B - psi R := by
  have hN : 0 ≤ (N : ℝ) := by positivity
  have hB : (B : ℝ) ≤ (N : ℝ) ^ (2 : ℝ)⁻¹ := by
    rw [Real.le_rpow_inv_iff_of_pos (by positivity) hN (by norm_num), Real.rpow_two, sq]
    exact_mod_cast hb
  have hR : (R : ℝ) ≤ (N : ℝ) ^ (3 : ℝ)⁻¹ := by
    rw [Real.le_rpow_inv_iff_of_pos (by positivity) hN (by norm_num),
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast hr
  linarith only [psi_sub_theta_ge_psi_add_psi_add_psi hN, psi_mono hB, psi_mono hR,
    psi_nonneg ((N : ℝ) ^ (7 : ℝ)⁻¹)]

variable {N B R c e up un p h ap an : ℕ}

/-- Sum the packed arithmetic certificate, weighted by Λ. -/
theorem Valid.psi_eq_coeffs (cert : Valid N B R c e up un p h ap an) :
    psi N - psi B - psi R =
      (∑ k ∈ Icc 1 N, vonMangoldt k * (floors (bit c) (N/k) B : ℝ)) -
      (∑ k ∈ Icc 1 N, vonMangoldt k * (floors (bit e) (N/k) B : ℝ)) -
      ((∑ k ∈ Icc 1 N, vonMangoldt k * (mults B up k : ℝ)) -
       (∑ k ∈ Icc 1 N, vonMangoldt k * (mults B un k : ℝ))) := by
  obtain ⟨hb, hs, _, _, _, _, hr⟩ := cert.bounds
  have hbn : B ≤ N := (Nat.le_mul_of_pos_right B hb).trans hs
  rw [psi_cutoff hbn, psi_cutoff (hr.trans hbn), psi_nat_sum]
  simp only [← sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  obtain ⟨h1, h2⟩ := mem_Icc.mp hk
  have hc := congrArg (Nat.cast : ℕ → ℝ) (cert.allCoeffs k h1 h2)
  simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hc
  by_cases hkB : k ≤ B <;> simp only [hkB, ↓reduceIte] at hc ⊢ <;>
    linarith only [congrArg (fun x => vonMangoldt k * x) hc]

/-- Exact logarithmic identity for the certified coefficients. -/
theorem Valid.psi_identity (cert : Valid N B R c e up un p h ap an) :
    psi N - psi B - psi R =
      ∑ k ∈ Icc 1 B, (((bit c k : ℝ) - bit e k) * Real.log ((N/k).factorial : ℝ) -
        ((dig up k : ℝ) - dig un k) * Real.log k) := by
  have hbn := (Nat.le_mul_of_pos_right B cert.bounds.1).trans cert.bounds.2.1
  rw [cert.psi_eq_coeffs, sum_floors_log, sum_floors_log,
    sum_mults_log B N up hbn, sum_mults_log B N un hbn]
  simp only [sub_mul, sum_sub_distrib]

/-- The square and cube terms suffice in the Costa–Pereira lower bound. -/
theorem Valid.theta_le (cert : Valid N B R c e up un p h ap an) :
    Chebyshev.theta N ≤
      ∑ k ∈ Finset.Icc 1 B, (((bit c k : ℝ) - bit e k) * Real.log ((N/k).factorial : ℝ) -
        ((dig up k : ℝ) - dig un k) * Real.log k) := by
  obtain ⟨_, hs, _, _, _, hr, _⟩ := cert.bounds
  exact (theta_bound hs hr).trans_eq cert.psi_identity
end Arithmetic
