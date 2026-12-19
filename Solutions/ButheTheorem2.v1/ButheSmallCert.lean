/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev

/-!
# Kernel-checked small-range Chebyshev certificates for `ButheTheorem2.v1`

Proves, purely via `Nat` fixed-point exponential arithmetic (`decide +kernel`, zero `native_decide`):
1. `psi_bound_small`: `|x - Chebyshev.psi x| ≤ 0.94 * Real.sqrt x` for `11 < x < 100`.
2. `theta_lower_small`: `0.05 * Real.sqrt x < x - Chebyshev.theta x` for `1 ≤ x < 1600`.
-/

namespace ButheTheorem2SmallCert

open Real
open scoped Chebyshev

/-! ### Fixed-point `Nat` exponential verifier (`S = 10^5`) -/

def S : ℕ := 10 ^ 5

private lemma nat_div_le_real_div (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [le_div_iff₀ hb']
  exact_mod_cast Nat.div_mul_le_self a b

private lemma real_div_le_nat_div_add_one (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a / b + 1 : ℕ) : ℝ)) := by
  have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hb']
  have hlt : a < (a / b + 1) * b := by
    have h1 := Nat.div_add_mod a b
    have h2 := Nat.mod_lt a hb
    nlinarith
  exact_mod_cast hlt.le

def sqLo (a : ℕ) : ℕ := (a * a) / S
def sqHi (a : ℕ) : ℕ := (a * a) / S + 1

def expLower16 (y : ℕ) : ℕ :=
  let f0 := S + y + (y ^ 2) / (2 * S) + (y ^ 3) / (6 * S ^ 2) +
    (y ^ 4) / (24 * S ^ 3) + (y ^ 5) / (120 * S ^ 4)
  sqLo (sqLo (sqLo (sqLo f0)))

def expUpper16 (y : ℕ) : ℕ :=
  let e0 := S + y + ((y ^ 2) / (2 * S) + 1) + ((y ^ 3) / (6 * S ^ 2) + 1) +
    ((y ^ 4) / (24 * S ^ 3) + 1) + ((y ^ 5) / (120 * S ^ 4) + 1) +
    ((y ^ 6) / (600 * S ^ 5) + 1)
  sqHi (sqHi (sqHi (sqHi e0)))

private lemma sqLo_sound {a : ℕ} {z : ℝ} (ha : (a : ℝ) / (S : ℝ) ≤ z) :
    ((sqLo a : ℕ) : ℝ) / (S : ℝ) ≤ z ^ 2 := by
  have hS : (0 : ℝ) < (S : ℝ) := by unfold S; positivity
  have h1 : ((sqLo a : ℕ) : ℝ) ≤ ((a * a : ℕ) : ℝ) / (S : ℝ) :=
    nat_div_le_real_div (a * a) S (by unfold S; positivity)
  have h2 : ((sqLo a : ℕ) : ℝ) / (S : ℝ) ≤ ((a : ℝ) / (S : ℝ)) ^ 2 := by
    calc ((sqLo a : ℕ) : ℝ) / (S : ℝ)
        ≤ (((a * a : ℕ) : ℝ) / (S : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right h1 hS.le
      _ = ((a : ℝ) / (S : ℝ)) ^ 2 := by push_cast; ring
  exact h2.trans (pow_le_pow_left₀ (by positivity) ha 2)

private lemma sqHi_sound {a : ℕ} {z : ℝ} (hz : 0 ≤ z) (ha : z ≤ (a : ℝ) / (S : ℝ)) :
    z ^ 2 ≤ ((sqHi a : ℕ) : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := by unfold S; positivity
  have h1 : ((a * a : ℕ) : ℝ) / (S : ℝ) ≤ ((sqHi a : ℕ) : ℝ) :=
    real_div_le_nat_div_add_one (a * a) S (by unfold S; positivity)
  have h2 : ((a : ℝ) / (S : ℝ)) ^ 2 ≤ ((sqHi a : ℕ) : ℝ) / (S : ℝ) := by
    calc ((a : ℝ) / (S : ℝ)) ^ 2
        = (((a * a : ℕ) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
      _ ≤ ((sqHi a : ℕ) : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right h1 hS.le
  exact (pow_le_pow_left₀ hz ha 2).trans h2

lemma expLower16_sound (y : ℕ) :
    ((expLower16 y : ℕ) : ℝ) / (S : ℝ) ≤ Real.exp (16 * ((y : ℝ) / (S : ℝ))) := by
  have hS : (0 : ℝ) < (S : ℝ) := by unfold S; positivity
  set x : ℝ := (y : ℝ) / (S : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hsum := Real.sum_le_exp_of_nonneg hx0 6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero] at hsum
  simp only [Nat.factorial, Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hsum
  have ht2 : (((y ^ 2 / (2 * S) : ℕ) : ℝ)) / (S : ℝ) ≤ x ^ 2 / 2 := by
    have h := div_le_div_of_nonneg_right
      (nat_div_le_real_div (y ^ 2) (2 * S) (by unfold S; positivity)) hS.le
    calc (((y ^ 2 / (2 * S) : ℕ) : ℝ)) / (S : ℝ)
        ≤ (((y ^ 2 : ℕ) : ℝ) / ((2 * S : ℕ) : ℝ)) / (S : ℝ) := h
      _ = x ^ 2 / 2 := by simp only [x]; push_cast; ring
  have ht3 : (((y ^ 3 / (6 * S ^ 2) : ℕ) : ℝ)) / (S : ℝ) ≤ x ^ 3 / 6 := by
    have h := div_le_div_of_nonneg_right
      (nat_div_le_real_div (y ^ 3) (6 * S ^ 2) (by unfold S; positivity)) hS.le
    calc (((y ^ 3 / (6 * S ^ 2) : ℕ) : ℝ)) / (S : ℝ)
        ≤ (((y ^ 3 : ℕ) : ℝ) / ((6 * S ^ 2 : ℕ) : ℝ)) / (S : ℝ) := h
      _ = x ^ 3 / 6 := by simp only [x]; push_cast; ring
  have ht4 : (((y ^ 4 / (24 * S ^ 3) : ℕ) : ℝ)) / (S : ℝ) ≤ x ^ 4 / 24 := by
    have h := div_le_div_of_nonneg_right
      (nat_div_le_real_div (y ^ 4) (24 * S ^ 3) (by unfold S; positivity)) hS.le
    calc (((y ^ 4 / (24 * S ^ 3) : ℕ) : ℝ)) / (S : ℝ)
        ≤ (((y ^ 4 : ℕ) : ℝ) / ((24 * S ^ 3 : ℕ) : ℝ)) / (S : ℝ) := h
      _ = x ^ 4 / 24 := by simp only [x]; push_cast; ring
  have ht5 : (((y ^ 5 / (120 * S ^ 4) : ℕ) : ℝ)) / (S : ℝ) ≤ x ^ 5 / 120 := by
    have h := div_le_div_of_nonneg_right
      (nat_div_le_real_div (y ^ 5) (120 * S ^ 4) (by unfold S; positivity)) hS.le
    calc (((y ^ 5 / (120 * S ^ 4) : ℕ) : ℝ)) / (S : ℝ)
        ≤ (((y ^ 5 : ℕ) : ℝ) / ((120 * S ^ 4 : ℕ) : ℝ)) / (S : ℝ) := h
      _ = x ^ 5 / 120 := by simp only [x]; push_cast; ring
  set f0 : ℕ :=
    S + y + y ^ 2 / (2 * S) + y ^ 3 / (6 * S ^ 2) + y ^ 4 / (24 * S ^ 3) + y ^ 5 / (120 * S ^ 4)
  have hf0 : ((f0 : ℕ) : ℝ) / (S : ℝ) ≤ Real.exp x := by
    have hsplit : ((f0 : ℕ) : ℝ) / (S : ℝ) =
        1 + x + (((y ^ 2 / (2 * S) : ℕ) : ℝ)) / (S : ℝ) +
          (((y ^ 3 / (6 * S ^ 2) : ℕ) : ℝ)) / (S : ℝ) +
          (((y ^ 4 / (24 * S ^ 3) : ℕ) : ℝ)) / (S : ℝ) +
          (((y ^ 5 / (120 * S ^ 4) : ℕ) : ℝ)) / (S : ℝ) := by
      simp only [f0, x]; push_cast; field_simp [hS.ne']
    rw [hsplit]; linarith
  have h4 := sqLo_sound (sqLo_sound (sqLo_sound (sqLo_sound hf0)))
  have hexp16 : (((Real.exp x ^ 2) ^ 2) ^ 2) ^ 2 = Real.exp (16 * x) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← Real.exp_nat_mul]; norm_num
  simpa only [expLower16, f0, hexp16] using h4

lemma expUpper16_sound {y : ℕ} (hy : y ≤ S / 2) :
    Real.exp (16 * ((y : ℝ) / (S : ℝ))) ≤ ((expUpper16 y : ℕ) : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := by unfold S; positivity
  set x : ℝ := (y : ℝ) / (S : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : |x| ≤ 1 := by
    rw [abs_of_nonneg hx0]
    have hy' : (y : ℝ) ≤ (S : ℝ) := by exact_mod_cast le_trans hy (Nat.div_le_self S 2)
    exact (div_le_one hS).mpr hy'
  have hb := Real.exp_bound (x := x) (n := 6) hx1 (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero] at hb
  simp only [Nat.factorial, Nat.cast_one, pow_zero, pow_one, div_one, zero_add,
    abs_of_nonneg hx0] at hb
  have hrem : x ^ 6 * ((Nat.succ 6 : ℝ) / (720 * 6)) ≤ x ^ 6 / 600 := by
    have hx6 : 0 ≤ x ^ 6 := by positivity
    norm_num; linarith
  have hexp_le : Real.exp x ≤
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 600 := by
    linarith [(abs_sub_le_iff.mp hb).1]
  have ht2 : x ^ 2 / 2 ≤ (((y ^ 2 / (2 * S) + 1 : ℕ) : ℝ)) / (S : ℝ) := by
    have h := div_le_div_of_nonneg_right
      (real_div_le_nat_div_add_one (y ^ 2) (2 * S) (by unfold S; positivity)) hS.le
    calc x ^ 2 / 2 = (((y ^ 2 : ℕ) : ℝ) / ((2 * S : ℕ) : ℝ)) / (S : ℝ) := by
            simp only [x]; push_cast; ring
      _ ≤ (((y ^ 2 / (2 * S) + 1 : ℕ) : ℝ)) / (S : ℝ) := h
  have ht3 : x ^ 3 / 6 ≤ (((y ^ 3 / (6 * S ^ 2) + 1 : ℕ) : ℝ)) / (S : ℝ) := by
    have h := div_le_div_of_nonneg_right
      (real_div_le_nat_div_add_one (y ^ 3) (6 * S ^ 2) (by unfold S; positivity)) hS.le
    calc x ^ 3 / 6 = (((y ^ 3 : ℕ) : ℝ) / ((6 * S ^ 2 : ℕ) : ℝ)) / (S : ℝ) := by
            simp only [x]; push_cast; ring
      _ ≤ (((y ^ 3 / (6 * S ^ 2) + 1 : ℕ) : ℝ)) / (S : ℝ) := h
  have ht4 : x ^ 4 / 24 ≤ (((y ^ 4 / (24 * S ^ 3) + 1 : ℕ) : ℝ)) / (S : ℝ) := by
    have h := div_le_div_of_nonneg_right
      (real_div_le_nat_div_add_one (y ^ 4) (24 * S ^ 3) (by unfold S; positivity)) hS.le
    calc x ^ 4 / 24 = (((y ^ 4 : ℕ) : ℝ) / ((24 * S ^ 3 : ℕ) : ℝ)) / (S : ℝ) := by
            simp only [x]; push_cast; ring
      _ ≤ (((y ^ 4 / (24 * S ^ 3) + 1 : ℕ) : ℝ)) / (S : ℝ) := h
  have ht5 : x ^ 5 / 120 ≤ (((y ^ 5 / (120 * S ^ 4) + 1 : ℕ) : ℝ)) / (S : ℝ) := by
    have h := div_le_div_of_nonneg_right
      (real_div_le_nat_div_add_one (y ^ 5) (120 * S ^ 4) (by unfold S; positivity)) hS.le
    calc x ^ 5 / 120 = (((y ^ 5 : ℕ) : ℝ) / ((120 * S ^ 4 : ℕ) : ℝ)) / (S : ℝ) := by
            simp only [x]; push_cast; ring
      _ ≤ (((y ^ 5 / (120 * S ^ 4) + 1 : ℕ) : ℝ)) / (S : ℝ) := h
  have ht6 : x ^ 6 / 600 ≤ (((y ^ 6 / (600 * S ^ 5) + 1 : ℕ) : ℝ)) / (S : ℝ) := by
    have h := div_le_div_of_nonneg_right
      (real_div_le_nat_div_add_one (y ^ 6) (600 * S ^ 5) (by unfold S; positivity)) hS.le
    calc x ^ 6 / 600 = (((y ^ 6 : ℕ) : ℝ) / ((600 * S ^ 5 : ℕ) : ℝ)) / (S : ℝ) := by
            simp only [x]; push_cast; ring
      _ ≤ (((y ^ 6 / (600 * S ^ 5) + 1 : ℕ) : ℝ)) / (S : ℝ) := h
  set e0 : ℕ :=
    S + y + (y ^ 2 / (2 * S) + 1) + (y ^ 3 / (6 * S ^ 2) + 1) + (y ^ 4 / (24 * S ^ 3) + 1) +
      (y ^ 5 / (120 * S ^ 4) + 1) + (y ^ 6 / (600 * S ^ 5) + 1)
  have he0 : Real.exp x ≤ ((e0 : ℕ) : ℝ) / (S : ℝ) := by
    have hsplit : ((e0 : ℕ) : ℝ) / (S : ℝ) =
        1 + x + (((y ^ 2 / (2 * S) + 1 : ℕ) : ℝ)) / (S : ℝ) +
          (((y ^ 3 / (6 * S ^ 2) + 1 : ℕ) : ℝ)) / (S : ℝ) +
          (((y ^ 4 / (24 * S ^ 3) + 1 : ℕ) : ℝ)) / (S : ℝ) +
          (((y ^ 5 / (120 * S ^ 4) + 1 : ℕ) : ℝ)) / (S : ℝ) +
          (((y ^ 6 / (600 * S ^ 5) + 1 : ℕ) : ℝ)) / (S : ℝ) := by
      simp only [e0, x]; push_cast; field_simp [hS.ne']
    rw [hsplit]; linarith
  have h1 := sqHi_sound (Real.exp_pos x).le he0
  have h2 := sqHi_sound (by positivity) h1
  have h3 := sqHi_sound (by positivity) h2
  have h4 := sqHi_sound (by positivity) h3
  have hexp16 : (((Real.exp x ^ 2) ^ 2) ^ 2) ^ 2 = Real.exp (16 * x) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← Real.exp_nat_mul]; norm_num
  simpa only [expUpper16, e0, hexp16] using h4

lemma log_le_of_expLower16 {p y : ℕ} (hp : 0 < p) (h : p * S ≤ expLower16 y) :
    Real.log (p : ℝ) ≤ 16 * ((y : ℝ) / (S : ℝ)) := by
  have hS : (0 : ℝ) < (S : ℝ) := by unfold S; positivity
  have hp' : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  rw [Real.log_le_iff_le_exp hp']
  have h1 : (p : ℝ) ≤ ((expLower16 y : ℕ) : ℝ) / (S : ℝ) := by
    rw [le_div_iff₀ hS]
    exact_mod_cast h
  exact h1.trans (expLower16_sound y)

lemma log_ge_of_expUpper16 {p y : ℕ} (hp : 0 < p) (hy : y ≤ S / 2) (h : expUpper16 y ≤ p * S) :
    16 * ((y : ℝ) / (S : ℝ)) ≤ Real.log (p : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := by unfold S; positivity
  have hp' : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  rw [Real.le_log_iff_exp_le hp']
  have h1 : ((expUpper16 y : ℕ) : ℝ) / (S : ℝ) ≤ (p : ℝ) := by
    rw [div_le_iff₀ hS]
    exact_mod_cast h
  exact (expUpper16_sound hy).trans h1

/-! ### Part 1: `|x - ψ(x)| ≤ 0.94 * √x` for `11 < x < 100` -/

def primes100 : List (ℕ × ℕ × ℕ) := [
  (2, 4328, 4334), (3, 6862, 6868), (5, 10056, 10061), (7, 12159, 12165), (11, 14982, 14988),
  (13, 16027, 16033), (17, 17704, 17709), (19, 18400, 18406), (23, 19593, 19599), (29, 21042, 21048),
  (31, 21460, 21465), (37, 22565, 22570), (41, 23207, 23212), (43, 23505, 23510), (47, 24061, 24066),
  (53, 24811, 24817), (59, 25482, 25488), (61, 25690, 25695), (67, 26276, 26282), (71, 26638, 26644),
  (73, 26812, 26818), (79, 27305, 27311), (83, 27615, 27619), (89, 28052, 28056), (97, 28590, 28594)
]

def checkPrimes100Logs : Bool :=
  primes100.all fun t =>
    decide (0 < t.1) && decide (t.2.1 ≤ S / 2) &&
    decide (expUpper16 t.2.1 ≤ t.1 * S) && decide (t.1 * S ≤ expLower16 t.2.2)

lemma checkPrimes100Logs_eq_true : checkPrimes100Logs = true := by decide +kernel
lemma primes100_nodup : (primes100.map Prod.fst).Nodup := by decide +kernel

lemma primes100_iff_prime {p : ℕ} (hp : p < 100) :
    p.Prime ↔ p ∈ primes100.map Prod.fst := by
  have h : (List.range 100).all (fun k => decide (k.Prime ↔ k ∈ primes100.map Prod.fst)) = true := by
    decide +kernel
  have hmem : p ∈ List.range 100 := List.mem_range.mpr hp
  simpa using List.all_eq_true.mp h p hmem

def psiLoSum (n : ℕ) : ℕ := (primes100.map (fun t => Nat.log t.1 n * t.2.1)).sum
def psiHiSum (n : ℕ) : ℕ := (primes100.map (fun t => Nat.log t.1 n * t.2.2)).sum

def checkPsiStep (n : ℕ) : Bool :=
  let sLo := psiLoSum n
  let sHi := psiHiSum n
  let okHi := if 16 * sHi ≤ n * S then true
              else decide ((100 * (16 * sHi - n * S)) ^ 2 ≤ 94 ^ 2 * n * S ^ 2)
  let okLo := if (n + 1) * S ≤ 16 * sLo then true
              else decide ((100 * ((n + 1) * S - 16 * sLo)) ^ 2 ≤ 94 ^ 2 * (n + 1) * S ^ 2)
  okHi && okLo

lemma checkPsiRange_eq_true :
    (List.range 89).all (fun i => checkPsiStep (i + 11)) = true := by decide +kernel

private lemma psi_nat_eq_primes100_sum {n : ℕ} (hn : n < 100) :
    ψ (n : ℝ) = (primes100.map (fun t => (Nat.log t.1 n : ℝ) * Real.log (t.1 : ℝ))).sum := by
  rw [Chebyshev.psi_eq_sum_mul_log_prime]
  have hsub : Nat.primesLE n ⊆ (primes100.map Prod.fst).toFinset := by
    intro p hp
    rw [List.mem_toFinset]
    have hprime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hle : p ≤ n := Nat.le_of_mem_primesLE hp
    exact (primes100_iff_prime (lt_of_le_of_lt hle hn)).mp hprime
  rw [Finset.sum_subset hsub]
  · rw [List.sum_toFinset _ primes100_nodup, List.map_map]
    rfl
  · intro p hp hnot
    rw [List.mem_toFinset] at hp
    have hlt : p < 100 := by
      have h : (primes100.map Prod.fst).all (fun q => decide (q < 100)) = true := by decide +kernel
      simpa using List.all_eq_true.mp h p hp
    have hprime : p.Prime := (primes100_iff_prime hlt).mpr hp
    have hgt : n < p := by
      by_contra hle
      exact hnot (Nat.mem_primesLE.mpr ⟨Nat.le_of_not_lt hle, hprime⟩)
    rw [Nat.log_of_lt hgt, Nat.cast_zero, zero_mul]

private lemma list_sum_le_of_forall {α : Type*} (L : List α) (f g : α → ℝ)
    (h : ∀ a ∈ L, f a ≤ g a) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (List.mem_cons_self ..))
      (ih fun b hb => h b (List.mem_cons_of_mem a hb))

lemma psi_nat_bounds {n : ℕ} (hn : n < 100) :
    16 * ((psiLoSum n : ℝ) / (S : ℝ)) ≤ ψ (n : ℝ) ∧
    ψ (n : ℝ) ≤ 16 * ((psiHiSum n : ℝ) / (S : ℝ)) := by
  rw [psi_nat_eq_primes100_sum hn]
  have hS : (0 : ℝ) < (S : ℝ) := by unfold S; positivity
  have hlog : ∀ t ∈ primes100,
      16 * ((t.2.1 : ℝ) / (S : ℝ)) ≤ Real.log (t.1 : ℝ) ∧
      Real.log (t.1 : ℝ) ≤ 16 * ((t.2.2 : ℝ) / (S : ℝ)) := by
    intro t ht
    have hc := List.all_eq_true.mp checkPrimes100Logs_eq_true t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨hpos, hyle⟩, hup⟩, hlo⟩
    exact ⟨log_ge_of_expUpper16 hpos hyle hup, log_le_of_expLower16 hpos hlo⟩
  constructor
  · have hsum : (primes100.map (fun t =>
        (Nat.log t.1 n : ℝ) * (16 * ((t.2.1 : ℝ) / (S : ℝ))))).sum ≤
        (primes100.map (fun t => (Nat.log t.1 n : ℝ) * Real.log (t.1 : ℝ))).sum :=
      list_sum_le_of_forall primes100 _ _ fun t ht =>
        mul_le_mul_of_nonneg_left (hlog t ht).1 (Nat.cast_nonneg _)
    have hfactor : (primes100.map (fun t =>
        (Nat.log t.1 n : ℝ) * (16 * ((t.2.1 : ℝ) / (S : ℝ))))).sum =
        16 * ((psiLoSum n : ℝ) / (S : ℝ)) := by
      unfold psiLoSum
      have aux : ∀ L : List (ℕ × ℕ × ℕ),
          (L.map (fun t => (Nat.log t.1 n : ℝ) * (16 * ((t.2.1 : ℝ) / (S : ℝ))))).sum =
          16 * ((((L.map (fun t => Nat.log t.1 n * t.2.1)).sum : ℕ) : ℝ) / (S : ℝ)) := by
        intro L; induction L with
        | nil => simp
        | cons a rest ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, ih]; ring
      exact aux primes100
    linarith
  · have hsum : (primes100.map (fun t => (Nat.log t.1 n : ℝ) * Real.log (t.1 : ℝ))).sum ≤
        (primes100.map (fun t =>
          (Nat.log t.1 n : ℝ) * (16 * ((t.2.2 : ℝ) / (S : ℝ))))).sum :=
      list_sum_le_of_forall primes100 _ _ fun t ht =>
        mul_le_mul_of_nonneg_left (hlog t ht).2 (Nat.cast_nonneg _)
    have hfactor : (primes100.map (fun t =>
        (Nat.log t.1 n : ℝ) * (16 * ((t.2.2 : ℝ) / (S : ℝ))))).sum =
        16 * ((psiHiSum n : ℝ) / (S : ℝ)) := by
      unfold psiHiSum
      have aux : ∀ L : List (ℕ × ℕ × ℕ),
          (L.map (fun t => (Nat.log t.1 n : ℝ) * (16 * ((t.2.2 : ℝ) / (S : ℝ))))).sum =
          16 * ((((L.map (fun t => Nat.log t.1 n * t.2.2)).sum : ℕ) : ℝ) / (S : ℝ)) := by
        intro L; induction L with
        | nil => simp
        | cons a rest ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, ih]; ring
      exact aux primes100
    linarith

lemma sub_c_sqrt_mono {c a b : ℝ} (hc : c ≤ 2) (ha : 1 ≤ a) (hab : a ≤ b) :
    a - c * Real.sqrt a ≤ b - c * Real.sqrt b := by
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hsq : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  have hsa : 1 ≤ Real.sqrt a := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha
  have hdiff : b - a = (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) := by
    nlinarith [Real.mul_self_sqrt ha0, Real.mul_self_sqrt hb0]
  nlinarith

private lemma checkPsiStep_sound {n sLo sHi : ℕ}
    (hlo : 16 * ((sLo : ℝ) / (S : ℝ)) ≤ ψ (n : ℝ))
    (hhi : ψ (n : ℝ) ≤ 16 * ((sHi : ℝ) / (S : ℝ)))
    (hokHi : (if 16 * sHi ≤ n * S then true
              else decide ((100 * (16 * sHi - n * S)) ^ 2 ≤ 94 ^ 2 * n * S ^ 2)) = true)
    (hokLo : (if (n + 1) * S ≤ 16 * sLo then true
              else decide ((100 * ((n + 1) * S - 16 * sLo)) ^ 2 ≤ 94 ^ 2 * (n + 1) * S ^ 2)) = true) :
    ψ (n : ℝ) ≤ (n : ℝ) + 0.94 * Real.sqrt (n : ℝ) ∧
    ((n : ℝ) + 1) - 0.94 * Real.sqrt ((n : ℝ) + 1) ≤ ψ (n : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := by unfold S; positivity
  constructor
  · by_cases hcmp : 16 * sHi ≤ n * S
    · have hcmp' : (16 : ℝ) * (sHi : ℝ) ≤ (n : ℝ) * (S : ℝ) := by exact_mod_cast hcmp
      have h2 : 16 * ((sHi : ℝ) / (S : ℝ)) ≤ (n : ℝ) := by
        rw [← mul_div_assoc]
        exact (div_le_iff₀ hS).mpr hcmp'
      have hsq0 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
      linarith
    · simp only [hcmp, ↓reduceIte, decide_eq_true_eq] at hokHi
      have hlt : n * S < 16 * sHi := Nat.lt_of_not_ge hcmp
      have hsub : ((16 * sHi - n * S : ℕ) : ℝ) =
          16 * (sHi : ℝ) - (n : ℝ) * (S : ℝ) := by
        rw [Nat.cast_sub hlt.le]; push_cast; ring
      have hok' : (100 * (16 * (sHi : ℝ) - (n : ℝ) * (S : ℝ))) ^ 2 ≤
          (94 * Real.sqrt (n : ℝ) * (S : ℝ)) ^ 2 := by
        have hcast : ((100 * (16 * sHi - n * S) : ℕ) : ℝ) ^ 2 ≤
            (94 : ℝ) ^ 2 * (n : ℝ) * (S : ℝ) ^ 2 := by exact_mod_cast hokHi
        rw [Nat.cast_mul, Nat.cast_ofNat, hsub] at hcast
        have hrhs : (94 * Real.sqrt (n : ℝ) * (S : ℝ)) ^ 2 =
            (94 : ℝ) ^ 2 * (n : ℝ) * (S : ℝ) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        linarith
      have hrhs_nn : 0 ≤ 94 * Real.sqrt (n : ℝ) * (S : ℝ) := by positivity
      have hlin : 100 * (16 * (sHi : ℝ) - (n : ℝ) * (S : ℝ)) ≤
          94 * Real.sqrt (n : ℝ) * (S : ℝ) := by
        have h := sq_le_sq.mp hok'
        rw [abs_of_nonneg hrhs_nn] at h
        exact (le_abs_self _).trans h
      have hdiv : 16 * ((sHi : ℝ) / (S : ℝ)) - (n : ℝ) ≤ 0.94 * Real.sqrt (n : ℝ) := by
        have h := div_le_div_of_nonneg_right hlin (by positivity : (0 : ℝ) ≤ 100 * (S : ℝ))
        have hl : 100 * (16 * (sHi : ℝ) - (n : ℝ) * (S : ℝ)) / (100 * (S : ℝ)) =
            16 * ((sHi : ℝ) / (S : ℝ)) - (n : ℝ) := by field_simp [hS.ne']
        have hr : 94 * Real.sqrt (n : ℝ) * (S : ℝ) / (100 * (S : ℝ)) =
            0.94 * Real.sqrt (n : ℝ) := by field_simp [hS.ne']; ring
        linarith
      linarith
  · by_cases hcmp : (n + 1) * S ≤ 16 * sLo
    · have hcmp' : ((n : ℝ) + 1) * (S : ℝ) ≤ 16 * (sLo : ℝ) := by exact_mod_cast hcmp
      have h2 : (n : ℝ) + 1 ≤ 16 * ((sLo : ℝ) / (S : ℝ)) := by
        rw [← mul_div_assoc]
        exact (le_div_iff₀ hS).mpr hcmp'
      have hsq0 : 0 ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_nonneg _
      linarith
    · simp only [hcmp, ↓reduceIte, decide_eq_true_eq] at hokLo
      have hlt : 16 * sLo < (n + 1) * S := Nat.lt_of_not_ge hcmp
      have hsub : (((n + 1) * S - 16 * sLo : ℕ) : ℝ) =
          ((n : ℝ) + 1) * (S : ℝ) - 16 * (sLo : ℝ) := by
        rw [Nat.cast_sub hlt.le]; push_cast; ring
      have hok' : (100 * (((n : ℝ) + 1) * (S : ℝ) - 16 * (sLo : ℝ))) ^ 2 ≤
          (94 * Real.sqrt ((n : ℝ) + 1) * (S : ℝ)) ^ 2 := by
        have hcast : ((100 * ((n + 1) * S - 16 * sLo) : ℕ) : ℝ) ^ 2 ≤
            (94 : ℝ) ^ 2 * ((n : ℝ) + 1) * (S : ℝ) ^ 2 := by exact_mod_cast hokLo
        rw [Nat.cast_mul, Nat.cast_ofNat, hsub] at hcast
        have hrhs : (94 * Real.sqrt ((n : ℝ) + 1) * (S : ℝ)) ^ 2 =
            (94 : ℝ) ^ 2 * ((n : ℝ) + 1) * (S : ℝ) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        linarith
      have hrhs_nn : 0 ≤ 94 * Real.sqrt ((n : ℝ) + 1) * (S : ℝ) :=
        mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hS.le
      have hlin : 100 * (((n : ℝ) + 1) * (S : ℝ) - 16 * (sLo : ℝ)) ≤
          94 * Real.sqrt ((n : ℝ) + 1) * (S : ℝ) := by
        have h := sq_le_sq.mp hok'
        rw [abs_of_nonneg hrhs_nn] at h
        exact (le_abs_self _).trans h
      have hdiv : ((n : ℝ) + 1) - 16 * ((sLo : ℝ) / (S : ℝ)) ≤
          0.94 * Real.sqrt ((n : ℝ) + 1) := by
        have h := div_le_div_of_nonneg_right hlin
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 100) hS.le)
        have hl : 100 * (((n : ℝ) + 1) * (S : ℝ) - 16 * (sLo : ℝ)) / (100 * (S : ℝ)) =
            ((n : ℝ) + 1) - 16 * ((sLo : ℝ) / (S : ℝ)) := by field_simp [hS.ne']
        have hr : 94 * Real.sqrt ((n : ℝ) + 1) * (S : ℝ) / (100 * (S : ℝ)) =
            0.94 * Real.sqrt ((n : ℝ) + 1) := by field_simp [hS.ne']; ring
        linarith
      linarith

/-- Certified small-range bound for `(1.5)`: `|x - ψ(x)| ≤ 0.94 * √x` for `11 < x < 100`. -/
theorem psi_bound_small {x : ℝ} (hx1 : 11 < x) (hx2 : x < 100) :
    |x - ψ x| ≤ 0.94 * Real.sqrt x := by
  set n : ℕ := ⌊x⌋₊
  have hn_le : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hn11 : 11 ≤ n := Nat.le_floor (by norm_num; linarith)
  have hn100 : n < 100 := (Nat.floor_lt (by linarith)).mpr hx2
  have hpsi_eq : ψ x = ψ (n : ℝ) := Chebyshev.psi_eq_psi_coe_floor x
  rw [hpsi_eq]
  have ⟨hlo, hhi⟩ := psi_nat_bounds hn100
  have hstep : checkPsiStep n = true := by
    have hmem : n - 11 ∈ List.range 89 := List.mem_range.mpr (by omega)
    have h := List.all_eq_true.mp checkPsiRange_eq_true (n - 11) hmem
    rwa [Nat.sub_add_cancel hn11] at h
  unfold checkPsiStep at hstep
  simp only [Bool.and_eq_true] at hstep
  have ⟨h1, h2⟩ := checkPsiStep_sound hlo hhi hstep.1 hstep.2
  rw [abs_le]
  constructor
  · have hsq_le : Real.sqrt (n : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hn_le
    linarith
  · have hmono : x - 0.94 * Real.sqrt x ≤ ((n : ℝ) + 1) - 0.94 * Real.sqrt ((n : ℝ) + 1) :=
      sub_c_sqrt_mono (by norm_num) (by linarith) hx_lt.le
    linarith

/-! ### Part 2: `0.05 * √x < x - θ(x)` for `1 ≤ x < 1600` -/

def primes1600 : List (ℕ × ℕ) := [
  (2, 4334), (3, 6868), (5, 10061), (7, 12165), (11, 14988), (13, 16033), (17, 17709), (19, 18406),
  (23, 19599), (29, 21048), (31, 21465), (37, 22570), (41, 23212), (43, 23510), (47, 24066), (53, 24817),
  (59, 25488), (61, 25695), (67, 26282), (71, 26644), (73, 26818), (79, 27311), (83, 27619), (89, 28056),
  (97, 28594), (101, 28847), (103, 28969), (107, 29207), (109, 29323), (113, 29549), (127, 30278), (131, 30472),
  (137, 30752), (139, 30843), (149, 31277), (151, 31360), (157, 31604), (163, 31839), (167, 31990), (173, 32211),
  (179, 32423), (181, 32493), (191, 32829), (193, 32894), (197, 33022), (199, 33085), (211, 33451), (223, 33797),
  (227, 33909), (229, 33964), (233, 34071), (239, 34230), (241, 34282), (251, 34536), (257, 34684), (263, 34828),
  (269, 34969), (271, 35015), (277, 35153), (281, 35242), (283, 35286), (293, 35503), (307, 35795), (311, 35876),
  (313, 35916), (317, 35995), (331, 36265), (337, 36378), (347, 36560), (349, 36597), (353, 36667), (359, 36773),
  (367, 36911), (373, 37012), (379, 37112), (383, 37178), (389, 37275), (397, 37402), (401, 37464), (409, 37588),
  (419, 37739), (421, 37769), (431, 37915), (433, 37945), (439, 38030), (443, 38087), (449, 38171), (457, 38282),
  (461, 38336), (463, 38364), (467, 38417), (479, 38575), (487, 38679), (491, 38730), (499, 38831), (503, 38881),
  (509, 38955), (521, 39100), (523, 39125), (541, 39337), (547, 39406), (557, 39518), (563, 39585), (569, 39652),
  (571, 39673), (577, 39740), (587, 39845), (593, 39910), (599, 39973), (601, 39993), (607, 40055), (613, 40117),
  (617, 40158), (619, 40178), (631, 40299), (641, 40397), (643, 40416), (647, 40454), (653, 40512), (659, 40569),
  (661, 40588), (673, 40701), (677, 40738), (683, 40793), (691, 40866), (701, 40956), (709, 41027), (719, 41114),
  (727, 41183), (733, 41235), (739, 41286), (743, 41319), (751, 41386), (757, 41436), (761, 41469), (769, 41534),
  (773, 41567), (787, 41679), (797, 41758), (809, 41852), (811, 41866), (821, 41944), (823, 41958), (827, 41989),
  (829, 42004), (839, 42079), (853, 42183), (857, 42211), (859, 42226), (863, 42255), (877, 42355), (881, 42384),
  (883, 42398), (887, 42427), (907, 42566), (911, 42594), (919, 42648), (929, 42716), (937, 42770), (941, 42796),
  (947, 42835), (953, 42875), (967, 42966), (971, 42991), (977, 43031), (983, 43068), (991, 43119), (997, 43157),
  (1009, 43232), (1013, 43257), (1019, 43294), (1021, 43306), (1031, 43367), (1033, 43379), (1039, 43415), (1049, 43475),
  (1051, 43487), (1061, 43546), (1063, 43558), (1069, 43593), (1087, 43697), (1091, 43720), (1093, 43732), (1097, 43754),
  (1103, 43789), (1109, 43823), (1117, 43868), (1123, 43901), (1129, 43935), (1151, 44055), (1153, 44066), (1163, 44120),
  (1171, 44163), (1181, 44216), (1187, 44248), (1193, 44279), (1201, 44321), (1213, 44383), (1217, 44403), (1223, 44434),
  (1229, 44465), (1231, 44475), (1237, 44505), (1249, 44565), (1259, 44615), (1277, 44705), (1279, 44715), (1283, 44735),
  (1289, 44763), (1291, 44773), (1297, 44802), (1301, 44820), (1303, 44830), (1307, 44849), (1319, 44906), (1321, 44916),
  (1327, 44944), (1361, 45103), (1367, 45131), (1373, 45158), (1381, 45194), (1399, 45275), (1409, 45319), (1423, 45381),
  (1427, 45399), (1429, 45407), (1433, 45424), (1439, 45451), (1447, 45485), (1451, 45502), (1453, 45511), (1459, 45537),
  (1471, 45588), (1481, 45631), (1483, 45639), (1487, 45656), (1489, 45664), (1493, 45682), (1499, 45706), (1511, 45756),
  (1523, 45806), (1531, 45839), (1543, 45887), (1549, 45911), (1553, 45927), (1559, 45951), (1567, 45983), (1571, 45999),
  (1579, 46031), (1583, 46046), (1597, 46102)
]

def hasSmallDiv (n : ℕ) : Bool :=
  (List.range 39).any fun j =>
    let d := j + 2
    decide (d < n) && decide (n % d == 0)

lemma not_prime_of_hasSmallDiv {n : ℕ} (h : hasSmallDiv n = true) : ¬ n.Prime := by
  unfold hasSmallDiv at h
  rw [List.any_eq_true] at h
  obtain ⟨j, -, hj⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hj
  intro hp
  have hdvd : j + 2 ∣ n := Nat.dvd_of_mod_eq_zero hj.2
  rcases hp.eq_one_or_self_of_dvd (j + 2) hdvd with h1 | h2 <;> omega

def checkThetaStep (n acc : ℕ) : Bool :=
  decide (16 * acc < n * S) &&
  decide (n * S ^ 2 < 400 * (n * S - 16 * acc) ^ 2)

lemma checkThetaStep_sound {n acc : ℕ} (hθ : θ (n : ℝ) ≤ 16 * ((acc : ℝ) / (S : ℝ)))
    (h : checkThetaStep n acc = true) :
    0.05 * Real.sqrt (n : ℝ) < (n : ℝ) - θ (n : ℝ) := by
  unfold checkThetaStep at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hlt, hsq⟩
  have hS : (0 : ℝ) < (S : ℝ) := by unfold S; positivity
  have hsub : ((n * S - 16 * acc : ℕ) : ℝ) = (n : ℝ) * (S : ℝ) - 16 * (acc : ℝ) := by
    rw [Nat.cast_sub hlt.le]; push_cast; ring
  have hsq' : (Real.sqrt (n : ℝ) * (S : ℝ)) ^ 2 <
      (20 * ((n : ℝ) * (S : ℝ) - 16 * (acc : ℝ))) ^ 2 := by
    have hcast : (n : ℝ) * (S : ℝ) ^ 2 <
        400 * ((n * S - 16 * acc : ℕ) : ℝ) ^ 2 := by exact_mod_cast hsq
    rw [hsub] at hcast
    have hnsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    nlinarith
  have hpos_r : 0 < 20 * ((n : ℝ) * (S : ℝ) - 16 * (acc : ℝ)) := by
    have : 16 * (acc : ℝ) < (n : ℝ) * (S : ℝ) := by exact_mod_cast hlt
    linarith
  have hpos_l : 0 ≤ Real.sqrt (n : ℝ) * (S : ℝ) := by positivity
  have hlin : Real.sqrt (n : ℝ) * (S : ℝ) < 20 * ((n : ℝ) * (S : ℝ) - 16 * (acc : ℝ)) := by
    nlinarith
  have hdiv := div_lt_div_of_pos_right hlin (by positivity : (0 : ℝ) < 20 * (S : ℝ))
  have hl : Real.sqrt (n : ℝ) * (S : ℝ) / (20 * (S : ℝ)) = 0.05 * Real.sqrt (n : ℝ) := by
    field_simp [hS.ne']; ring
  have hr : 20 * ((n : ℝ) * (S : ℝ) - 16 * (acc : ℝ)) / (20 * (S : ℝ)) =
      (n : ℝ) - 16 * ((acc : ℝ) / (S : ℝ)) := by
    field_simp [hS.ne']
  linarith

def checkThetaWalk : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _, _ => true
  | steps + 1, n, acc, L =>
    match L with
    | (p, y) :: rest =>
      if n == p then
        decide (0 < p) && decide (p * S ≤ expLower16 y) &&
        checkThetaStep n (acc + y) && checkThetaWalk steps (n + 1) (acc + y) rest
      else
        (decide (n < 2) || hasSmallDiv n) &&
        checkThetaStep n acc && checkThetaWalk steps (n + 1) acc ((p, y) :: rest)
    | [] =>
      (decide (n < 2) || hasSmallDiv n) &&
      checkThetaStep n acc && checkThetaWalk steps (n + 1) acc []

lemma checkThetaWalk_eq_true : checkThetaWalk 1599 1 0 primes1600 = true := by decide +kernel

private lemma theta_nat_succ (n : ℕ) :
    θ ((n + 1 : ℕ) : ℝ) = θ (n : ℝ) + if (n + 1).Prime then Real.log ((n + 1 : ℕ) : ℝ) else 0 := by
  rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc]
  simp only [Nat.floor_natCast, Finset.sum_filter, Finset.sum_Icc_succ_top (Nat.zero_le _)]

private lemma checkThetaWalk_sound :
    ∀ (steps n acc : ℕ) (L : List (ℕ × ℕ)),
      1 ≤ n →
      θ ((n - 1 : ℕ) : ℝ) ≤ 16 * ((acc : ℝ) / (S : ℝ)) →
      checkThetaWalk steps n acc L = true →
      ∀ m : ℕ, n ≤ m → m < n + steps → 0.05 * Real.sqrt (m : ℝ) < (m : ℝ) - θ (m : ℝ) := by
  intro steps
  induction steps with
  | zero => intro n acc L _ _ _ m h1 h2; omega
  | succ steps ih =>
    intro n acc L hn hacc hwalk m hm1 hm2
    have hprev : θ (n : ℝ) = θ ((n - 1 : ℕ) : ℝ) + if n.Prime then Real.log (n : ℝ) else 0 := by
      have h := theta_nat_succ (n - 1)
      rwa [Nat.sub_add_cancel hn] at h
    cases L with
    | nil =>
      unfold checkThetaWalk at hwalk
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hwalk
      rcases hwalk with ⟨⟨hcomp, hstep⟩, hrest⟩
      have hnotp : ¬ n.Prime := by
        rcases hcomp with hlt2 | hdiv
        · intro hp; have := hp.two_le; omega
        · exact not_prime_of_hasSmallDiv hdiv
      have hθn : θ (n : ℝ) ≤ 16 * ((acc : ℝ) / (S : ℝ)) := by
        rw [hprev]; simp [hnotp]; exact hacc
      rcases Nat.eq_or_lt_of_le hm1 with rfl | hgt
      · exact checkThetaStep_sound hθn hstep
      · exact ih (n + 1) acc [] (by omega) (by simpa using hθn) hrest m (by omega) (by omega)
    | cons hd rest =>
      rcases hd with ⟨p, y⟩
      unfold checkThetaWalk at hwalk
      by_cases hnp : n = p
      · simp only [hnp, beq_self_eq_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hwalk
        rcases hwalk with ⟨⟨⟨hp0, hexp⟩, hstep⟩, hrest⟩
        have hlogp : Real.log (p : ℝ) ≤ 16 * ((y : ℝ) / (S : ℝ)) :=
          log_le_of_expLower16 hp0 hexp
        have hy_nn : 0 ≤ 16 * ((y : ℝ) / (S : ℝ)) := by unfold S; positivity
        have hθp : θ (p : ℝ) ≤ 16 * (((acc + y : ℕ) : ℝ) / (S : ℝ)) := by
          rw [← hnp, hprev, hnp]
          have hadd : (if p.Prime then Real.log (p : ℝ) else 0) ≤ 16 * ((y : ℝ) / (S : ℝ)) := by
            split_ifs
            · exact hlogp
            · exact hy_nn
          have hsplit : 16 * (((acc + y : ℕ) : ℝ) / (S : ℝ)) =
              16 * ((acc : ℝ) / (S : ℝ)) + 16 * ((y : ℝ) / (S : ℝ)) := by push_cast; ring
          rw [← hnp] at hadd ⊢
          linarith
        rcases Nat.eq_or_lt_of_le hm1 with rfl | hgt
        · rw [hnp]; exact checkThetaStep_sound hθp hstep
        · exact ih (p + 1) (acc + y) rest (by omega) (by simpa using hθp) hrest m
            (by omega) (by omega)
      · simp only [beq_iff_eq, hnp, ite_false, Bool.and_eq_true, Bool.or_eq_true,
          decide_eq_true_eq] at hwalk
        rcases hwalk with ⟨⟨hcomp, hstep⟩, hrest⟩
        have hnotp : ¬ n.Prime := by
          rcases hcomp with hlt2 | hdiv
          · intro hp; have := hp.two_le; omega
          · exact not_prime_of_hasSmallDiv hdiv
        have hθn : θ (n : ℝ) ≤ 16 * ((acc : ℝ) / (S : ℝ)) := by
          rw [hprev]; simp [hnotp]; exact hacc
        rcases Nat.eq_or_lt_of_le hm1 with rfl | hgt
        · exact checkThetaStep_sound hθn hstep
        · exact ih (n + 1) acc ((p, y) :: rest) (by omega) (by simpa using hθn) hrest m
            (by omega) (by omega)

/-- Certified small-range bound for `(1.7)`: `0.05 * √x < x - θ(x)` for `1 ≤ x < 1600`. -/
theorem theta_lower_small {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x < 1600) :
    0.05 * Real.sqrt x < x - θ x := by
  set n : ℕ := ⌊x⌋₊
  have hn_le : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hn1 : 1 ≤ n := Nat.le_floor (by simpa using hx1)
  have hn1600 : n < 1600 := (Nat.floor_lt (by linarith)).mpr hx2
  have hθ_eq : θ x = θ (n : ℝ) := Chebyshev.theta_eq_theta_coe_floor x
  rw [hθ_eq]
  have hnat : 0.05 * Real.sqrt (n : ℝ) < (n : ℝ) - θ (n : ℝ) :=
    checkThetaWalk_sound 1599 1 0 primes1600 (le_refl 1)
      (by simp [Chebyshev.theta_zero]) checkThetaWalk_eq_true n hn1 (by omega)
  have hmono : (n : ℝ) - 0.05 * Real.sqrt (n : ℝ) ≤ x - 0.05 * Real.sqrt x :=
    sub_c_sqrt_mono (by norm_num) (by exact_mod_cast hn1) hn_le
  linarith

end ButheTheorem2SmallCert
