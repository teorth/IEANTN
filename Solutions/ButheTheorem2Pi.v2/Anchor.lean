/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard, Teddy Tennant
-/
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An anchor for inverse summation

At 1422 the deficit of θ exceeds `2 √1422`. This lets us use the small-range π
estimate itself at the anchor rather than computing π and li there separately.
The primorial evaluator is from Joshua Pinckard's `ButheTheorem2Pi.v1/PrimesCert.lean`.
-/

namespace ButheTransfer

open Real

/-- Trial division by `d, d + 1, …` for at most `k` steps, stopping once `d * d > n`. -/
def noDivisorFrom (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, d => n < d * d || (n % d != 0 && noDivisorFrom n k (d + 1))

theorem noDivisorFrom_iff (n k d : ℕ) :
    noDivisorFrom n k d = true ↔ ∀ m, d ≤ m → m < d + k → m * m ≤ n → ¬m ∣ n := by
  induction k generalizing d with
  | zero => simp only [noDivisorFrom, true_iff]; intro m h1 h2; omega
  | succ k ih =>
    simp only [noDivisorFrom, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
      bne_iff_ne, ne_eq, ih]
    constructor
    · rintro (h | ⟨hd, h⟩) m hm1 hm2 hm3
      · exact absurd (Nat.mul_le_mul hm1 hm1) (by omega)
      · rcases hm1.eq_or_lt with rfl | hm1
        · exact fun hdvd ↦ hd (Nat.mod_eq_zero_of_dvd hdvd)
        · exact h m hm1 (by omega) hm3
    · intro h
      by_cases hn : n < d * d
      · exact Or.inl hn
      · exact Or.inr ⟨fun h0 ↦ h d le_rfl (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h0),
          fun m hm1 hm2 ↦ h m (by omega) (by omega)⟩

/-- Kernel-friendly primality predicate equivalent to `Nat.Prime`. -/
def isPrime (n : ℕ) : Bool := 2 ≤ n && noDivisorFrom n n 2

theorem isPrime_iff (n : ℕ) : isPrime n = true ↔ n.Prime := by
  rw [isPrime, Bool.and_eq_true, decide_eq_true_eq, noDivisorFrom_iff, Nat.prime_def_le_sqrt]
  refine and_congr_right fun _ ↦ forall_congr' fun m ↦ ?_
  constructor
  · exact fun h hm hsq ↦ h hm (by nlinarith [Nat.le_sqrt.mp hsq]) (Nat.le_sqrt.mp hsq)
  · exact fun h hm _ hsq ↦ h hm (Nat.le_sqrt.mpr hsq)

theorem filter_prime (N : ℕ) :
    (Finset.range N).filter Nat.Prime = (Finset.range N).filter (isPrime · = true) :=
  Finset.filter_congr fun n _ ↦ (isPrime_iff n).symm

/-- Tail-recursive primorial accumulator over `[a, b)`: multiplies `acc` by every prime in `[a, b)`. -/
def primRange (a b acc : ℕ) : ℕ :=
  if a < b then
    primRange (a + 1) b (if isPrime a then acc * a else acc)
  else acc
termination_by b - a

theorem primRange_eq (a b acc : ℕ) (hab : a ≤ b) :
    primRange a b acc = acc * ∏ p ∈ (Finset.Ico a b).filter (isPrime · = true), p := by
  induction hn : b - a generalizing a acc with
  | zero =>
    have hEq : a = b := by omega
    subst hEq
    unfold primRange
    simp
  | succ d ih =>
    have hlt : a < b := by omega
    rw [primRange]; simp only [hlt, ite_true]
    have hIco : Finset.Ico a b = insert a (Finset.Ico (a + 1) b) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.filter_insert]
    have hna : a ∉ (Finset.Ico (a + 1) b).filter (isPrime · = true) := by simp
    rw [ih (a + 1) _ (by omega) (by omega)]
    by_cases hp : isPrime a = true
    · simp only [hp, ite_true, Finset.prod_insert hna]
      ring
    · simp [hp]

theorem primRange_zero_eq_primorial (n : ℕ) :
    primRange 0 (n + 1) 1 = primorial n := by
  rw [primRange_eq 0 (n + 1) 1 (Nat.zero_le _), one_mul]
  unfold primorial
  rw [filter_prime, Nat.Ico_zero_eq_range]

private lemma theta_of_primorial_le {n k : ℕ} (h : primorial n ≤ 2 ^ k) :
    Chebyshev.theta (n : ℝ) ≤ (k : ℝ) * log 2 := by
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
  have hp : (0 : ℝ) < (primorial n : ℝ) := by exact_mod_cast primorial_pos n
  calc log (primorial n : ℝ) ≤ log ((2 : ℝ) ^ k) :=
        log_le_log hp (by exact_mod_cast h)
    _ = (k : ℝ) * log 2 := by rw [log_pow]

theorem log_anchor_lower : 7.25 ≤ log 1422 := by
  have h := log_le_log (by norm_num) (show (2 : ℝ) ^ 136 ≤ 1422 ^ 13 by norm_num)
  rw [log_pow, log_pow] at h
  norm_num at h
  linarith [log_two_gt_d9]

theorem anchor : 2 * √(1422 : ℝ) ≤ 1422 - Chebyshev.theta 1422 := by
  have hp : primorial 1422 ≤ 2 ^ 1942 := by
    rw [← primRange_zero_eq_primorial]
    decide +kernel
  have h := theta_of_primorial_le hp
  norm_num at h
  have hs : √(1422 : ℝ) ≤ 37.72 := by rw [sqrt_le_left (by norm_num)]; norm_num
  linarith [log_two_lt_d9]

end ButheTransfer
