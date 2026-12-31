/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import GapPrime

/-! # A certificate for one pair of consecutive primes -/

namespace PrimeGapRecords

open Pocklington

structure Row where
  left : PrimeCert
  right : PrimeCert
  divisors : List ℕ

def Row.pair (r : Row) := (r.left.val, r.right.val - r.left.val)

/-- Check the odd candidates from `n` up to but not including `q`. -/
def checkOdd (q n : ℕ) : List ℕ → Bool
  | [] => decide (q ≤ n)
  | d :: ds => decide (1 < d) && decide (d < n) && n % d == 0 && checkOdd q (n + 2) ds

private theorem composite {n d : ℕ} (hd : 1 < d) (hn : d < n) (hm : n % d = 0) :
    ¬ n.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega

private theorem interior (q n : ℕ) (ds : List ℕ) (h : checkOdd q n ds = true)
    (hn : 2 < n) (ho : n % 2 = 1) : ∀ k, n ≤ k → k < q → ¬ Nat.Prime k := by
  induction ds generalizing n with
  | nil =>
    simp only [checkOdd, decide_eq_true_eq] at h
    omega
  | cons d ds ih =>
    simp only [checkOdd, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    intro k hk hkq
    by_cases hkn : k = n
    · subst k
      exact composite h.1.1.1 h.1.1.2 h.1.2
    by_cases he : k = n + 1
    · exact composite (d := 2) (by omega) (by omega) (by omega)
    exact ih (n + 2) h.2 (by omega) (by omega) k (by omega) hkq

def Row.valid (r : Row) : Bool :=
  let p := r.left.val
  let q := r.right.val
  checkCert r.left && checkCert r.right && decide (p < q) &&
    (q == p + 1 || (decide (2 < p) && p % 2 == 1 && checkOdd q (p + 2) r.divisors))

theorem Row.sound (r : Row) (h : r.valid = true) :
    r.pair.1.Prime ∧ (r.pair.1 + r.pair.2).Prime ∧
    ∀ k : ℕ, r.pair.1 < k → k < r.pair.1 + r.pair.2 → ¬ k.Prime := by
  simp only [valid, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  simp only [pair, Nat.add_sub_of_le h.1.2.le]
  refine ⟨prime_of_checkCert _ h.1.1.1, prime_of_checkCert _ h.1.1.2, ?_⟩
  intro k hk hkq
  rcases h.2 with he | ⟨⟨hp, ho⟩, hds⟩
  · omega
  by_cases he : k = r.left.val + 1
  · exact composite (d := 2) (by omega) (by omega) (by omega)
  exact interior _ _ _ hds (by omega) (by omega) k (by omega) hkq

end PrimeGapRecords
