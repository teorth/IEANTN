/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# A chain of primes, checked by the kernel

`climb N d a` starts at `a` and takes `2 ^ d` steps. Each step goes from `r` to the largest number
of the form `r + 2 i` with `1 ≤ i ≤ 189` that passes `test`, so by at most `378`. Passing `test`
means being coprime to `M`, the product of the primes up to `47`, and to the product of all numbers
below `2 ^ N` that are coprime to `M`. For a number below `4 ^ N` that makes it prime.

The functions are written with `Nat.rec` and `force` so that the kernel evaluates them quickly.
-/

namespace RamareSaouter2003Sol

/-- `force r f = f r`, written so that the kernel evaluates `r` to a literal first. -/
def force (r : Nat) (f : Nat → Nat) : Nat := Nat.rec (f 0) (fun n _ => f (n + 1)) r

theorem force_eq (r : Nat) (f : Nat → Nat) : force r f = f r := by cases r <;> rfl

/-- The product of the primes up to `47`. -/
def M : Nat := 614889782588491410

/-- `n` if it is coprime to `M`, and `1` otherwise. -/
def coprimePart (n : Nat) : Nat := cond (Nat.beq (Nat.gcd n M) 1) n 1

/-- The product of `coprimePart n` over `a ≤ n < a + 2 ^ d`. -/
def tree (d : Nat) : Nat → Nat :=
  Nat.rec (fun a => coprimePart a)
    (fun d ih a => Nat.mul (ih a) (ih (Nat.add a (Nat.pow 2 d)))) d

/-- `c` is coprime to `M` and to `P`. -/
def test (P c : Nat) : Bool :=
  cond (Nat.beq (Nat.gcd c M) 1) (Nat.beq (Nat.gcd c (Nat.mod P c)) 1) false

/-- The largest `r + 2 j` with `1 ≤ j ≤ i` that passes `test`, or `r`
if there is none. -/
def search (P r i : Nat) : Nat :=
  Nat.rec r (fun n ih => cond (test P (Nat.add r (Nat.mul 2 (n + 1))))
    (Nat.add r (Nat.mul 2 (n + 1))) ih) i

/-- `2 ^ d` steps of the chain. -/
def run (P d : Nat) : Nat → Nat :=
  Nat.rec (fun r => search P r 189) (fun _ ih r => force (ih r) ih) d

/-- `2 ^ d` steps of the chain from `a`, with the product over all numbers below `2 ^ N`. -/
def climb (N d a : Nat) : Nat := force (tree N 0) fun P => run P d a

theorem dvd_tree (d : Nat) : ∀ a n, a ≤ n → n < a + 2 ^ d → Nat.gcd n M = 1 → n ∣ tree d a := by
  induction d with
  | zero =>
    intro a n h1 h2 h3
    obtain rfl : n = a := by simp at h2; omega
    change n ∣ coprimePart n
    simp [coprimePart, h3]
  | succ d ih =>
    intro a n h1 h2 h3
    change n ∣ tree d a * tree d (a + 2 ^ d)
    rw [pow_succ] at h2
    by_cases h : n < a + 2 ^ d
    · exact Dvd.dvd.mul_right (ih a n h1 h h3) _
    · exact Dvd.dvd.mul_left (ih _ n (by omega) (by omega) h3) _

theorem prime_of_test {N c : Nat} (h1 : 1 < c) (h2 : c < 2 ^ N * 2 ^ N)
    (h : test (tree N 0) c = true) : c.Prime := by
  have hM : Nat.gcd c M = 1 := by
    by_contra h0
    simp [test, h0] at h
  have hP : Nat.gcd c (tree N 0) = 1 := by
    have h' : Nat.gcd c (tree N 0 % c) = 1 := by
      simp [test, hM] at h
      exact h
    rw [← h', Nat.gcd_comm c (_ % c), ← Nat.gcd_rec]
  by_contra hc
  have hq := Nat.minFac_prime (n := c) (by omega)
  have hsq : c.minFac ^ 2 ≤ c := Nat.minFac_sq_le_self (by omega) hc
  have hlt : c.minFac < 2 ^ N := by
    by_contra h0
    push Not at h0
    have := Nat.mul_le_mul h0 h0
    rw [pow_two] at hsq
    omega
  have hqM : Nat.gcd c.minFac M = 1 := Nat.Coprime.coprime_dvd_left (Nat.minFac_dvd c) hM
  have hdvd := Nat.dvd_gcd (Nat.minFac_dvd c) (dvd_tree N 0 _ (Nat.zero_le _) (by omega) hqM)
  rw [hP] at hdvd
  exact hq.one_lt.ne' (Nat.dvd_one.mp hdvd)

/-- Every number from `a` to `b` has a prime at or below it by less than `378`, and `b` is prime. -/
def Good (a b : Nat) : Prop :=
  b.Prime ∧ a ≤ b ∧ ∀ n, a ≤ n → n < b → ∃ p : Nat, p.Prime ∧ p ≤ n ∧ n < p + 378

theorem Good.trans {a b c : Nat} (h1 : Good a b) (h2 : Good b c) : Good a c := by
  refine ⟨h2.1, h1.2.1.trans h2.2.1, fun n hn hnc => ?_⟩
  by_cases h : n < b
  · exact h1.2.2 n hn h
  · exact h2.2.2 n (by omega) hnc

theorem search_spec (P r i : Nat) : search P r i = r ∨
    (test P (search P r i) = true ∧ r < search P r i ∧ search P r i ≤ r + 2 * i) := by
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    have e : search P r (i + 1) = cond (test P (r + 2 * (i + 1))) (r + 2 * (i + 1)) (search P r i) :=
      rfl
    rw [e]
    cases ht : test P (r + 2 * (i + 1)) with
    | true => exact Or.inr ⟨ht, by simp, by simp⟩
    | false =>
      rcases ih with h | ⟨h1, h2, h3⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2, by simp only [Bool.cond_false]; omega⟩

theorem run_succ (P d r : Nat) : run P (d + 1) r = run P d (run P d r) := force_eq _ _

theorem le_run (P d : Nat) : ∀ r, r ≤ run P d r := by
  induction d with
  | zero =>
    intro r
    change r ≤ search P r 189
    rcases search_spec P r 189 with h | h <;> omega
  | succ d ih => intro r; rw [run_succ]; exact (ih r).trans (ih _)

theorem good_run (N d : Nat) : ∀ r, r.Prime → run (tree N 0) d r < 2 ^ N * 2 ^ N →
    Good r (run (tree N 0) d r) := by
  induction d with
  | zero =>
    intro r hr hlt
    change search (tree N 0) r 189 < _ at hlt
    change Good r (search (tree N 0) r 189)
    rcases search_spec (tree N 0) r 189 with h | ⟨h1, h2, h3⟩
    · rw [h]
      exact ⟨hr, le_rfl, fun n h1 h2 => by omega⟩
    · exact ⟨prime_of_test (by have := hr.one_lt; omega) hlt h1, h2.le,
        fun n h4 h5 => ⟨r, hr, h4, by omega⟩⟩
  | succ d ih =>
    intro r hr hlt
    rw [run_succ] at hlt ⊢
    have h := ih r hr ((le_run _ _ _).trans_lt hlt)
    exact h.trans (ih _ h.1 hlt)

/-- What one evaluation of `climb` proves. -/
theorem good_of_climb {N d a b : Nat} (ha : a.Prime) (hb : b < 2 ^ N * 2 ^ N)
    (h : Nat.beq (climb N d a) b = true) : Good a b := by
  have h' : run (tree N 0) d a = b := by
    rw [← force_eq (tree N 0) fun P => run P d a]
    exact Nat.eq_of_beq_eq_true h
  rw [← h'] at hb ⊢
  exact good_run N d a ha hb

/-- One evaluation of `climb`, of `2 ^ 14` steps from `a` to `b`. It is a structure so that nothing
unfolds it when two such statements are compared. -/
structure Step (a b : Nat) : Prop where
  ok : Nat.beq (climb 17 14 a) b = true

theorem Step.good {a b : Nat} (h : Step a b) (ha : a.Prime) (hb : b < 2 ^ 17 * 2 ^ 17) :
    Good a b :=
  good_of_climb ha hb h.ok

theorem prime_start : Nat.Prime 10726905041 :=
  prime_of_test (N := 17) (by decide) (by decide) (by decide +kernel)

end RamareSaouter2003Sol
