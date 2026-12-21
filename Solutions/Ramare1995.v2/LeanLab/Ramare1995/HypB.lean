/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import LeanLab.Ramare1995.Section9

/-!
Ramaré 1995, Section 9, hypothesis (b): the even numbers from `2n₀ + 6` to `2n₀ + 102` are sums of
two primes. For each even `g`, a prime `p < 10^4` with `g - p` prime; primality of `g - p` by Lucas'
test, Mathlib's `lucas_primality`, with the factorization of `q - 1` listed and checked by the kernel,
recursively, and primes below `10^4` by `primeB`.
-/

namespace LeanLab.Ramare1995.HypB
open LeanLab LeanLab.Ramare1995.Section9

/-- Binary modular power with fuel. -/
def pm : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m else
      let h := pm fuel a (e / 2) m
      if e % 2 = 1 then h * h % m * a % m else h * h % m

theorem pm_cast : ∀ fuel a e m, e < 2 ^ fuel → ((pm fuel a e m : ℕ) : ZMod m) = (a : ZMod m) ^ e := by
  intro fuel
  induction fuel with
  | zero => intro a e m he; simp at he; subst he; simp [pm]
  | succ k ih =>
    intro a e m he
    simp only [pm]
    by_cases h0 : e = 0
    · subst h0; simp
    · rw [if_neg h0]
      have hlt : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
      have IH := ih a (e / 2) m hlt
      have he2 : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      by_cases h1 : e % 2 = 1
      · rw [if_pos h1]
        simp only [Nat.cast_mul, ZMod.natCast_mod, IH]
        conv_rhs => rw [he2, h1, pow_add, pow_mul, pow_one]
        ring
      · rw [if_neg h1]
        have h1' : e % 2 = 0 := by omega
        simp only [Nat.cast_mul, ZMod.natCast_mod, IH]
        conv_rhs => rw [he2, h1', add_zero, pow_mul]
        ring

/-- Lucas' test with a listed factorization of `p - 1`, for `p < 2^128`. -/
theorem pratt (p a : ℕ) (L : List (ℕ × ℕ)) (hp : p < 2 ^ 128)
    (hprod : (L.map fun x => x.1 ^ x.2).prod = p - 1) (hprimes : ∀ x ∈ L, x.1.Prime)
    (hpow : pm 128 a (p - 1) p = 1 % p)
    (hnot : ∀ x ∈ L, pm 128 a ((p - 1) / x.1) p % p ≠ 1 % p) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [← pm_cast 128 a (p - 1) p (by omega), hpow]
    simp
  · intro q hq hqd heq
    rw [← hprod] at hqd
    obtain ⟨y, hy, hyd⟩ := (Nat.prime_iff.mp hq).dvd_prod_iff.mp hqd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hqx : q = x.1 :=
      (Nat.prime_dvd_prime_iff_eq hq (hprimes x hx)).mp (hq.dvd_of_dvd_pow hyd)
    subst hqx
    apply hnot x hx
    have h2 : (p - 1) / x.1 < 2 ^ 128 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    rw [← pm_cast 128 a _ p h2] at heq
    have := (ZMod.natCast_eq_natCast_iff' _ 1 p).mp (by rw [heq]; simp)
    simpa using this

theorem pB {n : ℕ} (h : primeB n = true) : n.Prime := primeB_sound h

theorem c10847 : Nat.Prime 10847 := by
  refine pratt 10847 5 [(2, 1), (11, 1), (17, 1), (29, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)

theorem c11251 : Nat.Prime 11251 := by
  refine pratt 11251 13 [(2, 1), (3, 2), (5, 4)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)

theorem c11437 : Nat.Prime 11437 := by
  refine pratt 11437 2 [(2, 2), (3, 1), (953, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)

theorem c12037 : Nat.Prime 12037 := by
  refine pratt 12037 5 [(2, 2), (3, 1), (17, 1), (59, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)

theorem c14389 : Nat.Prime 14389 := by
  refine pratt 14389 2 [(2, 2), (3, 1), (11, 1), (109, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)

theorem c21139 : Nat.Prime 21139 := by
  refine pratt 21139 2 [(2, 1), (3, 1), (13, 1), (271, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)

theorem c37057 : Nat.Prime 37057 := by
  refine pratt 37057 5 [(2, 6), (3, 1), (193, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)

theorem c39847 : Nat.Prime 39847 := by
  refine pratt 39847 5 [(2, 1), (3, 1), (29, 1), (229, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)

theorem c72421 : Nat.Prime 72421 := by
  refine pratt 72421 6 [(2, 2), (3, 1), (5, 1), (17, 1), (71, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)

theorem c80167 : Nat.Prime 80167 := by
  refine pratt 80167 3 [(2, 1), (3, 1), (31, 1), (431, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)

theorem c89101 : Nat.Prime 89101 := by
  refine pratt 89101 2 [(2, 2), (3, 4), (5, 2), (11, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)

theorem c108457 : Nat.Prime 108457 := by
  refine pratt 108457 5 [(2, 3), (3, 1), (4519, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)

theorem c118463 : Nat.Prime 118463 := by
  refine pratt 118463 5 [(2, 1), (61, 1), (971, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)

theorem c534607 : Nat.Prime 534607 := by
  refine pratt 534607 3 [(2, 1), (3, 1), (89101, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact c89101

theorem c634609 : Nat.Prime 634609 := by
  refine pratt 634609 7 [(2, 4), (3, 3), (13, 1), (113, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)

theorem c1224943 : Nat.Prime 1224943 := by
  refine pratt 1224943 23 [(2, 1), (3, 1), (109, 1), (1873, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)

theorem c2567941 : Nat.Prime 2567941 := by
  refine pratt 2567941 7 [(2, 2), (3, 1), (5, 1), (127, 1), (337, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)

theorem c6892603 : Nat.Prime 6892603 := by
  refine pratt 6892603 2 [(2, 1), (3, 1), (31, 1), (37057, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact c37057

theorem c23118607 : Nat.Prime 23118607 := by
  refine pratt 23118607 5 [(2, 1), (3, 2), (7, 1), (17, 1), (43, 1), (251, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)

theorem c30899597 : Nat.Prime 30899597 := by
  refine pratt 30899597 2 [(2, 2), (7, 2), (13, 1), (67, 1), (181, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)

theorem c63772717 : Nat.Prime 63772717 := by
  refine pratt 63772717 2 [(2, 2), (3, 1), (7, 2), (108457, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact c108457

theorem c68926031 : Nat.Prime 68926031 := by
  refine pratt 68926031 11 [(2, 1), (5, 1), (6892603, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact c6892603

theorem c170406371 : Nat.Prime 170406371 := by
  refine pratt 170406371 2 [(2, 1), (5, 1), (1571, 1), (10847, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact c10847

theorem c1575789463 : Nat.Prime 1575789463 := by
  refine pratt 1575789463 3 [(2, 1), (3, 2), (13, 3), (39847, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact c39847

theorem c3097954891 : Nat.Prime 3097954891 := by
  refine pratt 3097954891 2 [(2, 1), (3, 3), (5, 1), (59, 1), (113, 1), (1721, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)

theorem c3327821243 : Nat.Prime 3327821243 := by
  refine pratt 3327821243 2 [(2, 1), (137, 1), (1009, 1), (12037, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact c12037

theorem c3533565433 : Nat.Prime 3533565433 := by
  refine pratt 3533565433 5 [(2, 3), (3, 1), (19, 1), (107, 1), (72421, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact c72421

theorem c20279724007 : Nat.Prime 20279724007 := by
  refine pratt 20279724007 3 [(2, 1), (3, 1), (53, 1), (63772717, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact c63772717

theorem c37830214363 : Nat.Prime 37830214363 := by
  refine pratt 37830214363 2 [(2, 1), (3, 1), (37, 1), (170406371, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact c170406371

theorem c1041749013259 : Nat.Prime 1041749013259 := by
  refine pratt 1041749013259 2 [(2, 1), (3, 2), (1873, 1), (30899597, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact c30899597

theorem c10417490132591 : Nat.Prime 10417490132591 := by
  refine pratt 10417490132591 11 [(2, 1), (5, 1), (1041749013259, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact c1041749013259

theorem c10643099084197 : Nat.Prime 10643099084197 := by
  refine pratt 10643099084197 5 [(2, 2), (3, 1), (251, 1), (3533565433, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact c3533565433

theorem c111635091417679 : Nat.Prime 111635091417679 := by
  refine pratt 111635091417679 6 [(2, 1), (3, 1), (5591, 1), (3327821243, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact c3327821243

theorem c213697518369143 : Nat.Prime 213697518369143 := by
  refine pratt 213697518369143 5 [(2, 1), (11251, 1), (80167, 1), (118463, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact c11251
  · exact c80167
  · exact c118463

theorem c4532090349157951 : Nat.Prime 4532090349157951 := by
  refine pratt 4532090349157951 6 [(2, 1), (3, 1), (5, 2), (61, 1), (599, 1), (1303, 1), (634609, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact c634609

theorem c918861316335063799 : Nat.Prime 918861316335063799 := by
  refine pratt 918861316335063799 3 [(2, 1), (3, 1), (14389, 1), (10643099084197, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact c14389
  · exact c10643099084197

theorem c4007999999999999999999999992559 : Nat.Prime 4007999999999999999999999992559 := by
  refine pratt 4007999999999999999999999992559 17 [(2, 1), (29, 1), (1223, 1), (11437, 1), (23118607, 1), (213697518369143, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact c11437
  · exact c23118607
  · exact c213697518369143

theorem c4007999999999999999999999997307 : Nat.Prime 4007999999999999999999999997307 := by
  refine pratt 4007999999999999999999999997307 2 [(2, 1), (3, 2), (367, 1), (9511, 1), (1224943, 1), (2567941, 1), (20279724007, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact c1224943
  · exact c2567941
  · exact c20279724007

theorem c4007999999999999999999999999209 : Nat.Prime 4007999999999999999999999999209 := by
  refine pratt 4007999999999999999999999999209 11 [(2, 3), (3, 1), (534607, 1), (68926031, 1), (4532090349157951, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact c534607
  · exact c68926031
  · exact c4532090349157951

theorem c4007999999999999999999999999851 : Nat.Prime 4007999999999999999999999999851 := by
  refine pratt 4007999999999999999999999999851 7 [(2, 1), (3, 1), (5, 2), (7, 1), (11, 1), (21139, 1), (1575789463, 1), (10417490132591, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact c21139
  · exact c1575789463
  · exact c10417490132591

theorem c4007999999999999999999999999873 : Nat.Prime 4007999999999999999999999999873 := by
  refine pratt 4007999999999999999999999999873 3 [(2, 7), (11, 1), (3097954891, 1), (918861316335063799, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact c3097954891
  · exact c918861316335063799

theorem c4007999999999999999999999999897 : Nat.Prime 4007999999999999999999999999897 := by
  refine pratt 4007999999999999999999999999897 3 [(2, 3), (97, 1), (1223, 1), (37830214363, 1), (111635091417679, 1)] (by norm_num)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact c37830214363
  · exact c111635091417679

/-- **Hypothesis (b), second half**: `{n₀, …, n₀ + 48} ⊆ 𝒜`. -/
theorem hypBHigh : HypBHigh := by
  intro i hi
  interval_cases i
  · exact ⟨109, 4007999999999999999999999999897, pB (by decide +kernel), c4007999999999999999999999999897, by unfold n₀; norm_num⟩
  · exact ⟨157, 4007999999999999999999999999851, pB (by decide +kernel), c4007999999999999999999999999851, by unfold n₀; norm_num⟩
  · exact ⟨113, 4007999999999999999999999999897, pB (by decide +kernel), c4007999999999999999999999999897, by unfold n₀; norm_num⟩
  · exact ⟨139, 4007999999999999999999999999873, pB (by decide +kernel), c4007999999999999999999999999873, by unfold n₀; norm_num⟩
  · exact ⟨163, 4007999999999999999999999999851, pB (by decide +kernel), c4007999999999999999999999999851, by unfold n₀; norm_num⟩
  · exact ⟨7457, 4007999999999999999999999992559, pB (by decide +kernel), c4007999999999999999999999992559, by unfold n₀; norm_num⟩
  · exact ⟨167, 4007999999999999999999999999851, pB (by decide +kernel), c4007999999999999999999999999851, by unfold n₀; norm_num⟩
  · exact ⟨811, 4007999999999999999999999999209, pB (by decide +kernel), c4007999999999999999999999999209, by unfold n₀; norm_num⟩
  · exact ⟨149, 4007999999999999999999999999873, pB (by decide +kernel), c4007999999999999999999999999873, by unfold n₀; norm_num⟩
  · exact ⟨127, 4007999999999999999999999999897, pB (by decide +kernel), c4007999999999999999999999999897, by unfold n₀; norm_num⟩
  · exact ⟨2719, 4007999999999999999999999997307, pB (by decide +kernel), c4007999999999999999999999997307, by unfold n₀; norm_num⟩
  · exact ⟨131, 4007999999999999999999999999897, pB (by decide +kernel), c4007999999999999999999999999897, by unfold n₀; norm_num⟩
  · exact ⟨157, 4007999999999999999999999999873, pB (by decide +kernel), c4007999999999999999999999999873, by unfold n₀; norm_num⟩
  · exact ⟨181, 4007999999999999999999999999851, pB (by decide +kernel), c4007999999999999999999999999851, by unfold n₀; norm_num⟩
  · exact ⟨137, 4007999999999999999999999999897, pB (by decide +kernel), c4007999999999999999999999999897, by unfold n₀; norm_num⟩
  · exact ⟨139, 4007999999999999999999999999897, pB (by decide +kernel), c4007999999999999999999999999897, by unfold n₀; norm_num⟩
  · exact ⟨829, 4007999999999999999999999999209, pB (by decide +kernel), c4007999999999999999999999999209, by unfold n₀; norm_num⟩
  · exact ⟨167, 4007999999999999999999999999873, pB (by decide +kernel), c4007999999999999999999999999873, by unfold n₀; norm_num⟩
  · exact ⟨191, 4007999999999999999999999999851, pB (by decide +kernel), c4007999999999999999999999999851, by unfold n₀; norm_num⟩
  · exact ⟨193, 4007999999999999999999999999851, pB (by decide +kernel), c4007999999999999999999999999851, by unfold n₀; norm_num⟩
  · exact ⟨149, 4007999999999999999999999999897, pB (by decide +kernel), c4007999999999999999999999999897, by unfold n₀; norm_num⟩
  · exact ⟨151, 4007999999999999999999999999897, pB (by decide +kernel), c4007999999999999999999999999897, by unfold n₀; norm_num⟩
  · exact ⟨199, 4007999999999999999999999999851, pB (by decide +kernel), c4007999999999999999999999999851, by unfold n₀; norm_num⟩
  · exact ⟨179, 4007999999999999999999999999873, pB (by decide +kernel), c4007999999999999999999999999873, by unfold n₀; norm_num⟩
  · exact ⟨157, 4007999999999999999999999999897, pB (by decide +kernel), c4007999999999999999999999999897, by unfold n₀; norm_num⟩
  · exact ⟨2749, 4007999999999999999999999997307, pB (by decide +kernel), c4007999999999999999999999997307, by unfold n₀; norm_num⟩
  · exact ⟨7499, 4007999999999999999999999992559, pB (by decide +kernel), c4007999999999999999999999992559, by unfold n₀; norm_num⟩
  · exact ⟨163, 4007999999999999999999999999897, pB (by decide +kernel), c4007999999999999999999999999897, by unfold n₀; norm_num⟩
  · exact ⟨211, 4007999999999999999999999999851, pB (by decide +kernel), c4007999999999999999999999999851, by unfold n₀; norm_num⟩
  · exact ⟨167, 4007999999999999999999999999897, pB (by decide +kernel), c4007999999999999999999999999897, by unfold n₀; norm_num⟩
  · exact ⟨193, 4007999999999999999999999999873, pB (by decide +kernel), c4007999999999999999999999999873, by unfold n₀; norm_num⟩
  · exact ⟨859, 4007999999999999999999999999209, pB (by decide +kernel), c4007999999999999999999999999209, by unfold n₀; norm_num⟩
  · exact ⟨173, 4007999999999999999999999999897, pB (by decide +kernel), c4007999999999999999999999999897, by unfold n₀; norm_num⟩
  · exact ⟨199, 4007999999999999999999999999873, pB (by decide +kernel), c4007999999999999999999999999873, by unfold n₀; norm_num⟩
  · exact ⟨223, 4007999999999999999999999999851, pB (by decide +kernel), c4007999999999999999999999999851, by unfold n₀; norm_num⟩
  · exact ⟨179, 4007999999999999999999999999897, pB (by decide +kernel), c4007999999999999999999999999897, by unfold n₀; norm_num⟩
  · exact ⟨181, 4007999999999999999999999999897, pB (by decide +kernel), c4007999999999999999999999999897, by unfold n₀; norm_num⟩
  · exact ⟨229, 4007999999999999999999999999851, pB (by decide +kernel), c4007999999999999999999999999851, by unfold n₀; norm_num⟩
  · exact ⟨7523, 4007999999999999999999999992559, pB (by decide +kernel), c4007999999999999999999999992559, by unfold n₀; norm_num⟩
  · exact ⟨211, 4007999999999999999999999999873, pB (by decide +kernel), c4007999999999999999999999999873, by unfold n₀; norm_num⟩
  · exact ⟨877, 4007999999999999999999999999209, pB (by decide +kernel), c4007999999999999999999999999209, by unfold n₀; norm_num⟩
  · exact ⟨191, 4007999999999999999999999999897, pB (by decide +kernel), c4007999999999999999999999999897, by unfold n₀; norm_num⟩
  · exact ⟨193, 4007999999999999999999999999897, pB (by decide +kernel), c4007999999999999999999999999897, by unfold n₀; norm_num⟩
  · exact ⟨241, 4007999999999999999999999999851, pB (by decide +kernel), c4007999999999999999999999999851, by unfold n₀; norm_num⟩
  · exact ⟨197, 4007999999999999999999999999897, pB (by decide +kernel), c4007999999999999999999999999897, by unfold n₀; norm_num⟩
  · exact ⟨199, 4007999999999999999999999999897, pB (by decide +kernel), c4007999999999999999999999999897, by unfold n₀; norm_num⟩
  · exact ⟨2791, 4007999999999999999999999997307, pB (by decide +kernel), c4007999999999999999999999997307, by unfold n₀; norm_num⟩
  · exact ⟨227, 4007999999999999999999999999873, pB (by decide +kernel), c4007999999999999999999999999873, by unfold n₀; norm_num⟩
  · exact ⟨229, 4007999999999999999999999999873, pB (by decide +kernel), c4007999999999999999999999999873, by unfold n₀; norm_num⟩

/-- **Section 9, large range, with hypothesis (b) proved**: Theorem 2, Theorem 9.1 and even
Goldbach up to `2 · 10^10` imply that every even `N ≥ 6 n₀ + 18` is a sum of at most 6 primes. -/
theorem large_even_of' (h2 : Theorem2) (h91 : Theorem91) (hG : EvenGoldbachUpTo (2 * 10 ^ 10)) :
    ∀ N : ℕ, Even N → 6 * n₀ + 18 ≤ N → LeanLab.SchnirelmannConstant.AtMostPrimes 6 N :=
  large_even_of h2 h91 hG hypBHigh

end LeanLab.Ramare1995.HypB
