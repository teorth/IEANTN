/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import LeanLab.SchnirelmannConstant.Defs

/-!
Ramaré 1995, Section 9, pages 700 to 704: the large range of Theorem 1 from Theorem 2 as printed,
Theorem 9.1 and even Goldbach to `2 · 10^10`.
-/

open Finset Real
open scoped Classical

namespace LeanLab.Ramare1995.Section9
open LeanLab LeanLab.SchnirelmannConstant

/-! ### Theorem 2, page 646 -/

/-- **Theorem 2**, page 646, as printed: for real `X ≥ exp 67`, at least `X/5` integers `N` in
`]X, 2X]` are sums of two primes, odd `N` included. -/
def Theorem2 : Prop :=
  ∀ X : ℝ, exp 67 ≤ X → X / 5 ≤ (#{N ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊ | IsGoldbachSum N} : ℝ)

/-! ### Theorem 9.1, page 701 -/

/-- `A(n)`, the number of elements of `A` in `[1, n]`. -/
noncomputable def cnt (A : Set ℕ) (n : ℕ) : ℕ := #{a ∈ Icc 1 n | a ∈ A}

/-- `m` is a sum of at most `H` elements of `A`. -/
def SumOfAtMost (A : Set ℕ) (H m : ℕ) : Prop :=
  ∃ l : List ℕ, l.length ≤ H ∧ (∀ a ∈ l, a ∈ A) ∧ l.sum = m

/-- **Theorem 9.1**, page 701, an effective form of Ostmann's theorem due to Deshouillers.
`A` contains 0; real `σ`, integers `H, K, n₀` with
(a) `A(n) ≥ σ n + K(K+1)/2 · (H − 1)` for `n ≥ n₀`,
(b) `{0, …, K} ⊆ A` and `{n₀, …, n₀ + K} ⊆ A`,
(c) `(K + 1) H σ ≥ K + H`.
Then every integer `≥ H n₀` is a sum of at most `H` elements of `A`.
Here `1 ≤ H` is added: for `H = 0` the printed statement is false, take `A = {0}`, `K = n₀ = 0`,
`σ = 0` and `m = 1`. It is proved in `Theorem91.lean`. -/
def Theorem91 : Prop :=
  ∀ (A : Set ℕ) (σ : ℝ) (H K n₀ : ℕ), 1 ≤ H → 0 ∈ A →
    (∀ n, n₀ ≤ n → σ * n + (K * (K + 1) / 2 : ℝ) * ((H : ℝ) - 1) ≤ cnt A n) →
    (∀ i ≤ K, i ∈ A) → (∀ i ≤ K, n₀ + i ∈ A) →
    ((K : ℝ) + H ≤ (K + 1) * H * σ) →
    ∀ m, H * n₀ ≤ m → SumOfAtMost A H m

/-! ### Section 9: the sequence `𝒜` and hypothesis (a) -/

/-- Section 9: `𝒜` is the set of `(g − 6)/2` with `g` a sum of two odd primes. For even
`g ≥ 6` a sum of two primes uses odd primes only, see `oddPrimes_of`, so `a ∈ 𝒜` iff
`2a + 6` is a sum of two primes. -/
def 𝒜 : Set ℕ := {a | IsGoldbachSum (2 * a + 6)}

/-- An even `g ≥ 6` that is a sum of two primes is a sum of two odd primes. -/
theorem oddPrimes_of {g : ℕ} (hg : Even g) (h6 : 6 ≤ g) (h : IsGoldbachSum g) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p + q = g := by
  obtain ⟨p, q, hp, hq, rfl⟩ := h
  refine ⟨p, q, hp, hq, ?_, ?_, rfl⟩
  · rintro rfl
    have hev : Even q := by
      rcases hg with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
    have := (hq.even_iff).mp hev; omega
  · rintro rfl
    have hev : Even p := by
      rcases hg with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
    have := (hp.even_iff).mp hev; omega

/-- The paper takes `2 n₀ = 1.002 · 10^30`, page 703. Here `n₀ = 2.004 · 10^30`, which leaves room
for five dyadic blocks. -/
def n₀ : ℕ := 2004 * 10 ^ 27

lemma exp67_le : exp 67 ≤ 125250000000000000000000000000 := by
  have h := exp_one_lt_d9
  have e : exp 67 = exp 1 ^ 67 := by rw [← exp_nat_mul]; norm_num
  rw [e]
  calc exp 1 ^ 67 ≤ (2.7182818286 : ℝ) ^ 67 := pow_le_pow_left₀ (exp_pos 1).le h.le 67
    _ ≤ 125250000000000000000000000000 := by norm_num

/-- Few primes in `]m, 2m]`: at most `0.0207 m` of them once `m ≥ exp 67`. Their product divides
the central binomial coefficient, which is at most `4^m`. -/
lemma few_primes (m : ℕ) (hm : exp 67 ≤ (m : ℝ)) :
    (#{p ∈ Ioc m (2 * m) | p.Prime} : ℝ) ≤ 207 / 10000 * m := by
  set P := {p ∈ Ioc m (2 * m) | p.Prime} with hP
  have hdvd : (∏ p ∈ P, p) ∣ Nat.centralBinom m := by
    refine Finset.prod_primes_dvd _ (fun p hp => ?_) (fun p hp => ?_)
    · exact (mem_filter.mp hp).2.prime
    · obtain ⟨h1, h2⟩ := mem_filter.mp hp
      rw [mem_Ioc] at h1
      rw [Nat.centralBinom_eq_two_mul_choose]
      exact h2.dvd_choose h1.1 (by omega) h1.2
  have hle : (∏ p ∈ P, p) ≤ 4 ^ m :=
    (Nat.le_of_dvd (Nat.centralBinom_pos m) hdvd).trans (Nat.centralBinom_le_four_pow m)
  have hpow : m ^ #P ≤ ∏ p ∈ P, p :=
    Finset.pow_card_le_prod _ _ _ fun p hp => (mem_Ioc.mp (mem_filter.mp hp).1).1.le
  have h1 : exp 67 ^ #P ≤ (4 : ℝ) ^ m := by
    refine (pow_le_pow_left₀ (exp_pos _).le hm _).trans ?_
    exact_mod_cast hpow.trans hle
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_pow, Real.log_exp] at h2
  have h4 : Real.log 4 ≤ 1.3863 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast; linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [mul_le_mul_of_nonneg_left h4 hm0]

/-- An odd sum of two primes is `2` more than a prime. -/
lemma prime_sub_two {N : ℕ} (hN : ¬ Even N) (h : IsGoldbachSum N) : (N - 2).Prime ∧ 2 ≤ N := by
  obtain ⟨p, q, hp, hq, rfl⟩ := h
  rcases hp.eq_two_or_odd' with rfl | h1
  · exact ⟨by simpa using hq, by omega⟩
  · rcases hq.eq_two_or_odd' with rfl | h2
    · exact ⟨by simpa using hp, by omega⟩
    · exact absurd (h1.add_odd h2) hN

/-- The counting function splits at `b / 2`. -/
lemma cnt_split (A : Set ℕ) (b : ℕ) :
    cnt A b = cnt A (b / 2) + #{a ∈ Ioc (b / 2) b | a ∈ A} := by
  unfold cnt
  rw [← card_union_of_disjoint]
  · congr 1
    ext a; simp only [mem_filter, mem_union, mem_Icc, mem_Ioc]
    by_cases ha : a ∈ A
    · simp only [ha, and_true]; omega
    · simp [ha]
  · rw [disjoint_left]; intro a h1 h2
    simp only [mem_filter, mem_Icc, mem_Ioc] at h1 h2; omega

/-- One dyadic block of page 704, from Theorem 2 at `X = b + 3`. The paper counts `(b + 3)/5 − 2`
elements of `𝒜` in `]b/2, b]`, which reads Theorem 2 as a count of even `N`. The printed count
also has the odd `N`, each `2` more than a prime, so `few_primes` is taken off. -/
lemma block (h2 : Theorem2) (b : ℕ) (hb : exp 67 ≤ (b : ℝ) + 3) :
    1793 / 10000 * ((b : ℝ) + 3) ≤ (#{a ∈ Ioc (b / 2) b | a ∈ 𝒜} : ℝ) + 5 := by
  have h := h2 ((b : ℝ) + 3) hb
  have f1 : ⌊(b : ℝ) + 3⌋₊ = b + 3 := by exact_mod_cast Nat.floor_natCast (b + 3)
  have f2 : ⌊2 * ((b : ℝ) + 3)⌋₊ = 2 * b + 6 := by
    have : 2 * ((b : ℝ) + 3) = ((2 * b + 6 : ℕ) : ℝ) := by push_cast; ring
    rw [this, Nat.floor_natCast]
  rw [f1, f2] at h
  have hfew := few_primes (b + 3) (by push_cast; exact hb)
  set S := {a ∈ Ioc (b / 2) b | a ∈ 𝒜}
  set P := {p ∈ Ioc (b + 3) (2 * (b + 3)) | p.Prime}
  have hsub : {N ∈ Ioc (b + 3) (2 * b + 6) | IsGoldbachSum N} ⊆
      (S.image (fun a => 2 * a + 6) ∪ Ioc (b + 3) (b + 6)) ∪
        (P ∪ Ioc (b + 1) (b + 3)).image (fun p => p + 2) := by
    intro N hN
    simp only [mem_filter, mem_Ioc] at hN
    obtain ⟨⟨h1, h2'⟩, hg⟩ := hN
    by_cases hev : Even N
    · obtain ⟨k, hk⟩ := hev
      apply mem_union_left
      rcases le_or_gt N (b + 6) with hle | hlt
      · exact mem_union_right _ (mem_Ioc.mpr ⟨h1, hle⟩)
      · apply mem_union_left
        refine mem_image.mpr ⟨k - 3, ?_, by omega⟩
        rw [mem_filter, mem_Ioc]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        show IsGoldbachSum (2 * (k - 3) + 6)
        rwa [show 2 * (k - 3) + 6 = N by omega]
    · obtain ⟨hp, h2N⟩ := prime_sub_two hev hg
      apply mem_union_right
      refine mem_image.mpr ⟨N - 2, ?_, by omega⟩
      rcases le_or_gt (N - 2) (b + 3) with hle | hlt
      · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega, hle⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlt, by omega⟩, hp⟩)
  have hc := card_le_card hsub
  have hu1 := card_union_le (S.image (fun a => 2 * a + 6) ∪ Ioc (b + 3) (b + 6))
    ((P ∪ Ioc (b + 1) (b + 3)).image (fun p => p + 2))
  have hu2 := card_union_le (S.image (fun a => 2 * a + 6)) (Ioc (b + 3) (b + 6))
  have hu3 := card_union_le P (Ioc (b + 1) (b + 3))
  have hi1 := card_image_le (s := S) (f := fun a => 2 * a + 6)
  have hi2 := card_image_le (s := P ∪ Ioc (b + 1) (b + 3)) (f := fun p => p + 2)
  have h3 : #(Ioc (b + 3) (b + 6)) = 3 := by simp
  have h4 : #(Ioc (b + 1) (b + 3)) = 2 := by simp
  have : (#{N ∈ Ioc (b + 3) (2 * b + 6) | IsGoldbachSum N} : ℝ) ≤ #S + #P + 5 := by
    exact_mod_cast (by omega : #{N ∈ Ioc (b + 3) (2 * b + 6) | IsGoldbachSum N} ≤ #S + #P + 5)
  push_cast at hfew
  linarith

/-- The bottom block, from even Goldbach up to `2 · 10^10`, Granville, van de Lune and
te Riele [2]. -/
lemma bottom (hG : EvenGoldbachUpTo (2 * 10 ^ 10)) (c : ℕ) (hc : 10 ^ 10 - 3 ≤ c) :
    10 ^ 10 - 3 ≤ cnt 𝒜 c := by
  unfold cnt
  have : Icc 1 (10 ^ 10 - 3) ⊆ {a ∈ Icc 1 c | a ∈ 𝒜} := by
    intro a ha
    simp only [mem_Icc] at ha
    rw [mem_filter, mem_Icc]
    exact ⟨⟨ha.1, by omega⟩, hG _ ⟨a + 3, by ring⟩ (by omega) (by omega)⟩
  have h := card_le_card this
  simpa using h

/-- One halving step: the count up to `b` from the count up to `b / 2`. -/
lemma halve (h2 : Theorem2) (b : ℕ) (hb : exp 67 ≤ (b : ℝ) + 3) :
    1793 / 10000 * (b : ℝ) + cnt 𝒜 (b / 2) ≤ cnt 𝒜 b + 5 := by
  have h := block h2 b hb
  have s : (cnt 𝒜 b : ℝ) = cnt 𝒜 (b / 2) + #{a ∈ Ioc (b / 2) b | a ∈ 𝒜} := by
    exact_mod_cast cnt_split 𝒜 b
  linarith

lemma half_ge (b : ℕ) : (b : ℝ) / 2 - 1 ≤ ((b / 2 : ℕ) : ℝ) := by
  have : b ≤ 2 * (b / 2) + 1 := by omega
  have : (b : ℝ) ≤ 2 * ((b / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
  linarith

/-- **Hypothesis (a) of Theorem 9.1 for `𝒜`, page 704**, with `σ = 347/1000`, `K = 48`, `H = 3`:
for `n ≥ n₀`, `𝒜(n) ≥ 347n/1000 + 2352`. From Theorem 2 on five dyadic blocks and the bottom block
`[1, n/32]` from even Goldbach to `2 · 10^10`. The paper has `σ = 7/20`, `K = 39` and three blocks.
It also writes `A(Y/8) ≥ A(10^12 − 3) = 10^12 − 3` citing [2]; [2] reaches `2 · 10^10` by its own use
on the same page, which gives `10^10 − 3`, and that is enough. -/
theorem hypA (h2 : Theorem2) (hG : EvenGoldbachUpTo (2 * 10 ^ 10)) (n : ℕ) (hn : n₀ ≤ n) :
    (347 / 1000 : ℝ) * n + (48 * (48 + 1) / 2 : ℝ) * ((3 : ℝ) - 1) ≤ cnt 𝒜 n := by
  have hE := exp67_le
  have hn' : (125250000000000000000000000000 : ℕ) ≤ n / 2 / 2 / 2 / 2 := by
    simp only [n₀] at hn; omega
  have hb : ∀ b : ℕ, n / 2 / 2 / 2 / 2 ≤ b → exp 67 ≤ (b : ℝ) + 3 := by
    intro b hb
    have : ((125250000000000000000000000000 : ℕ) : ℝ) ≤ b := by exact_mod_cast hn'.trans hb
    push_cast at this; linarith
  have b0 := halve h2 n (hb _ (by omega))
  have b1 := halve h2 (n / 2) (hb _ (by omega))
  have b2 := halve h2 (n / 2 / 2) (hb _ (by omega))
  have b3 := halve h2 (n / 2 / 2 / 2) (hb _ (by omega))
  have b4 := halve h2 (n / 2 / 2 / 2 / 2) (hb _ le_rfl)
  have q1 := half_ge n
  have q2 := half_ge (n / 2)
  have q3 := half_ge (n / 2 / 2)
  have q4 := half_ge (n / 2 / 2 / 2)
  have bot := bottom hG (n / 2 / 2 / 2 / 2 / 2) (by omega)
  have bot' : 9999999997 ≤ cnt 𝒜 (n / 2 / 2 / 2 / 2 / 2) := by simpa using bot
  have rb : (9999999997 : ℝ) ≤ cnt 𝒜 (n / 2 / 2 / 2 / 2 / 2) := by exact_mod_cast bot'
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- Hypothesis (b) for `𝒜`, first half: `{0, …, 48} ⊆ 𝒜`, from even Goldbach to 102. -/
theorem hypB_low (hG : EvenGoldbachUpTo (2 * 10 ^ 10)) : ∀ i ≤ 48, i ∈ 𝒜 := by
  intro i hi
  exact hG _ ⟨i + 3, by ring⟩ (by omega) (by omega)

/-- Hypothesis (b) for `𝒜`, second half, `{n₀, …, n₀ + 48} ⊆ 𝒜`: the even numbers from
`2n₀ + 6` to `2n₀ + 102` are sums of two primes. Page 704, for its own `n₀` and `K`: "a direct
computation shows that the assumption (b) holds". Proved in `HypB.lean`. -/
def HypBHigh : Prop := ∀ i ≤ 48, IsGoldbachSum (2 * (n₀ + i) + 6)

/-- Hypothesis (c): `(K + 1) H σ ≥ K + H` with `K = 48`, `H = 3`, `σ = 347/1000`. -/
theorem hypC : ((48 : ℕ) : ℝ) + (3 : ℕ) ≤ ((48 : ℕ) + 1) * (3 : ℕ) * (347 / 1000 : ℝ) := by norm_num

/-- Sums of elements of `𝒜` give sums of primes. -/
lemma atMost_of_list (l : List ℕ) (hl : ∀ a ∈ l, a ∈ 𝒜) :
    AtMostPrimes (2 * l.length) (2 * l.sum + 6 * l.length) := by
  induction l with
  | nil => simpa using AtMostPrimes.zero
  | cons a t ih =>
    have ha : IsGoldbachSum (2 * a + 6) := hl a (by simp)
    have ht := ih (fun x hx => hl x (by simp [hx]))
    have := (AtMostPrimes.of_goldbach ha).add ht
    simp only [List.length_cons, List.sum_cons]
    convert this using 1 <;> ring

lemma six_mul (j : ℕ) : AtMostPrimes (2 * j) (6 * j) := by
  induction j with
  | zero => simpa using AtMostPrimes.zero
  | succ j ih =>
    have h6 : AtMostPrimes 2 6 :=
      AtMostPrimes.of_goldbach ⟨3, 3, Nat.prime_three, Nat.prime_three, rfl⟩
    have := h6.add ih
    convert this using 1 <;> ring

/-- **Section 9, page 704: the large range of Theorem 1.** From Theorem 2, Theorem 9.1, even
Goldbach up to `2 · 10^10` and hypothesis (b), every even `N ≥ 6 n₀ + 18`, about `1.2 · 10^31`, is a
sum of at most 6 primes. -/
theorem large_even_of (h2 : Theorem2) (h91 : Theorem91) (hG : EvenGoldbachUpTo (2 * 10 ^ 10))
    (hB : HypBHigh) : ∀ N : ℕ, Even N → 6 * n₀ + 18 ≤ N → AtMostPrimes 6 N := by
  intro N hN hle
  obtain ⟨k, hk⟩ := hN
  have h0 : (0 : ℕ) ∈ 𝒜 := ⟨3, 3, Nat.prime_three, Nat.prime_three, rfl⟩
  obtain ⟨l, hl, hA, hs⟩ := h91 𝒜 (347 / 1000) 3 48 n₀ (by norm_num) h0
    (fun n hn => hypA h2 hG n hn) (hypB_low hG) hB hypC (k - 9) (by omega)
  have h1 := atMost_of_list l hA
  have h2' := six_mul (3 - l.length)
  have := h1.add h2'
  rw [hs] at this
  have e : 2 * (k - 9) + 6 * l.length + 6 * (3 - l.length) = N := by
    have : l.length + (3 - l.length) = 3 := by omega
    omega
  rw [e] at this
  exact this.mono (by omega)

end LeanLab.Ramare1995.Section9
