module

public import LeanLab.AlmostPrimes.DudekOdd2017

/-!
# Dudek 2017, the odd case from the class bound `0.13` at modulus `12`, run 20261205T1625Z-lean

AI wrote the Lean code. KNOWN mathematics, Dudek 2017 Theorem 1, arXiv 1410.7459. Binary Goldbach
is open.

`U1504DudekOdd12` and `DudekOdd2017` need the class constant `0.21`: the small primes `5 ≤ r ≤ 17`
cost `0.0977` at modulus `12r²`, but every prime `r ≥ 19` was bounded at modulus `r²` by
`U1445DudekOdd.bad_sum_ge19`, which costs `0.11`, four times the weight of modulus `12r²`, and the
tail `Σ N/n²` beyond `Q = 80⌈log N⌉` alone costs `1/80`.

This module keeps every bad prime `p ≡ a mod 12` in one class mod `12r²` throughout:

* `card_le_sumD`: no representation forces `π(N; 12, a) ≤ Σ_r #D N a r` over the primes
  `5 ≤ r ≤ √N`, since `r² ∣ N - p` and `0 < N - p ≤ N`.
* the primes `5 ≤ r ≤ 2047` in twelve groups, each by the PROVED `brun_titchmarsh_ap_pow` through
  `U1504DudekOdd12.group12_le` with its own level `θ`, constants `C` summing to `0.119485`;
* `grpQ`: the primes `2047 < r ≤ Q`, nonempty only for `log N > 25`, at most `0.0022 N / log N`;
* `tail12`: the primes `Q < r ≤ √N` by the trivial count `N/12r² + 1` in one class mod `12r²`,
  at most `N/960 + √N`, so `0.00175 N / log N`.

The total `bad12_le` is `0.124 N / log N`, below the cited `0.13`, so `dudek_odd_from_ap12_013` needs
only `DudekOdd2017.AP12LowerFrom 0.13 (10^9)`. Below `10^9` it uses the PROVED finite chain
`U1497DudekAll.sqf_upTo_1e9_split`.
-/

@[expose] public section


open Finset Real

noncomputable section

namespace LeanLab.AlmostPrimes.DudekOdd12Rebuilt

open LeanLab.AlmostPrimes.DudekLarge LeanLab.AlmostPrimes.DudekFrom4e18
open LeanLab.AlmostPrimes.DudekGroups LeanLab.AlmostPrimes.DudekFrom1e9
open LeanLab.AlmostPrimes.U1445DudekOdd LeanLab.AlmostPrimes.U1504DudekOdd12
open LeanLab.AlmostPrimes.U1437DudekFast LeanLab.Verifications.U1437Fast

/-- A sum over a union is at most the two sums, for a nonnegative summand. -/
lemma sum_union_le_aux {s t : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have : 0 ≤ ∑ x ∈ s ∩ t, f x := sum_nonneg (fun x _ => hf x)
  linarith

/-- PROVED. `n L² ≤ c e^{a L}` for `L ≥ L₀`, from a base `E₀ ≤ e^{a L₀}`; the proof of
`DudekFrom1e9.cnt_le'` with the base `20.7` replaced by `L₀`. -/
lemma cnt_le_base (n : ℕ) {a c L L₀ E₀ : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hL : L₀ ≤ L)
    (hE : E₀ ≤ exp (a * L₀)) (hE0 : 0 ≤ E₀)
    (h0 : (n : ℝ) * L₀ ^ 2 ≤ c * E₀) (h1 : 2 * (n : ℝ) * L₀ ≤ c * E₀ * a)
    (h2 : (n : ℝ) ≤ c * E₀ * a ^ 2 / 2) :
    (n : ℝ) * L ^ 2 ≤ c * exp (a * L) := by
  set s := L - L₀ with hs
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have hq := Real.quadratic_le_exp_of_nonneg (x := a * s) (by positivity)
  have hexp : E₀ * (1 + a * s + (a * s) ^ 2 / 2) ≤ exp (a * L) := by
    have he : exp (a * L) = exp (a * L₀) * exp (a * s) := by rw [← Real.exp_add, hs]; ring_nf
    rw [he]
    exact mul_le_mul hE hq (by positivity) (exp_pos _).le
  have hLs : L = L₀ + s := by rw [hs]; ring
  have hcE : 0 ≤ c * E₀ := by positivity
  calc (n : ℝ) * L ^ 2 = n * L₀ ^ 2 + 2 * n * L₀ * s + n * s ^ 2 := by rw [hLs]; ring
    _ ≤ c * E₀ + c * E₀ * a * s + c * E₀ * a ^ 2 / 2 * s ^ 2 := by
        have := mul_le_mul_of_nonneg_right h1 hs0
        have := mul_le_mul_of_nonneg_right h2 (sq_nonneg s)
        linarith
    _ = c * (E₀ * (1 + a * s + (a * s) ^ 2 / 2)) := by ring
    _ ≤ c * exp (a * L) := mul_le_mul_of_nonneg_left hexp hc

/-- PROVED. **Trivial count.** For a prime `r ≥ 5` the set `D N a r` lies in one class mod
`12r²` inside `[1, N]`, so it has at most `N/12r² + 1` elements: `p ↦ p / 12r²` is injective on it. -/
theorem D_card_triv {N a r : ℕ} (hr : r.Prime) (h5 : 5 ≤ r) :
    ((D N a r).card : ℝ) ≤ (N : ℝ) / (12 * (r : ℝ) ^ 2) + 1 := by
  rcases (D N a r).eq_empty_or_nonempty with h | ⟨p₀, hp₀⟩
  · rw [h, card_empty, Nat.cast_zero]; positivity
  have hsub := D_sub hr h5 p₀ hp₀
  have hm0 : 0 < 12 * r ^ 2 := by positivity
  have hcard : (D N a r).card ≤ N / (12 * r ^ 2) + 1 := by
    calc (D N a r).card
        ≤ ((Icc 1 N).filter (fun p => p.Prime ∧ p % (12 * r ^ 2) = p₀ % (12 * r ^ 2))).card :=
          card_le_card hsub
      _ ≤ (range (N / (12 * r ^ 2) + 1)).card := by
          apply card_le_card_of_injOn (fun p => p / (12 * r ^ 2))
          · intro p hp
            rw [mem_coe, mem_filter, mem_Icc] at hp
            rw [mem_coe, mem_range]
            show p / (12 * r ^ 2) < N / (12 * r ^ 2) + 1
            have := Nat.div_le_div_right (c := 12 * r ^ 2) hp.1.2
            omega
          · intro p hp q hq hpq
            rw [mem_coe, mem_filter] at hp hq
            have e1 := Nat.div_add_mod p (12 * r ^ 2)
            have e2 := Nat.div_add_mod q (12 * r ^ 2)
            have hmod : p % (12 * r ^ 2) = q % (12 * r ^ 2) := by rw [hp.2.2, hq.2.2]
            have hdiv : p / (12 * r ^ 2) = q / (12 * r ^ 2) := hpq
            rw [← e1, ← e2, hmod, hdiv]
      _ = N / (12 * r ^ 2) + 1 := card_range _
  have hc : ((D N a r).card : ℝ) ≤ ((N / (12 * r ^ 2) : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
  have hd : ((N / (12 * r ^ 2) : ℕ) : ℝ) ≤ (N : ℝ) / ((12 * r ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
  push_cast at hd
  linarith

/-- PROVED. **Counting step, modulus `12r²` throughout.** For a class `a` as in
`exists_class12`, if no prime `p < N` has `N - p` square-free, every prime `p ≤ N` with
`p ≡ a mod 12` has `r² ∣ N - p` for a prime `5 ≤ r ≤ √N`, since `N - p` is `2 mod 4`, prime to
`3` and positive. -/
theorem card_le_sumD {N a : ℕ}
    (ha : ∀ p, p ≤ N → p % 12 = a % 12 → (N - p) % 4 = 2 ∧ (N - p) % 3 ≠ 0)
    (hno : ¬ ∃ p, p.Prime ∧ p < N ∧ Squarefree (N - p)) :
    ((primesAP N 12 a).card : ℝ) ≤
      ∑ r ∈ (Icc 5 (Nat.sqrt N)).filter Nat.Prime, ((D N a r).card : ℝ) := by
  have hsub : primesAP N 12 a ⊆
      ((Icc 5 (Nat.sqrt N)).filter Nat.Prime).biUnion (fun r => D N a r) := by
    intro p hp
    rw [primesAP, mem_filter, mem_Icc] at hp
    obtain ⟨⟨hp1, hpN⟩, hp, h12⟩ := hp
    obtain ⟨h4, h3⟩ := ha p hpN h12
    have hpN' : p < N := by omega
    have hm : ¬ Squarefree (N - p) := fun hsq => hno ⟨p, hp, hpN', hsq⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hm
    push Not at hm
    obtain ⟨r, hr, hrr⟩ := hm
    have hr2 : r ≠ 2 := by
      rintro rfl
      obtain ⟨m, hm⟩ := hrr
      omega
    have hr3 : r ≠ 3 := by
      rintro rfl
      obtain ⟨m, hm⟩ := hrr
      omega
    have hr5 : 5 ≤ r := by
      have := hr.two_le
      by_contra hc
      have : r = 4 := by omega
      subst this; norm_num at hr
    have hpos : 0 < N - p := by omega
    have hrle : r * r ≤ N - p := Nat.le_of_dvd hpos hrr
    have hrs : r ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    rw [mem_biUnion]
    refine ⟨r, by rw [mem_filter, mem_Icc]; exact ⟨⟨hr5, hrs⟩, hr⟩, ?_⟩
    rw [D, mem_filter, mem_Icc]
    exact ⟨⟨hp1, hpN⟩, hp, h12, by rw [sq]; exact hrr⟩
  have := (card_le_card hsub).trans card_biUnion_le
  exact_mod_cast this

set_option exponentiation.threshold 1000 in
set_option maxHeartbeats 4000000 in
/-- PROVED. **the prime 5**, from `10^9`. Brun-Titchmarsh `group12_le` at modulus `12r²`,
`b = 300`, `log b ≤ 5.7052`, level `θ = 398/1000`, factor `F = 1.0939`, `k = 1.3805`, weight
`w = 0.0125`, and the count term `count_term` with `n = 1`, `c = 0.001679208`. Constant
`F w k / θ + c / 20.7 ≤ 0.04751`. -/
theorem grp_5 (N a : ℕ) (hN : (10 ^ 9 : ℝ) ≤ N) :
    (∑ r ∈ ({5} : Finset ℕ), ((D N a r).card : ℝ)) * Real.log N ≤ 0.04751 * N := by
  have hNpos : (0 : ℝ) < N := by linarith
  set L := Real.log N with hLdef
  have hL : 20.7 ≤ L := log_ge_207 hN
  have hLpos : 0 < L := by linarith
  have hN9' : ((1000000000 : ℕ) : ℝ) ≤ N := by push_cast; linarith
  have hN9 : 1000000000 ≤ N := by exact_mod_cast hN9'
  have lb1 : Real.log 300 ≤ 5.7052 := by
    have := log_le_pow2 300 (by norm_num) 13 107 (by norm_num) (by norm_num)
    linarith [show (107 : ℝ) / 13 * 0.6931471808 ≤ 5.7052 by norm_num]
  have G1 := group12_le (N := N) (a := a) hL ({5} : Finset ℕ) (b := 300) (lb := 5.7052)
    (θ := 398/1000) (F := 1.0939) (k := 1.3805) (w := 0.0125)
    (by intro r hr; simp only [mem_singleton] at hr
        subst hr;
          exact ⟨by norm_num, by norm_num, by norm_num; omega, by norm_num⟩)
    lb1 (by norm_num) (by norm_num) (by norm_num)
    (fun lam hlam => by
      have e1 := exp_neg_le2 14 (x := lam) (y₀ := (20.7 - 5.7052)) (by norm_num) hlam
      have e2 := exp_neg_le2 3 (x := (1 - 2 * (398/1000 : ℝ)) * lam)
        (y₀ := (1 - 2 * (398/1000 : ℝ)) * (20.7 - 5.7052)) (by norm_num) (by nlinarith)
      have : 1 + 2 * (1 / ((2.7182818283 : ℝ) ^ 14 * (1 + ((20.7 - 5.7052) - (14 : ℕ)) +
          ((20.7 - 5.7052) - (14 : ℕ)) ^ 2 / 2))) +
        2 * (1 / ((2.7182818283 : ℝ) ^ 3 * (1 + ((1 - 2 * (398/1000 : ℝ)) * (20.7 - 5.7052) - (3 : ℕ)) +
          ((1 - 2 * (398/1000 : ℝ)) * (20.7 - 5.7052) - (3 : ℕ)) ^ 2 / 2))) ≤ 1.0939 := by norm_num
      linarith)
    (by norm_num) (by norm_num) (by norm_num [Finset.sum_insert, Finset.sum_singleton])
  have C1 := count_term hNpos hLdef hL ({5} : Finset ℕ) 1 (by decide)
    (cnt_le' 1 (a := 1 - 398/1000) (c := 0.001679208) (E₀ := 255174) (by norm_num) (by norm_num) hL
      (le_trans (by norm_num) (exp_ge_q 12 (y := (1 - 398/1000) * 20.7) (by norm_num)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have G1' := mul_le_mul_of_nonneg_right G1 hLpos.le
  rw [add_mul, div_mul_cancel₀ _ hLpos.ne'] at G1'
  have hk : 1 / (398/1000 : ℝ) * (N : ℝ) * 1.0939 * 0.0125 * 1.3805 ≤ (0.04751 - 0.001679208 / 20.7) * N := by
    have : 1 / (398/1000 : ℝ) * 1.0939 * 0.0125 * 1.3805 ≤ 0.04751 - 0.001679208 / 20.7 := by norm_num
    nlinarith
  linarith

set_option exponentiation.threshold 1000 in
set_option maxHeartbeats 4000000 in
/-- PROVED. **the prime 7**, from `10^9`. Brun-Titchmarsh `group12_le` at modulus `12r²`,
`b = 588`, `log b ≤ 6.377`, level `θ = 395/1000`, factor `F = 1.0988`, `k = 1.4453`, weight
`w = 0.005952381`, and the count term `count_term` with `n = 1`, `c = 0.001585485`. Constant
`F w k / θ + c / 20.7 ≤ 0.024009`. -/
theorem grp_7 (N a : ℕ) (hN : (10 ^ 9 : ℝ) ≤ N) :
    (∑ r ∈ ({7} : Finset ℕ), ((D N a r).card : ℝ)) * Real.log N ≤ 0.024009 * N := by
  have hNpos : (0 : ℝ) < N := by linarith
  set L := Real.log N with hLdef
  have hL : 20.7 ≤ L := log_ge_207 hN
  have hLpos : 0 < L := by linarith
  have hN9' : ((1000000000 : ℕ) : ℝ) ≤ N := by push_cast; linarith
  have hN9 : 1000000000 ≤ N := by exact_mod_cast hN9'
  have lb1 : Real.log 588 ≤ 6.377 := by
    have := log_le_pow2 588 (by norm_num) 5 46 (by norm_num) (by norm_num)
    linarith [show (46 : ℝ) / 5 * 0.6931471808 ≤ 6.377 by norm_num]
  have G1 := group12_le (N := N) (a := a) hL ({7} : Finset ℕ) (b := 588) (lb := 6.377)
    (θ := 395/1000) (F := 1.0988) (k := 1.4453) (w := 0.005952381)
    (by intro r hr; simp only [mem_singleton] at hr
        subst hr;
          exact ⟨by norm_num, by norm_num, by norm_num; omega, by norm_num⟩)
    lb1 (by norm_num) (by norm_num) (by norm_num)
    (fun lam hlam => by
      have e1 := exp_neg_le2 14 (x := lam) (y₀ := (20.7 - 6.377)) (by norm_num) hlam
      have e2 := exp_neg_le2 3 (x := (1 - 2 * (395/1000 : ℝ)) * lam)
        (y₀ := (1 - 2 * (395/1000 : ℝ)) * (20.7 - 6.377)) (by norm_num) (by nlinarith)
      have : 1 + 2 * (1 / ((2.7182818283 : ℝ) ^ 14 * (1 + ((20.7 - 6.377) - (14 : ℕ)) +
          ((20.7 - 6.377) - (14 : ℕ)) ^ 2 / 2))) +
        2 * (1 / ((2.7182818283 : ℝ) ^ 3 * (1 + ((1 - 2 * (395/1000 : ℝ)) * (20.7 - 6.377) - (3 : ℕ)) +
          ((1 - 2 * (395/1000 : ℝ)) * (20.7 - 6.377) - (3 : ℕ)) ^ 2 / 2))) ≤ 1.0988 := by norm_num
      linarith)
    (by norm_num) (by norm_num) (by norm_num [Finset.sum_insert, Finset.sum_singleton])
  have C1 := count_term hNpos hLdef hL ({7} : Finset ℕ) 1 (by decide)
    (cnt_le' 1 (a := 1 - 395/1000) (c := 0.001585485) (E₀ := 270258) (by norm_num) (by norm_num) hL
      (le_trans (by norm_num) (exp_ge_q 12 (y := (1 - 395/1000) * 20.7) (by norm_num)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have G1' := mul_le_mul_of_nonneg_right G1 hLpos.le
  rw [add_mul, div_mul_cancel₀ _ hLpos.ne'] at G1'
  have hk : 1 / (395/1000 : ℝ) * (N : ℝ) * 1.0988 * 0.005952381 * 1.4453 ≤ (0.024009 - 0.001585485 / 20.7) * N := by
    have : 1 / (395/1000 : ℝ) * 1.0988 * 0.005952381 * 1.4453 ≤ 0.024009 - 0.001585485 / 20.7 := by norm_num
    nlinarith
  linarith

set_option exponentiation.threshold 1000 in
set_option maxHeartbeats 4000000 in
/-- PROVED. **the prime 11**, from `10^9`. Brun-Titchmarsh `group12_le` at modulus `12r²`,
`b = 1452`, `log b ≤ 7.29`, level `θ = 388/1000`, factor `F = 1.0992`, `k = 1.5437`, weight
`w = 0.002272728`, and the count term `count_term` with `n = 1`, `c = 0.001391672`. Constant
`F w k / θ + c / 20.7 ≤ 0.010007`. -/
theorem grp_11 (N a : ℕ) (hN : (10 ^ 9 : ℝ) ≤ N) :
    (∑ r ∈ ({11} : Finset ℕ), ((D N a r).card : ℝ)) * Real.log N ≤ 0.010007 * N := by
  have hNpos : (0 : ℝ) < N := by linarith
  set L := Real.log N with hLdef
  have hL : 20.7 ≤ L := log_ge_207 hN
  have hLpos : 0 < L := by linarith
  have hN9' : ((1000000000 : ℕ) : ℝ) ≤ N := by push_cast; linarith
  have hN9 : 1000000000 ≤ N := by exact_mod_cast hN9'
  have lb1 : Real.log 1452 ≤ 7.29 := by
    have := log_le_pow2 1452 (by norm_num) 29 305 (by norm_num) (by norm_num)
    linarith [show (305 : ℝ) / 29 * 0.6931471808 ≤ 7.29 by norm_num]
  have G1 := group12_le (N := N) (a := a) hL ({11} : Finset ℕ) (b := 1452) (lb := 7.29)
    (θ := 388/1000) (F := 1.0992) (k := 1.5437) (w := 0.002272728)
    (by intro r hr; simp only [mem_singleton] at hr
        subst hr;
          exact ⟨by norm_num, by norm_num, by norm_num; omega, by norm_num⟩)
    lb1 (by norm_num) (by norm_num) (by norm_num)
    (fun lam hlam => by
      have e1 := exp_neg_le2 13 (x := lam) (y₀ := (20.7 - 7.29)) (by norm_num) hlam
      have e2 := exp_neg_le2 3 (x := (1 - 2 * (388/1000 : ℝ)) * lam)
        (y₀ := (1 - 2 * (388/1000 : ℝ)) * (20.7 - 7.29)) (by norm_num) (by nlinarith)
      have : 1 + 2 * (1 / ((2.7182818283 : ℝ) ^ 13 * (1 + ((20.7 - 7.29) - (13 : ℕ)) +
          ((20.7 - 7.29) - (13 : ℕ)) ^ 2 / 2))) +
        2 * (1 / ((2.7182818283 : ℝ) ^ 3 * (1 + ((1 - 2 * (388/1000 : ℝ)) * (20.7 - 7.29) - (3 : ℕ)) +
          ((1 - 2 * (388/1000 : ℝ)) * (20.7 - 7.29) - (3 : ℕ)) ^ 2 / 2))) ≤ 1.0992 := by norm_num
      linarith)
    (by norm_num) (by norm_num) (by norm_num [Finset.sum_insert, Finset.sum_singleton])
  have C1 := count_term hNpos hLdef hL ({11} : Finset ℕ) 1 (by decide)
    (cnt_le' 1 (a := 1 - 388/1000) (c := 0.001391672) (E₀ := 307896) (by norm_num) (by norm_num) hL
      (le_trans (by norm_num) (exp_ge_q 12 (y := (1 - 388/1000) * 20.7) (by norm_num)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have G1' := mul_le_mul_of_nonneg_right G1 hLpos.le
  rw [add_mul, div_mul_cancel₀ _ hLpos.ne'] at G1'
  have hk : 1 / (388/1000 : ℝ) * (N : ℝ) * 1.0992 * 0.002272728 * 1.5437 ≤ (0.010007 - 0.001391672 / 20.7) * N := by
    have : 1 / (388/1000 : ℝ) * 1.0992 * 0.002272728 * 1.5437 ≤ 0.010007 - 0.001391672 / 20.7 := by norm_num
    nlinarith
  linarith

set_option exponentiation.threshold 1000 in
set_option maxHeartbeats 4000000 in
/-- PROVED. **the prime 13**, from `10^9`. Brun-Titchmarsh `group12_le` at modulus `12r²`,
`b = 2028`, `log b ≤ 7.6247`, level `θ = 385/1000`, factor `F = 1.0989`, `k = 1.5832`, weight
`w = 0.001602565`, and the count term `count_term` with `n = 1`, `c = 0.001318139`. Constant
`F w k / θ + c / 20.7 ≤ 0.007306`. -/
theorem grp_13 (N a : ℕ) (hN : (10 ^ 9 : ℝ) ≤ N) :
    (∑ r ∈ ({13} : Finset ℕ), ((D N a r).card : ℝ)) * Real.log N ≤ 0.007306 * N := by
  have hNpos : (0 : ℝ) < N := by linarith
  set L := Real.log N with hLdef
  have hL : 20.7 ≤ L := log_ge_207 hN
  have hLpos : 0 < L := by linarith
  have hN9' : ((1000000000 : ℕ) : ℝ) ≤ N := by push_cast; linarith
  have hN9 : 1000000000 ≤ N := by exact_mod_cast hN9'
  have lb1 : Real.log 2028 ≤ 7.6247 := by
    have := log_le_pow2 2028 (by norm_num) 1 11 (by norm_num) (by norm_num)
    linarith [show (11 : ℝ) / 1 * 0.6931471808 ≤ 7.6247 by norm_num]
  have G1 := group12_le (N := N) (a := a) hL ({13} : Finset ℕ) (b := 2028) (lb := 7.6247)
    (θ := 385/1000) (F := 1.0989) (k := 1.5832) (w := 0.001602565)
    (by intro r hr; simp only [mem_singleton] at hr
        subst hr;
          exact ⟨by norm_num, by norm_num, by norm_num; omega, by norm_num⟩)
    lb1 (by norm_num) (by norm_num) (by norm_num)
    (fun lam hlam => by
      have e1 := exp_neg_le2 13 (x := lam) (y₀ := (20.7 - 7.6247)) (by norm_num) hlam
      have e2 := exp_neg_le2 3 (x := (1 - 2 * (385/1000 : ℝ)) * lam)
        (y₀ := (1 - 2 * (385/1000 : ℝ)) * (20.7 - 7.6247)) (by norm_num) (by nlinarith)
      have : 1 + 2 * (1 / ((2.7182818283 : ℝ) ^ 13 * (1 + ((20.7 - 7.6247) - (13 : ℕ)) +
          ((20.7 - 7.6247) - (13 : ℕ)) ^ 2 / 2))) +
        2 * (1 / ((2.7182818283 : ℝ) ^ 3 * (1 + ((1 - 2 * (385/1000 : ℝ)) * (20.7 - 7.6247) - (3 : ℕ)) +
          ((1 - 2 * (385/1000 : ℝ)) * (20.7 - 7.6247) - (3 : ℕ)) ^ 2 / 2))) ≤ 1.0989 := by norm_num
      linarith)
    (by norm_num) (by norm_num) (by norm_num [Finset.sum_insert, Finset.sum_singleton])
  have C1 := count_term hNpos hLdef hL ({13} : Finset ℕ) 1 (by decide)
    (cnt_le' 1 (a := 1 - 385/1000) (c := 0.001318139) (E₀ := 325072) (by norm_num) (by norm_num) hL
      (le_trans (by norm_num) (exp_ge_q 12 (y := (1 - 385/1000) * 20.7) (by norm_num)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have G1' := mul_le_mul_of_nonneg_right G1 hLpos.le
  rw [add_mul, div_mul_cancel₀ _ hLpos.ne'] at G1'
  have hk : 1 / (385/1000 : ℝ) * (N : ℝ) * 1.0989 * 0.001602565 * 1.5832 ≤ (0.007306 - 0.001318139 / 20.7) * N := by
    have : 1 / (385/1000 : ℝ) * 1.0989 * 0.001602565 * 1.5832 ≤ 0.007306 - 0.001318139 / 20.7 := by norm_num
    nlinarith
  linarith

set_option exponentiation.threshold 1000 in
set_option maxHeartbeats 4000000 in
/-- PROVED. **the primes 17, 19**, from `10^9`. Brun-Titchmarsh `group12_le` at modulus `12r²`,
`b = 4332`, `log b ≤ 8.3756`, level `θ = 378/1000`, factor `F = 1.0989`, `k = 1.6796`, weight
`w = 0.001650112`, and the count term `count_term` with `n = 2`, `c = 0.002331342`. Constant
`F w k / θ + c / 20.7 ≤ 0.00817`. -/
theorem grp_17_19 (N a : ℕ) (hN : (10 ^ 9 : ℝ) ≤ N) :
    (∑ r ∈ ({17, 19} : Finset ℕ), ((D N a r).card : ℝ)) * Real.log N ≤ 0.00817 * N := by
  have hNpos : (0 : ℝ) < N := by linarith
  set L := Real.log N with hLdef
  have hL : 20.7 ≤ L := log_ge_207 hN
  have hLpos : 0 < L := by linarith
  have hN9' : ((1000000000 : ℕ) : ℝ) ≤ N := by push_cast; linarith
  have hN9 : 1000000000 ≤ N := by exact_mod_cast hN9'
  have lb1 : Real.log 4332 ≤ 8.3756 := by
    have := log_le_pow2 4332 (by norm_num) 12 145 (by norm_num) (by norm_num)
    linarith [show (145 : ℝ) / 12 * 0.6931471808 ≤ 8.3756 by norm_num]
  have G1 := group12_le (N := N) (a := a) hL ({17, 19} : Finset ℕ) (b := 4332) (lb := 8.3756)
    (θ := 378/1000) (F := 1.0989) (k := 1.6796) (w := 0.001650112)
    (by intro r hr; simp only [mem_insert, mem_singleton] at hr
        rcases hr with h | h <;> subst h <;>
          exact ⟨by norm_num, by norm_num, by norm_num; omega, by norm_num⟩)
    lb1 (by norm_num) (by norm_num) (by norm_num)
    (fun lam hlam => by
      have e1 := exp_neg_le2 12 (x := lam) (y₀ := (20.7 - 8.3756)) (by norm_num) hlam
      have e2 := exp_neg_le2 3 (x := (1 - 2 * (378/1000 : ℝ)) * lam)
        (y₀ := (1 - 2 * (378/1000 : ℝ)) * (20.7 - 8.3756)) (by norm_num) (by nlinarith)
      have : 1 + 2 * (1 / ((2.7182818283 : ℝ) ^ 12 * (1 + ((20.7 - 8.3756) - (12 : ℕ)) +
          ((20.7 - 8.3756) - (12 : ℕ)) ^ 2 / 2))) +
        2 * (1 / ((2.7182818283 : ℝ) ^ 3 * (1 + ((1 - 2 * (378/1000 : ℝ)) * (20.7 - 8.3756) - (3 : ℕ)) +
          ((1 - 2 * (378/1000 : ℝ)) * (20.7 - 8.3756) - (3 : ℕ)) ^ 2 / 2))) ≤ 1.0989 := by norm_num
      linarith)
    (by norm_num) (by norm_num) (by norm_num [Finset.sum_insert, Finset.sum_singleton])
  have C1 := count_term hNpos hLdef hL ({17, 19} : Finset ℕ) 2 (by decide)
    (cnt_le' 2 (a := 1 - 378/1000) (c := 0.002331342) (E₀ := 367591) (by norm_num) (by norm_num) hL
      (le_trans (by norm_num) (exp_ge_q 12 (y := (1 - 378/1000) * 20.7) (by norm_num)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have G1' := mul_le_mul_of_nonneg_right G1 hLpos.le
  rw [add_mul, div_mul_cancel₀ _ hLpos.ne'] at G1'
  have hk : 1 / (378/1000 : ℝ) * (N : ℝ) * 1.0989 * 0.001650112 * 1.6796 ≤ (0.00817 - 0.002331342 / 20.7) * N := by
    have : 1 / (378/1000 : ℝ) * 1.0989 * 0.001650112 * 1.6796 ≤ 0.00817 - 0.002331342 / 20.7 := by norm_num
    nlinarith
  linarith

set_option exponentiation.threshold 1000 in
set_option maxHeartbeats 4000000 in
/-- PROVED. **the prime 23**, from `10^9`. Brun-Titchmarsh `group12_le` at modulus `12r²`,
`b = 6348`, `log b ≤ 8.7568`, level `θ = 371/1000`, factor `F = 1.0919`, `k = 1.7333`, weight
`w = 0.000494072`, and the count term `count_term` with `n = 1`, `c = 0.000949069`. Constant
`F w k / θ + c / 20.7 ≤ 0.002567`. -/
theorem grp_23 (N a : ℕ) (hN : (10 ^ 9 : ℝ) ≤ N) :
    (∑ r ∈ ({23} : Finset ℕ), ((D N a r).card : ℝ)) * Real.log N ≤ 0.002567 * N := by
  have hNpos : (0 : ℝ) < N := by linarith
  set L := Real.log N with hLdef
  have hL : 20.7 ≤ L := log_ge_207 hN
  have hLpos : 0 < L := by linarith
  have hN9' : ((1000000000 : ℕ) : ℝ) ≤ N := by push_cast; linarith
  have hN9 : 1000000000 ≤ N := by exact_mod_cast hN9'
  have lb1 : Real.log 6348 ≤ 8.7568 := by
    have := log_le_pow2 6348 (by norm_num) 30 379 (by norm_num) (by norm_num)
    linarith [show (379 : ℝ) / 30 * 0.6931471808 ≤ 8.7568 by norm_num]
  have G1 := group12_le (N := N) (a := a) hL ({23} : Finset ℕ) (b := 6348) (lb := 8.7568)
    (θ := 371/1000) (F := 1.0919) (k := 1.7333) (w := 0.000494072)
    (by intro r hr; simp only [mem_singleton] at hr
        subst hr;
          exact ⟨by norm_num, by norm_num, by norm_num; omega, by norm_num⟩)
    lb1 (by norm_num) (by norm_num) (by norm_num)
    (fun lam hlam => by
      have e1 := exp_neg_le2 11 (x := lam) (y₀ := (20.7 - 8.7568)) (by norm_num) hlam
      have e2 := exp_neg_le2 3 (x := (1 - 2 * (371/1000 : ℝ)) * lam)
        (y₀ := (1 - 2 * (371/1000 : ℝ)) * (20.7 - 8.7568)) (by norm_num) (by nlinarith)
      have : 1 + 2 * (1 / ((2.7182818283 : ℝ) ^ 11 * (1 + ((20.7 - 8.7568) - (11 : ℕ)) +
          ((20.7 - 8.7568) - (11 : ℕ)) ^ 2 / 2))) +
        2 * (1 / ((2.7182818283 : ℝ) ^ 3 * (1 + ((1 - 2 * (371/1000 : ℝ)) * (20.7 - 8.7568) - (3 : ℕ)) +
          ((1 - 2 * (371/1000 : ℝ)) * (20.7 - 8.7568) - (3 : ℕ)) ^ 2 / 2))) ≤ 1.0919 := by norm_num
      linarith)
    (by norm_num) (by norm_num) (by norm_num [Finset.sum_insert, Finset.sum_singleton])
  have C1 := count_term hNpos hLdef hL ({23} : Finset ℕ) 1 (by decide)
    (cnt_le' 1 (a := 1 - 371/1000) (c := 0.000949069) (E₀ := 451485) (by norm_num) (by norm_num) hL
      (le_trans (by norm_num) (exp_ge_q 13 (y := (1 - 371/1000) * 20.7) (by norm_num)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have G1' := mul_le_mul_of_nonneg_right G1 hLpos.le
  rw [add_mul, div_mul_cancel₀ _ hLpos.ne'] at G1'
  have hk : 1 / (371/1000 : ℝ) * (N : ℝ) * 1.0919 * 0.000494072 * 1.7333 ≤ (0.002567 - 0.000949069 / 20.7) * N := by
    have : 1 / (371/1000 : ℝ) * 1.0919 * 0.000494072 * 1.7333 ≤ 0.002567 - 0.000949069 / 20.7 := by norm_num
    nlinarith
  linarith

set_option exponentiation.threshold 1000 in
set_option maxHeartbeats 4000000 in
/-- PROVED. **the primes 29, 31**, from `10^9`. Brun-Titchmarsh `group12_le` at modulus `12r²`,
`b = 11532`, `log b ≤ 9.3575`, level `θ = 367/1000`, factor `F = 1.098`, `k = 1.825`, weight
`w = 0.000576699`, and the count term `count_term` with `n = 2`, `c = 0.001747595`. Constant
`F w k / θ + c / 20.7 ≤ 0.003234`. -/
theorem grp_29_31 (N a : ℕ) (hN : (10 ^ 9 : ℝ) ≤ N) :
    (∑ r ∈ ({29, 31} : Finset ℕ), ((D N a r).card : ℝ)) * Real.log N ≤ 0.003234 * N := by
  have hNpos : (0 : ℝ) < N := by linarith
  set L := Real.log N with hLdef
  have hL : 20.7 ≤ L := log_ge_207 hN
  have hLpos : 0 < L := by linarith
  have hN9' : ((1000000000 : ℕ) : ℝ) ≤ N := by push_cast; linarith
  have hN9 : 1000000000 ≤ N := by exact_mod_cast hN9'
  have lb1 : Real.log 11532 ≤ 9.3575 := by
    have := log_le_pow2 11532 (by norm_num) 2 27 (by norm_num) (by norm_num)
    linarith [show (27 : ℝ) / 2 * 0.6931471808 ≤ 9.3575 by norm_num]
  have G1 := group12_le (N := N) (a := a) hL ({29, 31} : Finset ℕ) (b := 11532) (lb := 9.3575)
    (θ := 367/1000) (F := 1.098) (k := 1.825) (w := 0.000576699)
    (by intro r hr; simp only [mem_insert, mem_singleton] at hr
        rcases hr with h | h <;> subst h <;>
          exact ⟨by norm_num, by norm_num, by norm_num; omega, by norm_num⟩)
    lb1 (by norm_num) (by norm_num) (by norm_num)
    (fun lam hlam => by
      have e1 := exp_neg_le2 11 (x := lam) (y₀ := (20.7 - 9.3575)) (by norm_num) hlam
      have e2 := exp_neg_le2 3 (x := (1 - 2 * (367/1000 : ℝ)) * lam)
        (y₀ := (1 - 2 * (367/1000 : ℝ)) * (20.7 - 9.3575)) (by norm_num) (by nlinarith)
      have : 1 + 2 * (1 / ((2.7182818283 : ℝ) ^ 11 * (1 + ((20.7 - 9.3575) - (11 : ℕ)) +
          ((20.7 - 9.3575) - (11 : ℕ)) ^ 2 / 2))) +
        2 * (1 / ((2.7182818283 : ℝ) ^ 3 * (1 + ((1 - 2 * (367/1000 : ℝ)) * (20.7 - 9.3575) - (3 : ℕ)) +
          ((1 - 2 * (367/1000 : ℝ)) * (20.7 - 9.3575) - (3 : ℕ)) ^ 2 / 2))) ≤ 1.098 := by norm_num
      linarith)
    (by norm_num) (by norm_num) (by norm_num [Finset.sum_insert, Finset.sum_singleton])
  have C1 := count_term hNpos hLdef hL ({29, 31} : Finset ℕ) 2 (by decide)
    (cnt_le' 2 (a := 1 - 367/1000) (c := 0.001747595) (E₀ := 490377) (by norm_num) (by norm_num) hL
      (le_trans (by norm_num) (exp_ge_q 13 (y := (1 - 367/1000) * 20.7) (by norm_num)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have G1' := mul_le_mul_of_nonneg_right G1 hLpos.le
  rw [add_mul, div_mul_cancel₀ _ hLpos.ne'] at G1'
  have hk : 1 / (367/1000 : ℝ) * (N : ℝ) * 1.098 * 0.000576699 * 1.825 ≤ (0.003234 - 0.001747595 / 20.7) * N := by
    have : 1 / (367/1000 : ℝ) * 1.098 * 0.000576699 * 1.825 ≤ 0.003234 - 0.001747595 / 20.7 := by norm_num
    nlinarith
  linarith

set_option exponentiation.threshold 1000 in
set_option maxHeartbeats 4000000 in
/-- PROVED. **the primes 37, 41, 43, 47**, from `10^9`. Brun-Titchmarsh `group12_le` at modulus `12r²`,
`b = 26508`, `log b ≤ 10.1863`, level `θ = 357/1000`, factor `F = 1.099`, `k = 1.9689`, weight
`w = 0.000594188`, and the count term `count_term` with `n = 4`, `c = 0.002852431`. Constant
`F w k / θ + c / 20.7 ≤ 0.00374`. -/
theorem grp_37_47 (N a : ℕ) (hN : (10 ^ 9 : ℝ) ≤ N) :
    (∑ r ∈ ({37, 41, 43, 47} : Finset ℕ), ((D N a r).card : ℝ)) * Real.log N ≤ 0.00374 * N := by
  have hNpos : (0 : ℝ) < N := by linarith
  set L := Real.log N with hLdef
  have hL : 20.7 ≤ L := log_ge_207 hN
  have hLpos : 0 < L := by linarith
  have hN9' : ((1000000000 : ℕ) : ℝ) ≤ N := by push_cast; linarith
  have hN9 : 1000000000 ≤ N := by exact_mod_cast hN9'
  have lb1 : Real.log 26508 ≤ 10.1863 := by
    have := log_le_pow2 26508 (by norm_num) 23 338 (by norm_num) (by norm_num)
    linarith [show (338 : ℝ) / 23 * 0.6931471808 ≤ 10.1863 by norm_num]
  have G1 := group12_le (N := N) (a := a) hL ({37, 41, 43, 47} : Finset ℕ) (b := 26508) (lb := 10.1863)
    (θ := 357/1000) (F := 1.099) (k := 1.9689) (w := 0.000594188)
    (by intro r hr; simp only [mem_insert, mem_singleton] at hr
        rcases hr with h | h | h | h <;> subst h <;>
          exact ⟨by norm_num, by norm_num, by norm_num; omega, by norm_num⟩)
    lb1 (by norm_num) (by norm_num) (by norm_num)
    (fun lam hlam => by
      have e1 := exp_neg_le2 10 (x := lam) (y₀ := (20.7 - 10.1863)) (by norm_num) hlam
      have e2 := exp_neg_le2 3 (x := (1 - 2 * (357/1000 : ℝ)) * lam)
        (y₀ := (1 - 2 * (357/1000 : ℝ)) * (20.7 - 10.1863)) (by norm_num) (by nlinarith)
      have : 1 + 2 * (1 / ((2.7182818283 : ℝ) ^ 10 * (1 + ((20.7 - 10.1863) - (10 : ℕ)) +
          ((20.7 - 10.1863) - (10 : ℕ)) ^ 2 / 2))) +
        2 * (1 / ((2.7182818283 : ℝ) ^ 3 * (1 + ((1 - 2 * (357/1000 : ℝ)) * (20.7 - 10.1863) - (3 : ℕ)) +
          ((1 - 2 * (357/1000 : ℝ)) * (20.7 - 10.1863) - (3 : ℕ)) ^ 2 / 2))) ≤ 1.099 := by norm_num
      linarith)
    (by norm_num) (by norm_num) (by norm_num [Finset.sum_insert, Finset.sum_singleton])
  have C1 := count_term hNpos hLdef hL ({37, 41, 43, 47} : Finset ℕ) 4 (by decide)
    (cnt_le' 4 (a := 1 - 357/1000) (c := 0.002852431) (E₀ := 600877) (by norm_num) (by norm_num) hL
      (le_trans (by norm_num) (exp_ge_q 13 (y := (1 - 357/1000) * 20.7) (by norm_num)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have G1' := mul_le_mul_of_nonneg_right G1 hLpos.le
  rw [add_mul, div_mul_cancel₀ _ hLpos.ne'] at G1'
  have hk : 1 / (357/1000 : ℝ) * (N : ℝ) * 1.099 * 0.000594188 * 1.9689 ≤ (0.00374 - 0.002852431 / 20.7) * N := by
    have : 1 / (357/1000 : ℝ) * 1.099 * 0.000594188 * 1.9689 ≤ 0.00374 - 0.002852431 / 20.7 := by norm_num
    nlinarith
  linarith

set_option exponentiation.threshold 1000 in
set_option maxHeartbeats 4000000 in
/-- PROVED. **the primes 53, 59, 61, 67, 71, 73**, from `10^9`. Brun-Titchmarsh `group12_le` at modulus `12r²`,
`b = 63948`, `log b ≤ 11.0665`, level `θ = 344/1000`, factor `F = 1.0992`, `k = 2.1488`, weight
`w = 0.000386476`, and the count term `count_term` with `n = 6`, `c = 0.003326494`. Constant
`F w k / θ + c / 20.7 ≤ 0.002815`. -/
theorem grp_53_73 (N a : ℕ) (hN : (10 ^ 9 : ℝ) ≤ N) :
    (∑ r ∈ ({53, 59, 61, 67, 71, 73} : Finset ℕ), ((D N a r).card : ℝ)) * Real.log N ≤ 0.002815 * N := by
  have hNpos : (0 : ℝ) < N := by linarith
  set L := Real.log N with hLdef
  have hL : 20.7 ≤ L := log_ge_207 hN
  have hLpos : 0 < L := by linarith
  have hN9' : ((1000000000 : ℕ) : ℝ) ≤ N := by push_cast; linarith
  have hN9 : 1000000000 ≤ N := by exact_mod_cast hN9'
  have lb1 : Real.log 63948 ≤ 11.0665 := by
    have := log_le_pow2 63948 (by norm_num) 29 463 (by norm_num) (by norm_num)
    linarith [show (463 : ℝ) / 29 * 0.6931471808 ≤ 11.0665 by norm_num]
  have G1 := group12_le (N := N) (a := a) hL ({53, 59, 61, 67, 71, 73} : Finset ℕ) (b := 63948) (lb := 11.0665)
    (θ := 344/1000) (F := 1.0992) (k := 2.1488) (w := 0.000386476)
    (by intro r hr; simp only [mem_insert, mem_singleton] at hr
        rcases hr with h | h | h | h | h | h <;> subst h <;>
          exact ⟨by norm_num, by norm_num, by norm_num; omega, by norm_num⟩)
    lb1 (by norm_num) (by norm_num) (by norm_num)
    (fun lam hlam => by
      have e1 := exp_neg_le2 9 (x := lam) (y₀ := (20.7 - 11.0665)) (by norm_num) hlam
      have e2 := exp_neg_le2 3 (x := (1 - 2 * (344/1000 : ℝ)) * lam)
        (y₀ := (1 - 2 * (344/1000 : ℝ)) * (20.7 - 11.0665)) (by norm_num) (by nlinarith)
      have : 1 + 2 * (1 / ((2.7182818283 : ℝ) ^ 9 * (1 + ((20.7 - 11.0665) - (9 : ℕ)) +
          ((20.7 - 11.0665) - (9 : ℕ)) ^ 2 / 2))) +
        2 * (1 / ((2.7182818283 : ℝ) ^ 3 * (1 + ((1 - 2 * (344/1000 : ℝ)) * (20.7 - 11.0665) - (3 : ℕ)) +
          ((1 - 2 * (344/1000 : ℝ)) * (20.7 - 11.0665) - (3 : ℕ)) ^ 2 / 2))) ≤ 1.0992 := by norm_num
      linarith)
    (by norm_num) (by norm_num) (by norm_num [Finset.sum_insert, Finset.sum_singleton])
  have C1 := count_term hNpos hLdef hL ({53, 59, 61, 67, 71, 73} : Finset ℕ) 6 (by decide)
    (cnt_le' 6 (a := 1 - 344/1000) (c := 0.003326494) (E₀ := 772868) (by norm_num) (by norm_num) hL
      (le_trans (by norm_num) (exp_ge_q 13 (y := (1 - 344/1000) * 20.7) (by norm_num)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have G1' := mul_le_mul_of_nonneg_right G1 hLpos.le
  rw [add_mul, div_mul_cancel₀ _ hLpos.ne'] at G1'
  have hk : 1 / (344/1000 : ℝ) * (N : ℝ) * 1.0992 * 0.000386476 * 2.1488 ≤ (0.002815 - 0.003326494 / 20.7) * N := by
    have : 1 / (344/1000 : ℝ) * 1.0992 * 0.000386476 * 2.1488 ≤ 0.002815 - 0.003326494 / 20.7 := by norm_num
    nlinarith
  linarith

set_option exponentiation.threshold 1000 in
set_option maxHeartbeats 4000000 in
/-- PROVED. **the primes 79, 83, 89, 97, 101, 103, 107, 109, 113, 127**, from `10^9`. Brun-Titchmarsh `group12_le` at modulus `12r²`,
`b = 193548`, `log b ≤ 12.1734`, level `θ = 323/1000`, factor `F = 1.0982`, `k = 2.4277`, weight
`w = 0.000263275`, and the count term `count_term` with `n = 10`, `c = 0.003513838`. Constant
`F w k / θ + c / 20.7 ≤ 0.002343`. -/
theorem grp_79_127 (N a : ℕ) (hN : (10 ^ 9 : ℝ) ≤ N) :
    (∑ r ∈ ({79, 83, 89, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ), ((D N a r).card : ℝ)) * Real.log N ≤ 0.002343 * N := by
  have hNpos : (0 : ℝ) < N := by linarith
  set L := Real.log N with hLdef
  have hL : 20.7 ≤ L := log_ge_207 hN
  have hLpos : 0 < L := by linarith
  have hN9' : ((1000000000 : ℕ) : ℝ) ≤ N := by push_cast; linarith
  have hN9 : 1000000000 ≤ N := by exact_mod_cast hN9'
  have lb1 : Real.log 193548 ≤ 12.1734 := by
    have := log_le_pow2 193548 (by norm_num) 16 281 (by norm_num) (by norm_num)
    linarith [show (281 : ℝ) / 16 * 0.6931471808 ≤ 12.1734 by norm_num]
  have G1 := group12_le (N := N) (a := a) hL ({79, 83, 89, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ) (b := 193548) (lb := 12.1734)
    (θ := 323/1000) (F := 1.0982) (k := 2.4277) (w := 0.000263275)
    (by intro r hr; simp only [mem_insert, mem_singleton] at hr
        rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;>
          exact ⟨by norm_num, by norm_num, by norm_num; omega, by norm_num⟩)
    lb1 (by norm_num) (by norm_num) (by norm_num)
    (fun lam hlam => by
      have e1 := exp_neg_le2 8 (x := lam) (y₀ := (20.7 - 12.1734)) (by norm_num) hlam
      have e2 := exp_neg_le2 3 (x := (1 - 2 * (323/1000 : ℝ)) * lam)
        (y₀ := (1 - 2 * (323/1000 : ℝ)) * (20.7 - 12.1734)) (by norm_num) (by nlinarith)
      have : 1 + 2 * (1 / ((2.7182818283 : ℝ) ^ 8 * (1 + ((20.7 - 12.1734) - (8 : ℕ)) +
          ((20.7 - 12.1734) - (8 : ℕ)) ^ 2 / 2))) +
        2 * (1 / ((2.7182818283 : ℝ) ^ 3 * (1 + ((1 - 2 * (323/1000 : ℝ)) * (20.7 - 12.1734) - (3 : ℕ)) +
          ((1 - 2 * (323/1000 : ℝ)) * (20.7 - 12.1734) - (3 : ℕ)) ^ 2 / 2))) ≤ 1.0982 := by norm_num
      linarith)
    (by norm_num) (by norm_num) (by norm_num [Finset.sum_insert, Finset.sum_singleton])
  have C1 := count_term hNpos hLdef hL ({79, 83, 89, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ) 10 (by decide)
    (cnt_le' 10 (a := 1 - 323/1000) (c := 0.003513838) (E₀ := 1219436) (by norm_num) (by norm_num) hL
      (le_trans (by norm_num) (exp_ge_q 14 (y := (1 - 323/1000) * 20.7) (by norm_num)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have G1' := mul_le_mul_of_nonneg_right G1 hLpos.le
  rw [add_mul, div_mul_cancel₀ _ hLpos.ne'] at G1'
  have hk : 1 / (323/1000 : ℝ) * (N : ℝ) * 1.0982 * 0.000263275 * 2.4277 ≤ (0.002343 - 0.003513838 / 20.7) * N := by
    have : 1 / (323/1000 : ℝ) * 1.0982 * 0.000263275 * 2.4277 ≤ 0.002343 - 0.003513838 / 20.7 := by norm_num
    nlinarith
  linarith

set_option exponentiation.threshold 1000 in
set_option maxHeartbeats 4000000 in
/-- PROVED. **the primes 127 < r ≤ 511**, from `10^9`. Brun-Titchmarsh `group12_le` at modulus `12r²`,
`b = 3133452`, `log b ≤ 14.9605`, level `θ = 275/1000`, factor `F = 1.1612`, `k = 3.6066`, weight
`w = 0.0002636`, and the count term `count_term` with `n = 66`, `c = 0.008586385`. Constant
`F w k / θ + c / 20.7 ≤ 0.00443`. -/
theorem grp_127_511 (N a : ℕ) (hN : (10 ^ 9 : ℝ) ≤ N) :
    (∑ r ∈ ((Ioc 127 511).filter Nat.Prime), ((D N a r).card : ℝ)) * Real.log N ≤ 0.00443 * N := by
  have hNpos : (0 : ℝ) < N := by linarith
  set L := Real.log N with hLdef
  have hL : 20.7 ≤ L := log_ge_207 hN
  have hLpos : 0 < L := by linarith
  have hN9' : ((1000000000 : ℕ) : ℝ) ≤ N := by push_cast; linarith
  have hN9 : 1000000000 ≤ N := by exact_mod_cast hN9'
  have lb1 : Real.log 3133452 ≤ 14.9605 := by
    have := log_le_pow2 3133452 (by norm_num) 12 259 (by norm_num) (by norm_num)
    linarith [show (259 : ℝ) / 12 * 0.6931471808 ≤ 14.9605 by norm_num]
  have G1 := group12_le (N := N) (a := a) hL ((Ioc 127 511).filter Nat.Prime) (b := 3133452) (lb := 14.9605)
    (θ := 275/1000) (F := 1.1612) (k := 3.6066) (w := 0.0002636)
    (by intro r hr
        rw [mem_filter, mem_Ioc] at hr
        obtain ⟨⟨h1, h2⟩, hp⟩ := hr
        have hsq : r ^ 2 ≤ 511 ^ 2 := Nat.pow_le_pow_left h2 2
        refine ⟨hp, by omega, by omega, ?_⟩
        have : 12 * r ^ 2 ≤ 3133452 := by omega
        exact_mod_cast this)
    lb1 (by norm_num) (by norm_num) (by norm_num)
    (fun lam hlam => by
      have e1 := exp_neg_le2 5 (x := lam) (y₀ := (20.7 - 14.9605)) (by norm_num) hlam
      have e2 := exp_neg_le2 2 (x := (1 - 2 * (275/1000 : ℝ)) * lam)
        (y₀ := (1 - 2 * (275/1000 : ℝ)) * (20.7 - 14.9605)) (by norm_num) (by nlinarith)
      have : 1 + 2 * (1 / ((2.7182818283 : ℝ) ^ 5 * (1 + ((20.7 - 14.9605) - (5 : ℕ)) +
          ((20.7 - 14.9605) - (5 : ℕ)) ^ 2 / 2))) +
        2 * (1 / ((2.7182818283 : ℝ) ^ 2 * (1 + ((1 - 2 * (275/1000 : ℝ)) * (20.7 - 14.9605) - (2 : ℕ)) +
          ((1 - 2 * (275/1000 : ℝ)) * (20.7 - 14.9605) - (2 : ℕ)) ^ 2 / 2))) ≤ 1.1612 := by norm_num
      linarith)
    (by norm_num) (by norm_num) (by
      have hW := wsum_127_511
      have he : ∑ r ∈ (Ioc 127 511).filter Nat.Prime, (1 : ℝ) / (4 * (r : ℝ) * ((r : ℝ) - 1)) =
          1 / 4 * ∑ r ∈ (Ioc 127 511).filter Nat.Prime, (1 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1)) := by
        rw [mul_sum]; refine sum_congr rfl (fun r _ => ?_)
        rw [div_mul_div_comm, one_mul, mul_assoc]
      rw [he]; linarith)
  have C1 := count_term hNpos hLdef hL ((Ioc 127 511).filter Nat.Prime) 66 (by decide +kernel)
    (cnt_le' 66 (a := 1 - 275/1000) (c := 0.008586385) (E₀ := 3293626) (by norm_num) (by norm_num) hL
      (le_trans (by norm_num) (exp_ge_q 15 (y := (1 - 275/1000) * 20.7) (by norm_num)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have G1' := mul_le_mul_of_nonneg_right G1 hLpos.le
  rw [add_mul, div_mul_cancel₀ _ hLpos.ne'] at G1'
  have hk : 1 / (275/1000 : ℝ) * (N : ℝ) * 1.1612 * 0.0002636 * 3.6066 ≤ (0.00443 - 0.008586385 / 20.7) * N := by
    have : 1 / (275/1000 : ℝ) * 1.1612 * 0.0002636 * 3.6066 ≤ 0.00443 - 0.008586385 / 20.7 := by norm_num
    nlinarith
  linarith

set_option exponentiation.threshold 1000 in
set_option maxHeartbeats 4000000 in
/-- PROVED. **the primes 511 < r ≤ 2047**, from `10^9`. Brun-Titchmarsh `group12_le` at modulus `12r²`,
`b = 50282508`, `log b ≤ 17.7351`, level `θ = 193/1000`, factor `F = 1.4525`, `k = 6.9817`, weight
`w = 5.2208e-05`, and the count term `count_term` with `n = 512`, `c = 0.012639232`. Constant
`F w k / θ + c / 20.7 ≤ 0.003354`. -/
theorem grp_511_2047 (N a : ℕ) (hN : (10 ^ 9 : ℝ) ≤ N) :
    (∑ r ∈ ((Ioc 511 2047).filter Nat.Prime), ((D N a r).card : ℝ)) * Real.log N ≤ 0.003354 * N := by
  have hNpos : (0 : ℝ) < N := by linarith
  set L := Real.log N with hLdef
  have hL : 20.7 ≤ L := log_ge_207 hN
  have hLpos : 0 < L := by linarith
  have hN9' : ((1000000000 : ℕ) : ℝ) ≤ N := by push_cast; linarith
  have hN9 : 1000000000 ≤ N := by exact_mod_cast hN9'
  have lb1 : Real.log 50282508 ≤ 17.7351 := by
    have := log_le_pow2 50282508 (by norm_num) 29 742 (by norm_num) (by norm_num)
    linarith [show (742 : ℝ) / 29 * 0.6931471808 ≤ 17.7351 by norm_num]
  have G1 := group12_le (N := N) (a := a) hL ((Ioc 511 2047).filter Nat.Prime) (b := 50282508) (lb := 17.7351)
    (θ := 193/1000) (F := 1.4525) (k := 6.9817) (w := 5.2208e-05)
    (by intro r hr
        rw [mem_filter, mem_Ioc] at hr
        obtain ⟨⟨h1, h2⟩, hp⟩ := hr
        have hsq : r ^ 2 ≤ 2047 ^ 2 := Nat.pow_le_pow_left h2 2
        refine ⟨hp, by omega, by omega, ?_⟩
        have : 12 * r ^ 2 ≤ 50282508 := by omega
        exact_mod_cast this)
    lb1 (by norm_num) (by norm_num) (by norm_num)
    (fun lam hlam => by
      have e1 := exp_neg_le2 2 (x := lam) (y₀ := (20.7 - 17.7351)) (by norm_num) hlam
      have e2 := exp_neg_le2 1 (x := (1 - 2 * (193/1000 : ℝ)) * lam)
        (y₀ := (1 - 2 * (193/1000 : ℝ)) * (20.7 - 17.7351)) (by norm_num) (by nlinarith)
      have : 1 + 2 * (1 / ((2.7182818283 : ℝ) ^ 2 * (1 + ((20.7 - 17.7351) - (2 : ℕ)) +
          ((20.7 - 17.7351) - (2 : ℕ)) ^ 2 / 2))) +
        2 * (1 / ((2.7182818283 : ℝ) ^ 1 * (1 + ((1 - 2 * (193/1000 : ℝ)) * (20.7 - 17.7351) - (1 : ℕ)) +
          ((1 - 2 * (193/1000 : ℝ)) * (20.7 - 17.7351) - (1 : ℕ)) ^ 2 / 2))) ≤ 1.4525 := by norm_num
      linarith)
    (by norm_num) (by norm_num) (by
      have hW := wsum_511_2047
      have he : ∑ r ∈ (Ioc 511 2047).filter Nat.Prime, (1 : ℝ) / (4 * (r : ℝ) * ((r : ℝ) - 1)) =
          1 / 4 * ∑ r ∈ (Ioc 511 2047).filter Nat.Prime, (1 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1)) := by
        rw [mul_sum]; refine sum_congr rfl (fun r _ => ?_)
        rw [div_mul_div_comm, one_mul, mul_assoc]
      rw [he]; linarith)
  have C1 := count_term hNpos hLdef hL ((Ioc 511 2047).filter Nat.Prime) 512 (by
      calc ((Ioc 511 2047).filter Nat.Prime).card
          ≤ ((Ioc 511 2047).filter (fun n => n % 6 = 1 ∨ n % 6 = 5)).card := by
            apply card_le_card; intro r hr
            rw [mem_filter] at hr ⊢
            refine ⟨hr.1, ?_⟩
            have h1 := (mem_Ioc.mp hr.1).1
            have h2 := hr.2.eq_one_or_self_of_dvd 2
            have h3 := hr.2.eq_one_or_self_of_dvd 3
            by_contra hc
            have : r % 6 = 0 ∨ r % 6 = 2 ∨ r % 6 = 3 ∨ r % 6 = 4 := by omega
            rcases this with h | h | h | h
            · rcases h2 (by omega) with h' | h' <;> omega
            · rcases h2 (by omega) with h' | h' <;> omega
            · rcases h3 (by omega) with h' | h' <;> omega
            · rcases h2 (by omega) with h' | h' <;> omega
        _ = 512 := by decide +kernel)
    (cnt_le' 512 (a := 1 - 193/1000) (c := 0.012639232) (E₀ := 17357612) (by norm_num) (by norm_num) hL
      (le_trans (by norm_num) (exp_ge_q 16 (y := (1 - 193/1000) * 20.7) (by norm_num)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have G1' := mul_le_mul_of_nonneg_right G1 hLpos.le
  rw [add_mul, div_mul_cancel₀ _ hLpos.ne'] at G1'
  have hk : 1 / (193/1000 : ℝ) * (N : ℝ) * 1.4525 * 5.2208e-05 * 6.9817 ≤ (0.003354 - 0.012639232 / 20.7) * N := by
    have : 1 / (193/1000 : ℝ) * 1.4525 * 5.2208e-05 * 6.9817 ≤ 0.003354 - 0.012639232 / 20.7 := by norm_num
    nlinarith
  linarith

set_option exponentiation.threshold 1000 in
set_option maxHeartbeats 4000000 in
/-- PROVED. **The primes `2047 < r ≤ Q`, `Q = 80⌈log N⌉`.** Such an `r` exists only when
`⌈log N⌉ ≥ 26`, so `L = log N > 25`. Then `log 12Q² ≤ 17.7814 + (L - 25)/13` and
`λ = L - log 12Q² ≥ 7.2186`, `L ≤ 3.47 λ`; Brun-Titchmarsh `D_card_le` at `θ = 237/1000`,
`F ≤ 1.049`, the weight `Σ 1/4r(r - 1) ≤ 1/8188` and the count `#T ≤ 84 L` with
`84 L² ≤ 0.000273 e^{0.763 L}` from `L ≥ 25` give `0.0022 N / log N`. -/
theorem grpQ (N a : ℕ) (hN : (10 ^ 9 : ℝ) ≤ N) (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 2047 < r ∧ r ≤ 80 * ⌈Real.log N⌉₊) :
    (∑ r ∈ T, ((D N a r).card : ℝ)) * Real.log N ≤ 0.0022 * N := by
  have hNpos : (0 : ℝ) < N := by linarith
  rcases T.eq_empty_or_nonempty with hTe | ⟨r₀, hr₀⟩
  · rw [hTe, sum_empty, zero_mul]; positivity
  set L := Real.log N with hLdef
  have hL : 20.7 ≤ L := log_ge_207 hN
  have hLpos : 0 < L := by linarith
  have hexpL : exp L = N := Real.exp_log hNpos
  have hc26 : 26 ≤ ⌈L⌉₊ := by have := (hT r₀ hr₀).2; omega
  have hceil2 : (⌈L⌉₊ : ℝ) < L + 1 := Nat.ceil_lt_add_one hLpos.le
  have hc26' : (26 : ℝ) ≤ ⌈L⌉₊ := by exact_mod_cast hc26
  have hL25 : 25 ≤ L := by linarith
  have hQhi : ((80 * ⌈L⌉₊ : ℕ) : ℝ) ≤ 80 * (L + 1) := by push_cast; linarith
  have hQlo : (2080 : ℝ) ≤ ((80 * ⌈L⌉₊ : ℕ) : ℝ) := by push_cast; linarith
  have hQpos : (0 : ℝ) < ((80 * ⌈L⌉₊ : ℕ) : ℝ) := by linarith
  have hNbig : 153600 * (L + 1) ^ 2 ≤ (N : ℝ) := by
    have hq := Real.quadratic_le_exp_of_nonneg (x := L - 20) (by linarith)
    have he : exp L = exp ((20 : ℕ) : ℝ) * exp (L - 20) := by
      rw [← Real.exp_add]; push_cast; ring_nf
    have h20 : (4.8e8 : ℝ) ≤ exp ((20 : ℕ) : ℝ) := le_trans (by norm_num) (exp_nat_ge 20)
    rw [← hexpL, he]
    have := mul_le_mul h20 hq (by nlinarith) (exp_pos _).le
    calc 153600 * (L + 1) ^ 2 = 153600 * ((L - 20) ^ 2 + 42 * (L - 20) + 441) := by ring
      _ ≤ 4.8e8 * (1 + (L - 20) + (L - 20) ^ 2 / 2) := by nlinarith [sq_nonneg (L - 20)]
      _ ≤ _ := this
  have hlog12 : Real.log 12 ≤ 2.4858 := by
    have := log_le_pow2 12 (by norm_num) 29 104 (by norm_num) (by norm_num)
    linarith [show (104 : ℝ) / 29 * 0.6931471808 ≤ 2.4858 by norm_num]
  have hlog2080 : Real.log 2080 ≤ 7.6478 := by
    have := log_le_pow2 2080 (by norm_num) 30 331 (by norm_num) (by norm_num)
    linarith [show (331 : ℝ) / 30 * 0.6931471808 ≤ 7.6478 by norm_num]
  have hlogQ : Real.log ((80 * ⌈L⌉₊ : ℕ) : ℝ) ≤ 7.6478 + (L - 25) / 26 := by
    have h1 := Real.log_le_sub_one_of_pos (x := ((80 * ⌈L⌉₊ : ℕ) : ℝ) / 2080) (by positivity)
    rw [Real.log_div hQpos.ne' (by norm_num)] at h1
    have : ((80 * ⌈L⌉₊ : ℕ) : ℝ) / 2080 ≤ 80 * (L + 1) / 2080 :=
      div_le_div_of_nonneg_right hQhi (by norm_num)
    linarith
  set lamQ : ℝ := L - (2.4858 + 2 * (7.6478 + (L - 25) / 26)) with hlamQ
  have hlam0 : 7.2186 ≤ lamQ := by rw [hlamQ]; linarith
  have hlampos : 0 < lamQ := by linarith
  have hkL : L ≤ 3.47 * lamQ := by rw [hlamQ]; linarith
  have hF : 1 + 2 * exp (-lamQ) + 2 * exp (-((1 - 2 * (237/1000 : ℝ)) * lamQ)) ≤ 1.049 := by
    have e1 := exp_neg_le2 7 (x := lamQ) (y₀ := 7.2186) (by norm_num) hlam0
    have e2 := exp_neg_le2 3 (x := (1 - 2 * (237/1000 : ℝ)) * lamQ)
      (y₀ := (1 - 2 * (237/1000 : ℝ)) * 7.2186) (by norm_num) (by nlinarith)
    have : 1 + 2 * (1 / ((2.7182818283 : ℝ) ^ 7 * (1 + (7.2186 - (7 : ℕ)) +
        (7.2186 - (7 : ℕ)) ^ 2 / 2))) +
      2 * (1 / ((2.7182818283 : ℝ) ^ 3 * (1 + ((1 - 2 * (237/1000 : ℝ)) * 7.2186 - (3 : ℕ)) +
        ((1 - 2 * (237/1000 : ℝ)) * 7.2186 - (3 : ℕ)) ^ 2 / 2))) ≤ 1.049 := by norm_num
    linarith
  have hper : ∀ r ∈ T, ((D N a r).card : ℝ) ≤ (N : ℝ) ^ (237/1000 : ℝ) +
      1 / (237/1000 : ℝ) * (N : ℝ) * 1.049 / lamQ * (1 / (4 * (r : ℝ) * ((r : ℝ) - 1))) := by
    intro r hr
    obtain ⟨hp, h2047, hrQ⟩ := hT r hr
    have h5 : 5 ≤ r := by omega
    have hrR : (2047 : ℝ) < r := by exact_mod_cast h2047
    have hrQR : (r : ℝ) ≤ ((80 * ⌈L⌉₊ : ℕ) : ℝ) := by exact_mod_cast hrQ
    have h2 : 24 * r ^ 2 ≤ N := by
      have : (24 : ℝ) * (r : ℝ) ^ 2 ≤ N := by
        have h0 : (0 : ℝ) ≤ r := by positivity
        have : (r : ℝ) ^ 2 ≤ (80 * (L + 1)) ^ 2 := pow_le_pow_left₀ h0 (hrQR.trans hQhi) 2
        nlinarith
      exact_mod_cast this
    have hk0 : (0 : ℝ) < ((12 * r ^ 2 : ℕ) : ℝ) := by positivity
    have hr0 : (0 : ℝ) < r := by linarith
    have hlt : lamQ ≤ Real.log ((N : ℝ) / ((12 * r ^ 2 : ℕ) : ℝ)) := by
      rw [Real.log_div hNpos.ne' hk0.ne']
      have e : Real.log ((12 * r ^ 2 : ℕ) : ℝ) = Real.log 12 + 2 * Real.log r := by
        push_cast
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
      have hlr : Real.log r ≤ Real.log ((80 * ⌈L⌉₊ : ℕ) : ℝ) := Real.log_le_log hr0 hrQR
      rw [e, hlamQ]; linarith
    have hc := D_card_le (a := a) hp h5 h2 (θ := 237/1000) (by norm_num) (by norm_num) hlampos hlt
    have hrr : (0 : ℝ) < 4 * (r : ℝ) * ((r : ℝ) - 1) := by nlinarith
    calc ((D N a r).card : ℝ) ≤ _ := hc
      _ ≤ (N : ℝ) ^ (237/1000 : ℝ) + 1 / (237/1000 : ℝ) * (N : ℝ) * 1.049 /
            (lamQ * (4 * (r : ℝ) * ((r : ℝ) - 1))) := by gcongr
      _ = _ := by field_simp
  have hw : ∑ r ∈ T, (1 : ℝ) / (4 * (r : ℝ) * ((r : ℝ) - 1)) ≤ 1 / 8188 := by
    have hsub : T ⊆ Ioc 2047 (80 * ⌈L⌉₊) := fun r hr => by
      have := hT r hr; rw [mem_Ioc]; exact ⟨this.2.1, this.2.2⟩
    have he : ∑ r ∈ T, (1 : ℝ) / (4 * (r : ℝ) * ((r : ℝ) - 1)) =
        1 / 4 * ∑ r ∈ T, (1 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1)) := by
      rw [mul_sum]; refine sum_congr rfl (fun r _ => ?_)
      rw [div_mul_div_comm, one_mul, mul_assoc]
    have h1 : ∑ r ∈ T, (1 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1)) ≤
        ∑ r ∈ Ioc 2047 (80 * ⌈L⌉₊), (1 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1)) := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro r hr _
      rw [mem_Ioc] at hr
      have : (2 : ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
      have : (0 : ℝ) < (r : ℝ) * ((r : ℝ) - 1) := by nlinarith
      positivity
    have h2 := sum_Ioc_inv_mul_pred_le (a := 2047) (by norm_num) (80 * ⌈L⌉₊)
    push_cast at h2
    rw [he]; linarith
  have hS : ∑ r ∈ T, ((D N a r).card : ℝ) ≤ T.card * (N : ℝ) ^ (237/1000 : ℝ) +
      1 / (237/1000 : ℝ) * (N : ℝ) * 1.049 / lamQ * (1 / 8188) := by
    calc ∑ r ∈ T, ((D N a r).card : ℝ) ≤ ∑ r ∈ T, ((N : ℝ) ^ (237/1000 : ℝ) +
          1 / (237/1000 : ℝ) * (N : ℝ) * 1.049 / lamQ *
            (1 / (4 * (r : ℝ) * ((r : ℝ) - 1)))) := sum_le_sum hper
      _ = T.card * (N : ℝ) ^ (237/1000 : ℝ) + 1 / (237/1000 : ℝ) * (N : ℝ) * 1.049 / lamQ *
          ∑ r ∈ T, (1 : ℝ) / (4 * (r : ℝ) * ((r : ℝ) - 1)) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
      _ ≤ _ := by gcongr
  have hcardT : (T.card : ℝ) ≤ 84 * L := by
    have h1 : T.card ≤ 80 * ⌈L⌉₊ := by
      calc T.card ≤ (Ioc 0 (80 * ⌈L⌉₊)).card := card_le_card (fun r hr => by
            have := hT r hr; rw [mem_Ioc]; exact ⟨by omega, this.2.2⟩)
        _ = 80 * ⌈L⌉₊ := by simp
    have : (T.card : ℝ) ≤ ((80 * ⌈L⌉₊ : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hcnt := cnt_le_base 84 (a := 1 - 237/1000) (c := 0.000273) (L₀ := 25) (E₀ := 192370454)
    (by norm_num) (by norm_num) hL25
    (le_trans (by norm_num) (exp_ge_q 19 (y := (1 - 237/1000) * 25) (by norm_num)))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at hcnt
  have hNθ : (N : ℝ) ^ (237/1000 : ℝ) = exp (L * (237/1000)) := by
    rw [Real.rpow_def_of_pos hNpos]
  have hC : (T.card : ℝ) * (N : ℝ) ^ (237/1000 : ℝ) * L ≤ 0.000273 * N := by
    rw [hNθ]
    have hE := exp_pos (L * (237/1000))
    calc (T.card : ℝ) * exp (L * (237/1000)) * L = ((T.card : ℝ) * L) * exp (L * (237/1000)) := by
          ring
      _ ≤ (84 * L ^ 2) * exp (L * (237/1000)) := by
          apply mul_le_mul_of_nonneg_right _ hE.le; nlinarith
      _ ≤ 0.000273 * exp ((1 - 237/1000) * L) * exp (L * (237/1000)) :=
          mul_le_mul_of_nonneg_right hcnt hE.le
      _ = 0.000273 * N := by
          rw [mul_assoc, ← Real.exp_add, show (1 - 237/1000) * L + L * (237/1000) = L by ring,
            hexpL]
  have hSL := mul_le_mul_of_nonneg_right hS hLpos.le
  rw [add_mul] at hSL
  have hq : L / lamQ ≤ 3.47 := by rw [div_le_iff₀ hlampos]; linarith
  have hB : 0 ≤ 1 / (237/1000 : ℝ) * (N : ℝ) * 1.049 * (1 / 8188) := by positivity
  have hM : 1 / (237/1000 : ℝ) * (N : ℝ) * 1.049 / lamQ * (1 / 8188) * L ≤
      1 / (237/1000 : ℝ) * (N : ℝ) * 1.049 * (1 / 8188) * 3.47 := by
    calc _ = (1 / (237/1000 : ℝ) * (N : ℝ) * 1.049 * (1 / 8188)) * (L / lamQ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hq hB
  have hfin : 1 / (237/1000 : ℝ) * (N : ℝ) * 1.049 * (1 / 8188) * 3.47 ≤
      (0.0022 - 0.000273) * N := by
    have : 1 / (237/1000 : ℝ) * 1.049 * (1 / 8188) * 3.47 ≤ 0.0022 - 0.000273 := by norm_num
    nlinarith
  linarith

set_option exponentiation.threshold 1000 in
set_option maxHeartbeats 4000000 in
/-- PROVED. **The tail `Q < r ≤ √N`, `Q = 80⌈log N⌉`.** By `D_card_triv` each set has at
most `N/12r² + 1 ≤ N/12r(r - 1) + 1` elements, so the sum is at most `N/12Q + s` with
`s = ⌊√N⌋`. Then `N L/12Q ≤ N/960`, and `L ≤ 2 log(s + 1) ≤ 0.0007 s` for `s ≥ 31622`, so
`s L ≤ 0.0007 N`. -/
theorem tail12 (N a : ℕ) (hN : (10 ^ 9 : ℝ) ≤ N) (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 80 * ⌈Real.log N⌉₊ < r ∧ r ≤ Nat.sqrt N) :
    (∑ r ∈ T, ((D N a r).card : ℝ)) * Real.log N ≤ 0.00175 * N := by
  have hNpos : (0 : ℝ) < N := by linarith
  set L := Real.log N with hLdef
  have hL : 20.7 ≤ L := log_ge_207 hN
  have hLpos : 0 < L := by linarith
  have hN9' : ((1000000000 : ℕ) : ℝ) ≤ N := by push_cast; linarith
  have hN9 : 1000000000 ≤ N := by exact_mod_cast hN9'
  have hQlo : 80 * L ≤ ((80 * ⌈L⌉₊ : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil L]
  have hQ0 : (0 : ℝ) < ((80 * ⌈L⌉₊ : ℕ) : ℝ) := by linarith
  have hQ5 : 5 ≤ 80 * ⌈L⌉₊ := by
    have : (5 : ℝ) ≤ ((80 * ⌈L⌉₊ : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hQ1 : 1 ≤ 80 * ⌈L⌉₊ := by omega
  have hper : ∀ r ∈ T, ((D N a r).card : ℝ) ≤
      (N : ℝ) / 12 * (1 / ((r : ℝ) * ((r : ℝ) - 1))) + 1 := by
    intro r hr
    obtain ⟨hp, hQr, -⟩ := hT r hr
    have h5 : 5 ≤ r := by omega
    have hc := D_card_triv (N := N) (a := a) hp h5
    have hrR : (5 : ℝ) ≤ r := by exact_mod_cast h5
    have : (N : ℝ) / (12 * (r : ℝ) ^ 2) ≤ (N : ℝ) / 12 * (1 / ((r : ℝ) * ((r : ℝ) - 1))) := by
      rw [div_mul_div_comm, mul_one]
      apply div_le_div_of_nonneg_left hNpos.le (by nlinarith) (by nlinarith)
    linarith
  have hsub : T ⊆ Ioc (80 * ⌈L⌉₊) (Nat.sqrt N) := fun r hr => by
    have := hT r hr; rw [mem_Ioc]; exact ⟨this.2.1, this.2.2⟩
  have hw : ∑ r ∈ T, (1 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1)) ≤ 1 / ((80 * ⌈L⌉₊ : ℕ) : ℝ) := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hsub ?_) (sum_Ioc_inv_mul_pred_le hQ1 _)
    intro r hr _
    rw [mem_Ioc] at hr
    have : (2 : ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
    have : (0 : ℝ) < (r : ℝ) * ((r : ℝ) - 1) := by nlinarith
    positivity
  have hcard : (T.card : ℝ) ≤ (Nat.sqrt N : ℝ) := by
    have : T.card ≤ Nat.sqrt N := by
      calc T.card ≤ (Ioc (80 * ⌈L⌉₊) (Nat.sqrt N)).card := card_le_card hsub
        _ = Nat.sqrt N - 80 * ⌈L⌉₊ := Nat.card_Ioc _ _
        _ ≤ Nat.sqrt N := Nat.sub_le _ _
    exact_mod_cast this
  have hS : ∑ r ∈ T, ((D N a r).card : ℝ) ≤
      (N : ℝ) / 12 * (1 / ((80 * ⌈L⌉₊ : ℕ) : ℝ)) + (Nat.sqrt N : ℝ) := by
    calc ∑ r ∈ T, ((D N a r).card : ℝ)
        ≤ ∑ r ∈ T, ((N : ℝ) / 12 * (1 / ((r : ℝ) * ((r : ℝ) - 1))) + 1) := sum_le_sum hper
      _ = (N : ℝ) / 12 * ∑ r ∈ T, (1 / ((r : ℝ) * ((r : ℝ) - 1))) + T.card := by
          rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ _ := by gcongr
  have hP1 : (N : ℝ) / 12 * (1 / ((80 * ⌈L⌉₊ : ℕ) : ℝ)) * L ≤ (N : ℝ) / 960 := by
    have : L / ((80 * ⌈L⌉₊ : ℕ) : ℝ) ≤ 1 / 80 := by rw [div_le_iff₀ hQ0]; linarith
    calc (N : ℝ) / 12 * (1 / ((80 * ⌈L⌉₊ : ℕ) : ℝ)) * L
        = (N : ℝ) / 12 * (L / ((80 * ⌈L⌉₊ : ℕ) : ℝ)) := by ring
      _ ≤ (N : ℝ) / 12 * (1 / 80) := by gcongr
      _ = (N : ℝ) / 960 := by ring
  -- `s L ≤ 0.0007 N` with `s = ⌊√N⌋`
  have hs1 : 31622 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
  have hsN : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
  have hNs : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
  have hs1R : (31622 : ℝ) ≤ (Nat.sqrt N : ℝ) := by exact_mod_cast hs1
  have hsNR : (Nat.sqrt N : ℝ) * (Nat.sqrt N : ℝ) ≤ N := by exact_mod_cast hsN
  have hNsR : (N : ℝ) < ((Nat.sqrt N : ℝ) + 1) ^ 2 := by
    have : (N : ℝ) < (((Nat.sqrt N + 1) * (Nat.sqrt N + 1) : ℕ) : ℝ) := by exact_mod_cast hNs
    push_cast at this; nlinarith
  have hsp : (0 : ℝ) < (Nat.sqrt N : ℝ) + 1 := by linarith
  have hLs : L ≤ 2 * Real.log ((Nat.sqrt N : ℝ) + 1) := by
    have h := Real.log_le_log hNpos hNsR.le
    rw [Real.log_pow] at h; push_cast at h
    rw [hLdef]; exact h
  have hlog31623 : Real.log 31623 ≤ 10.36256 := by
    have := log_le_pow2 31623 (by norm_num) 20 299 (by norm_num) (by norm_num)
    linarith [show (299 : ℝ) / 20 * 0.6931471808 ≤ 10.36256 by norm_num]
  have hlogs : Real.log ((Nat.sqrt N : ℝ) + 1) ≤ 10.36256 + ((Nat.sqrt N : ℝ) + 1) / 31623 - 1 := by
    have h1 := Real.log_le_sub_one_of_pos (x := ((Nat.sqrt N : ℝ) + 1) / 31623) (by positivity)
    rw [Real.log_div hsp.ne' (by norm_num)] at h1
    linarith
  have hLs' : L ≤ 0.0007 * (Nat.sqrt N : ℝ) := by linarith
  have hP2 : (Nat.sqrt N : ℝ) * L ≤ 0.0007 * N := by
    have h0 : (0 : ℝ) ≤ (Nat.sqrt N : ℝ) := by positivity
    calc (Nat.sqrt N : ℝ) * L ≤ (Nat.sqrt N : ℝ) * (0.0007 * (Nat.sqrt N : ℝ)) :=
          mul_le_mul_of_nonneg_left hLs' h0
      _ = 0.0007 * ((Nat.sqrt N : ℝ) * (Nat.sqrt N : ℝ)) := by ring
      _ ≤ 0.0007 * N := by linarith
  have hSL := mul_le_mul_of_nonneg_right hS hLpos.le
  rw [add_mul] at hSL
  linarith

set_option maxHeartbeats 4000000 in
/-- **The bad primes for `5 ≤ r ≤ √N`, from `10^9`.** PROVED: the twelve groups to
`2047`, `grpQ` and `tail12` sum to `0.123435 ≤ 0.124`. -/
theorem bad12_le (N a : ℕ) (hN : (10 ^ 9 : ℝ) ≤ N) :
    (∑ r ∈ (Icc 5 (Nat.sqrt N)).filter Nat.Prime, ((D N a r).card : ℝ)) * Real.log N ≤
      0.124 * N := by
  have hNpos : (0 : ℝ) < N := by linarith
  have hLpos : 0 < Real.log N := by linarith [log_ge_207 hN]
  have h0 : ∀ r, (0 : ℝ) ≤ ((D N a r).card : ℝ) := fun r => Nat.cast_nonneg _
  have hsmall : (Icc 5 127).filter Nat.Prime ⊆ ({5} : Finset ℕ) ∪ ({7} : Finset ℕ) ∪ ({11} : Finset ℕ) ∪ ({13} : Finset ℕ) ∪ ({17, 19} : Finset ℕ) ∪ ({23} : Finset ℕ) ∪ ({29, 31} : Finset ℕ) ∪ ({37, 41, 43, 47} : Finset ℕ) ∪ ({53, 59, 61, 67, 71, 73} : Finset ℕ) ∪ ({79, 83, 89, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ) := by
    decide +kernel
  have hsub : (Icc 5 (Nat.sqrt N)).filter Nat.Prime ⊆ ({5} : Finset ℕ) ∪ ({7} : Finset ℕ) ∪ ({11} : Finset ℕ) ∪ ({13} : Finset ℕ) ∪ ({17, 19} : Finset ℕ) ∪ ({23} : Finset ℕ) ∪ ({29, 31} : Finset ℕ) ∪ ({37, 41, 43, 47} : Finset ℕ) ∪ ({53, 59, 61, 67, 71, 73} : Finset ℕ) ∪ ({79, 83, 89, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ) ∪ ((Ioc 127 511).filter Nat.Prime) ∪ ((Ioc 511 2047).filter Nat.Prime) ∪ (((Icc 5 (Nat.sqrt N)).filter Nat.Prime).filter (fun r => 2047 < r ∧ r ≤ 80 * ⌈Real.log N⌉₊)) ∪ (((Icc 5 (Nat.sqrt N)).filter Nat.Prime).filter (fun r => 80 * ⌈Real.log N⌉₊ < r)) := by
    intro r hr
    rw [mem_filter, mem_Icc] at hr
    obtain ⟨⟨h5, hs⟩, hp⟩ := hr
    have hS : r ∈ (Icc 5 (Nat.sqrt N)).filter Nat.Prime := by
      rw [mem_filter, mem_Icc]; exact ⟨⟨h5, hs⟩, hp⟩
    by_cases h127 : r ≤ 127
    · apply mem_union_left; apply mem_union_left; apply mem_union_left; apply mem_union_left
      exact hsmall (by rw [mem_filter, mem_Icc]; exact ⟨⟨h5, h127⟩, hp⟩)
    by_cases h511 : r ≤ 511
    · apply mem_union_left; apply mem_union_left; apply mem_union_left; apply mem_union_right
      rw [mem_filter, mem_Ioc]; exact ⟨⟨by omega, h511⟩, hp⟩
    by_cases h2047 : r ≤ 2047
    · apply mem_union_left; apply mem_union_left; apply mem_union_right
      rw [mem_filter, mem_Ioc]; exact ⟨⟨by omega, h2047⟩, hp⟩
    by_cases hQ : r ≤ 80 * ⌈Real.log N⌉₊
    · apply mem_union_left; apply mem_union_right
      rw [mem_filter]; exact ⟨hS, by omega, hQ⟩
    · apply mem_union_right
      rw [mem_filter]; exact ⟨hS, by omega⟩
  have hU := sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => h0 r)
  have u14 := sum_union_le_aux (s := ({5} : Finset ℕ) ∪ ({7} : Finset ℕ) ∪ ({11} : Finset ℕ) ∪ ({13} : Finset ℕ) ∪ ({17, 19} : Finset ℕ) ∪ ({23} : Finset ℕ) ∪ ({29, 31} : Finset ℕ) ∪ ({37, 41, 43, 47} : Finset ℕ) ∪ ({53, 59, 61, 67, 71, 73} : Finset ℕ) ∪ ({79, 83, 89, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ) ∪ ((Ioc 127 511).filter Nat.Prime) ∪ ((Ioc 511 2047).filter Nat.Prime) ∪ (((Icc 5 (Nat.sqrt N)).filter Nat.Prime).filter (fun r => 2047 < r ∧ r ≤ 80 * ⌈Real.log N⌉₊))) (t := (((Icc 5 (Nat.sqrt N)).filter Nat.Prime).filter (fun r => 80 * ⌈Real.log N⌉₊ < r))) h0
  have u13 := sum_union_le_aux (s := ({5} : Finset ℕ) ∪ ({7} : Finset ℕ) ∪ ({11} : Finset ℕ) ∪ ({13} : Finset ℕ) ∪ ({17, 19} : Finset ℕ) ∪ ({23} : Finset ℕ) ∪ ({29, 31} : Finset ℕ) ∪ ({37, 41, 43, 47} : Finset ℕ) ∪ ({53, 59, 61, 67, 71, 73} : Finset ℕ) ∪ ({79, 83, 89, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ) ∪ ((Ioc 127 511).filter Nat.Prime) ∪ ((Ioc 511 2047).filter Nat.Prime)) (t := (((Icc 5 (Nat.sqrt N)).filter Nat.Prime).filter (fun r => 2047 < r ∧ r ≤ 80 * ⌈Real.log N⌉₊))) h0
  have u12 := sum_union_le_aux (s := ({5} : Finset ℕ) ∪ ({7} : Finset ℕ) ∪ ({11} : Finset ℕ) ∪ ({13} : Finset ℕ) ∪ ({17, 19} : Finset ℕ) ∪ ({23} : Finset ℕ) ∪ ({29, 31} : Finset ℕ) ∪ ({37, 41, 43, 47} : Finset ℕ) ∪ ({53, 59, 61, 67, 71, 73} : Finset ℕ) ∪ ({79, 83, 89, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ) ∪ ((Ioc 127 511).filter Nat.Prime)) (t := ((Ioc 511 2047).filter Nat.Prime)) h0
  have u11 := sum_union_le_aux (s := ({5} : Finset ℕ) ∪ ({7} : Finset ℕ) ∪ ({11} : Finset ℕ) ∪ ({13} : Finset ℕ) ∪ ({17, 19} : Finset ℕ) ∪ ({23} : Finset ℕ) ∪ ({29, 31} : Finset ℕ) ∪ ({37, 41, 43, 47} : Finset ℕ) ∪ ({53, 59, 61, 67, 71, 73} : Finset ℕ) ∪ ({79, 83, 89, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ)) (t := ((Ioc 127 511).filter Nat.Prime)) h0
  have u10 := sum_union_le_aux (s := ({5} : Finset ℕ) ∪ ({7} : Finset ℕ) ∪ ({11} : Finset ℕ) ∪ ({13} : Finset ℕ) ∪ ({17, 19} : Finset ℕ) ∪ ({23} : Finset ℕ) ∪ ({29, 31} : Finset ℕ) ∪ ({37, 41, 43, 47} : Finset ℕ) ∪ ({53, 59, 61, 67, 71, 73} : Finset ℕ)) (t := ({79, 83, 89, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ)) h0
  have u9 := sum_union_le_aux (s := ({5} : Finset ℕ) ∪ ({7} : Finset ℕ) ∪ ({11} : Finset ℕ) ∪ ({13} : Finset ℕ) ∪ ({17, 19} : Finset ℕ) ∪ ({23} : Finset ℕ) ∪ ({29, 31} : Finset ℕ) ∪ ({37, 41, 43, 47} : Finset ℕ)) (t := ({53, 59, 61, 67, 71, 73} : Finset ℕ)) h0
  have u8 := sum_union_le_aux (s := ({5} : Finset ℕ) ∪ ({7} : Finset ℕ) ∪ ({11} : Finset ℕ) ∪ ({13} : Finset ℕ) ∪ ({17, 19} : Finset ℕ) ∪ ({23} : Finset ℕ) ∪ ({29, 31} : Finset ℕ)) (t := ({37, 41, 43, 47} : Finset ℕ)) h0
  have u7 := sum_union_le_aux (s := ({5} : Finset ℕ) ∪ ({7} : Finset ℕ) ∪ ({11} : Finset ℕ) ∪ ({13} : Finset ℕ) ∪ ({17, 19} : Finset ℕ) ∪ ({23} : Finset ℕ)) (t := ({29, 31} : Finset ℕ)) h0
  have u6 := sum_union_le_aux (s := ({5} : Finset ℕ) ∪ ({7} : Finset ℕ) ∪ ({11} : Finset ℕ) ∪ ({13} : Finset ℕ) ∪ ({17, 19} : Finset ℕ)) (t := ({23} : Finset ℕ)) h0
  have u5 := sum_union_le_aux (s := ({5} : Finset ℕ) ∪ ({7} : Finset ℕ) ∪ ({11} : Finset ℕ) ∪ ({13} : Finset ℕ)) (t := ({17, 19} : Finset ℕ)) h0
  have u4 := sum_union_le_aux (s := ({5} : Finset ℕ) ∪ ({7} : Finset ℕ) ∪ ({11} : Finset ℕ)) (t := ({13} : Finset ℕ)) h0
  have u3 := sum_union_le_aux (s := ({5} : Finset ℕ) ∪ ({7} : Finset ℕ)) (t := ({11} : Finset ℕ)) h0
  have u2 := sum_union_le_aux (s := ({5} : Finset ℕ)) (t := ({7} : Finset ℕ)) h0
  have g_grp_5 := grp_5 N a hN
  have g_grp_7 := grp_7 N a hN
  have g_grp_11 := grp_11 N a hN
  have g_grp_13 := grp_13 N a hN
  have g_grp_17_19 := grp_17_19 N a hN
  have g_grp_23 := grp_23 N a hN
  have g_grp_29_31 := grp_29_31 N a hN
  have g_grp_37_47 := grp_37_47 N a hN
  have g_grp_53_73 := grp_53_73 N a hN
  have g_grp_79_127 := grp_79_127 N a hN
  have g_grp_127_511 := grp_127_511 N a hN
  have g_grp_511_2047 := grp_511_2047 N a hN
  have gQ := grpQ N a hN (((Icc 5 (Nat.sqrt N)).filter Nat.Prime).filter
    (fun r => 2047 < r ∧ r ≤ 80 * ⌈Real.log N⌉₊)) (fun r hr => by
      rw [mem_filter, mem_filter, mem_Icc] at hr; exact ⟨hr.1.2, hr.2.1, hr.2.2⟩)
  have gT := tail12 N a hN (((Icc 5 (Nat.sqrt N)).filter Nat.Prime).filter
    (fun r => 80 * ⌈Real.log N⌉₊ < r)) (fun r hr => by
      rw [mem_filter, mem_filter, mem_Icc] at hr; exact ⟨hr.1.2, hr.2, hr.1.1.2⟩)
  have hS : ∑ r ∈ (Icc 5 (Nat.sqrt N)).filter Nat.Prime, ((D N a r).card : ℝ) ≤
      ∑ r ∈ ({5} : Finset ℕ), ((D N a r).card : ℝ) +
      ∑ r ∈ ({7} : Finset ℕ), ((D N a r).card : ℝ) +
      ∑ r ∈ ({11} : Finset ℕ), ((D N a r).card : ℝ) +
      ∑ r ∈ ({13} : Finset ℕ), ((D N a r).card : ℝ) +
      ∑ r ∈ ({17, 19} : Finset ℕ), ((D N a r).card : ℝ) +
      ∑ r ∈ ({23} : Finset ℕ), ((D N a r).card : ℝ) +
      ∑ r ∈ ({29, 31} : Finset ℕ), ((D N a r).card : ℝ) +
      ∑ r ∈ ({37, 41, 43, 47} : Finset ℕ), ((D N a r).card : ℝ) +
      ∑ r ∈ ({53, 59, 61, 67, 71, 73} : Finset ℕ), ((D N a r).card : ℝ) +
      ∑ r ∈ ({79, 83, 89, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ), ((D N a r).card : ℝ) +
      ∑ r ∈ ((Ioc 127 511).filter Nat.Prime), ((D N a r).card : ℝ) +
      ∑ r ∈ ((Ioc 511 2047).filter Nat.Prime), ((D N a r).card : ℝ) +
      ∑ r ∈ (((Icc 5 (Nat.sqrt N)).filter Nat.Prime).filter (fun r => 2047 < r ∧ r ≤ 80 * ⌈Real.log N⌉₊)), ((D N a r).card : ℝ) +
      ∑ r ∈ (((Icc 5 (Nat.sqrt N)).filter Nat.Prime).filter (fun r => 80 * ⌈Real.log N⌉₊ < r)), ((D N a r).card : ℝ) := by
    linarith
  have hSL := mul_le_mul_of_nonneg_right hS hLpos.le
  simp only [add_mul] at hSL
  linarith

/-- **Odd `N > 10^9`, CONDITIONAL ON `AP12LowerFrom 0.13 (10^9)`.** PROVED from `bad12_le`. -/
theorem dudek_odd_from_1e9_013 (hA : DudekOdd2017.AP12LowerFrom 0.13 (10 ^ 9)) (N : ℕ)
    (hO : Odd N) (hN : 10 ^ 9 < N) :
    ∃ p, p.Prime ∧ p < N ∧ Squarefree (N - p) := by
  by_contra hno
  have hNR : (10 ^ 9 : ℝ) ≤ N := by exact_mod_cast hN.le
  have hL : 20.7 ≤ Real.log N := log_ge_207 hNR
  have hLpos : 0 < Real.log N := by linarith
  obtain ⟨a, ha12, ha⟩ := exists_class12 hO
  have hlow := hA a N ha12 hN.le
  have hc := card_le_sumD ha hno
  have hb := bad12_le N a hNR
  have h1 : 0.13 * (N : ℝ) < ((primesAP N 12 a).card : ℝ) * Real.log N := by
    rwa [div_lt_iff₀ hLpos] at hlow
  have h2 := mul_le_mul_of_nonneg_right hc hLpos.le
  have hNpos : (0 : ℝ) < N := by linarith
  linarith

/-- **Every odd `N ≥ 3` is a prime plus a positive square-free number, CONDITIONAL ON
`DudekOdd2017.AP12LowerFrom 0.13 (10^9)` only.** Below `10^9` the PROVED chain
`U1497DudekAll.sqf_upTo_1e9_split`, above it `dudek_odd_from_1e9_013`. -/
theorem dudek_odd_from_ap12_013 (hA : DudekOdd2017.AP12LowerFrom 0.13 (10 ^ 9)) (N : ℕ)
    (hO : Odd N) (h3 : 3 ≤ N) :
    ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ Squarefree m ∧ N = p + m := by
  rw [← dudekAt_iff]
  by_cases hN : N ≤ 10 ^ 9
  · exact LeanLab.AlmostPrimes.U1497DudekAll.sqf_upTo_1e9_split N h3 hN
  · exact dudek_odd_from_1e9_013 hA N hO (by omega)

end LeanLab.AlmostPrimes.DudekOdd12Rebuilt
