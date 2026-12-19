/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Vocabulary.PrimeCounting
import IEANTN.Vocabulary.Numerics
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic
import LogBounds
import LogIntegral

/-!
# Bitwise Eratosthenes sieve up to `100000` and composable checkpoint verifier

Builds the exact 100,001-bit prime bitmask `primeMask100k` in `O(π(√100000)) = 65` primitive
GMP `Nat.div`/`Nat.lor` operations via geometric-series multiple masks
`((2^(m*p) - 1) / (2^p - 1) - 1) * 2^p`, proves `primeMask100k.testBit n = true ↔ Nat.Prime n`
for all `n ≤ 100000`, and defines a call-by-value composable checkpoint verifier `checkSteps`
that scans `primeMask100k` via bit-sliced words in seconds under `decide +kernel`.
-/

namespace ButheNumericsPiSol

open Real

/-- Fixed-point scale `10^4` for certified `li` upper bounds. -/
def LI_SCALE : ℕ := 10000

/-- All 65 primes `≤ 313` (`317² = 100489 > 100000`). -/
def primes313 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
   89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
   179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
   269, 271, 277, 281, 283, 293, 307, 311, 313]

/-! ### Bitwise geometric-series Eratosthenes sieve -/

/-- Bitmask of multiples `0, p, 2p, ..., (m - 1)*p`. -/
def geomMask (m p : ℕ) : ℕ := (2 ^ (m * p) - 1) / (2 ^ p - 1)

/-- Bitmask of proper multiples `2p, 3p, ..., (N / p) * p` of `p` up to `N`. -/
def multMask (N p : ℕ) : ℕ :=
  forceNat (N / p) fun m ↦
  forceNat ((2 ^ (m * p) - 1) / (2 ^ p - 1)) fun q ↦
  (q - 1) * (2 ^ p)

/-- Bitwise OR of `multMask N p` over a list of primes `ps`. -/
def buildCompMask (N : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | p :: ps, acc =>
      forceNat (acc ||| multMask N p) fun acc' ↦
      buildCompMask N ps acc'

/-- Exact 100,001-bit prime bitmask on `[0, 100000]`. -/
def primeMask100k : ℕ :=
  forceNat (buildCompMask 100000 primes313 3) fun comp ↦
  (2 ^ 100001 - 1) ^^^ comp

private lemma two_pow_sub_one_dvd (m p : ℕ) :
    (2 ^ p - 1) ∣ (2 ^ (m * p) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases ih with ⟨k, hk⟩
    refine ⟨1 + 2 ^ p * k, ?_⟩
    have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (m * p) := Nat.one_le_two_pow
    zify [h1, h2, Nat.one_le_two_pow (n := (m + 1) * p)] at hk ⊢
    rw [Nat.succ_mul, pow_add, mul_comm ((2 : ℤ) ^ (m * p))]
    linear_combination (2 ^ p : ℤ) * hk

private lemma geomMask_succ (m p : ℕ) (hp : 1 ≤ p) :
    geomMask (m + 1) p = 1 + 2 ^ p * geomMask m p := by
  unfold geomMask
  have hd_pos : 0 < 2 ^ p - 1 := by
    have : 2 ≤ 2 ^ p := by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hp
    omega
  have h1 := Nat.mul_div_cancel' (two_pow_sub_one_dvd (m + 1) p)
  have h2 := Nat.mul_div_cancel' (two_pow_sub_one_dvd m p)
  have heq : (2 ^ p - 1) * ((2 ^ ((m + 1) * p) - 1) / (2 ^ p - 1)) =
      (2 ^ p - 1) * (1 + 2 ^ p * ((2 ^ (m * p) - 1) / (2 ^ p - 1))) := by
    rw [h1, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (2 ^ p - 1) (2 ^ p),
      Nat.mul_assoc, h2]
    have hp1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have hm1 : 1 ≤ 2 ^ (m * p) := Nat.one_le_two_pow
    zify [hp1, hm1, Nat.one_le_two_pow (n := (m + 1) * p)]
    rw [Nat.succ_mul, pow_add, mul_comm ((2 : ℤ) ^ (m * p))]
    ring
  exact Nat.eq_of_mul_eq_mul_left hd_pos heq

private lemma geomMask_testBit (m p : ℕ) (hp : 1 ≤ p) :
    ∀ n : ℕ, (geomMask m p).testBit n = true ↔ (p ∣ n ∧ n < m * p) := by
  induction m with
  | zero =>
    intro n; simp [geomMask]
  | succ m ih =>
    intro n
    rw [geomMask_succ m p hp]
    by_cases hn0 : n = 0
    · subst hn0
      have hodd : (1 + 2 ^ p * geomMask m p) % 2 = 1 := by
        have h2 : 2 ∣ 2 ^ p := dvd_pow_self 2 (by omega)
        rcases h2 with ⟨t, ht⟩
        rw [ht, Nat.mul_assoc]; omega
      rw [Nat.testBit_zero]
      simp only [hodd, Nat.dvd_zero, true_and, decide_true, true_iff]
      exact Nat.mul_pos (Nat.succ_pos m) hp
    · by_cases hnp : n < p
      · have hdiv : (1 + 2 ^ p * geomMask m p) / 2 ^ n = 2 ^ (p - n) * geomMask m p := by
          have hpow : 2 ^ p = 2 ^ n * 2 ^ (p - n) := by rw [← Nat.pow_add, Nat.add_sub_of_le hnp.le]
          rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos n)]
          have h1div : 1 / 2 ^ n = 0 := Nat.div_eq_of_lt (by
            have : 2 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 1 ≤ n)
            omega)
          omega
        have heven : (2 ^ (p - n) * geomMask m p) % 2 = 0 := by
          have h2 : 2 ∣ 2 ^ (p - n) := dvd_pow_self 2 (by omega)
          rcases h2 with ⟨t, ht⟩
          rw [ht, Nat.mul_assoc]; omega
        rw [Nat.testBit_eq_decide_div_mod_eq, hdiv, heven]
        simp only [zero_ne_one, decide_false, Bool.false_eq_true, false_iff]
        rintro ⟨hdvd, _⟩
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      · push Not at hnp
        have hdiv : (1 + 2 ^ p * geomMask m p) / 2 ^ n = geomMask m p / 2 ^ (n - p) := by
          have hpow : 2 ^ n = 2 ^ p * 2 ^ (n - p) := by rw [← Nat.pow_add, Nat.add_sub_of_le hnp]
          rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos p)]
          have h1div : 1 / 2 ^ p = 0 := Nat.div_eq_of_lt (by
            have : 2 ≤ 2 ^ p := by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hp
            omega)
          rw [h1div, Nat.zero_add]
        have htb : (1 + 2 ^ p * geomMask m p).testBit n = (geomMask m p).testBit (n - p) := by
          simp only [Nat.testBit_eq_decide_div_mod_eq, hdiv]
        rw [htb, ih (n - p)]
        constructor
        · rintro ⟨hdvd, hlt⟩
          refine ⟨?_, by rw [Nat.succ_mul]; omega⟩
          rcases hdvd with ⟨k, hk⟩
          exact ⟨k + 1, by rw [Nat.mul_succ]; omega⟩
        · rintro ⟨hdvd, hlt⟩
          refine ⟨?_, by rw [Nat.succ_mul] at hlt; omega⟩
          rcases hdvd with ⟨k, hk⟩
          have hk1 : 1 ≤ k := by
            by_contra h0
            have hk0 : k = 0 := by omega
            rw [hk0, Nat.mul_zero] at hk
            omega
          exact ⟨k - 1, by
            have : p * (k - 1) + p = p * k := by
              rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hk1]
            omega⟩

private lemma multMask_testBit {N p n : ℕ} (hp : 2 ≤ p) (hpn : p ≤ N) (hn : n ≤ N) :
    (multMask N p).testBit n = true ↔ (p ∣ n ∧ p < n) := by
  unfold multMask
  simp only [forceNat_eq]
  change ((geomMask (N / p) p - 1) * 2 ^ p).testBit n = true ↔ (p ∣ n ∧ p < n)
  have hm1 : 1 ≤ N / p := Nat.div_pos hpn (by omega)
  have hsub_tb : ∀ k : ℕ, (geomMask (N / p) p - 1).testBit k = true ↔ (0 < k ∧ (geomMask (N / p) p).testBit k = true) := by
    intro k
    have hbit0 : geomMask (N / p) p = 1 + 2 ^ p * geomMask (N / p - 1) p := by
      have : N / p = (N / p - 1) + 1 := by omega
      conv_lhs => rw [this, geomMask_succ _ p (by omega)]
    have hsub_eq : geomMask (N / p) p - 1 = 2 ^ p * geomMask (N / p - 1) p := by omega
    by_cases hk0 : k = 0
    · subst hk0
      rw [hsub_eq, Nat.testBit_zero]
      have h2 : 2 ∣ 2 ^ p := dvd_pow_self 2 (by omega)
      rcases h2 with ⟨t, ht⟩
      have hev : (2 ^ p * geomMask (N / p - 1) p) % 2 = 0 := by rw [ht, Nat.mul_assoc]; omega
      simp [hev]
    · have hdiv_eq : (geomMask (N / p) p - 1) / 2 ^ k = geomMask (N / p) p / 2 ^ k := by
        rw [hsub_eq, hbit0]
        set X := 2 ^ p * geomMask (N / p - 1) p
        have hX_ev : X % 2 = 0 := by
          have h2p : 2 ∣ 2 ^ p := dvd_pow_self 2 (by omega)
          rcases h2p with ⟨t, ht⟩; dsimp [X]; rw [ht, Nat.mul_assoc]; omega
        have h2k_ev : 2 ^ k % 2 = 0 := by
          have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 hk0
          rcases h2k with ⟨t, ht⟩; rw [ht]; omega
        have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
        have h2k_ge2 : 2 ≤ 2 ^ k := by
          simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 1 ≤ k)
        have hrem_ev : (X % 2 ^ k) % 2 = 0 := by
          have hdm := Nat.div_add_mod X (2 ^ k)
          have hmod_mul : (2 ^ k * (X / 2 ^ k)) % 2 = 0 := by
            rw [Nat.mul_mod, h2k_ev]; simp
          have hsum := congr_arg (· % 2) hdm
          rw [Nat.add_mod, hmod_mul, hX_ev] at hsum
          omega
        have hmod_lt : X % 2 ^ k < 2 ^ k := Nat.mod_lt X h2k_pos
        have hlt_sum : 1 + X % 2 ^ k < 2 ^ k := by omega
        have h1_mod : 1 % 2 ^ k = 1 := Nat.mod_eq_of_lt (by omega)
        have h1_div : 1 / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
        rw [Nat.add_div h2k_pos, h1_div, h1_mod]
        simp only [Nat.zero_add, Nat.not_le.mpr hlt_sum, ↓reduceIte, Nat.add_zero]
      simp only [Nat.testBit_eq_decide_div_mod_eq, hdiv_eq]
      constructor
      · intro h; exact ⟨Nat.pos_of_ne_zero hk0, h⟩
      · rintro ⟨_, h⟩; exact h
  by_cases hnp : n < p
  · have hdiv : ((geomMask (N / p) p - 1) * 2 ^ p) / 2 ^ n =
        (geomMask (N / p) p - 1) * 2 ^ (p - n) := by
      have hpow : 2 ^ p = 2 ^ (p - n) * 2 ^ n := by rw [← Nat.pow_add, Nat.sub_add_cancel hnp.le]
      rw [hpow, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos n)]
    have hev : ((geomMask (N / p) p - 1) * 2 ^ (p - n)) % 2 = 0 := by
      have h2 : 2 ∣ 2 ^ (p - n) := dvd_pow_self 2 (by omega)
      rcases h2 with ⟨t, ht⟩
      rw [ht, Nat.mul_comm _ (2 * t), Nat.mul_assoc]; omega
    rw [Nat.testBit_eq_decide_div_mod_eq, hdiv, hev]
    simp only [zero_ne_one, decide_false, Bool.false_eq_true, false_iff]
    omega
  · push Not at hnp
    have hdiv : ((geomMask (N / p) p - 1) * 2 ^ p) / 2 ^ n =
        (geomMask (N / p) p - 1) / 2 ^ (n - p) := by
      have hpow : 2 ^ n = 2 ^ p * 2 ^ (n - p) := by rw [← Nat.pow_add, Nat.add_sub_of_le hnp]
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos p)]
    have htb : ((geomMask (N / p) p - 1) * 2 ^ p).testBit n =
        (geomMask (N / p) p - 1).testBit (n - p) := by
      simp only [Nat.testBit_eq_decide_div_mod_eq, hdiv]
    rw [htb, hsub_tb (n - p), geomMask_testBit (N / p) p (by omega)]
    constructor
    · rintro ⟨hpos, hdvd, _⟩
      refine ⟨?_, by omega⟩
      rcases hdvd with ⟨k, hk⟩
      exact ⟨k + 1, by rw [Nat.mul_succ]; omega⟩
    · rintro ⟨hdvd, hlt⟩
      refine ⟨by omega, ?_, ?_⟩
      · rcases hdvd with ⟨k, hk⟩
        have hk1 : 1 ≤ k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          rw [hk0, Nat.mul_zero] at hk
          omega
        exact ⟨k - 1, by
          have : p * (k - 1) + p = p * k := by
            rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hk1]
          omega⟩
      · have hle_mp : n ≤ (N / p) * p := by
          rcases hdvd with ⟨k, hk⟩
          have hk_le : k ≤ N / p := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; omega)
          have := Nat.mul_le_mul_right p hk_le
          rw [Nat.mul_comm] at hk
          omega
        omega

private lemma buildCompMask_testBit (N : ℕ) (ps : List ℕ) (acc n : ℕ) :
    (buildCompMask N ps acc).testBit n =
      (acc.testBit n || ps.any (fun p ↦ (multMask N p).testBit n)) := by
  induction ps generalizing acc with
  | nil => simp [buildCompMask]
  | cons p ps ih =>
    unfold buildCompMask
    simp only [forceNat_eq, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

/-- Simple trial division up to `√n` used once to certify `primes313` on `[0, 316]`. -/
def noDivFrom (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, d => n < d * d || (n % d != 0 && noDivFrom n k (d + 1))

def isPrimeBasic (n : ℕ) : Bool := 2 ≤ n && noDivFrom n n 2

private lemma noDivFrom_iff (n k d : ℕ) :
    noDivFrom n k d = true ↔ ∀ m, d ≤ m → m < d + k → m * m ≤ n → ¬m ∣ n := by
  induction k generalizing d with
  | zero => simp only [noDivFrom, true_iff]; intro m h1 h2; omega
  | succ k ih =>
    simp only [noDivFrom, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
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

private lemma isPrimeBasic_iff (n : ℕ) : isPrimeBasic n = true ↔ n.Prime := by
  rw [isPrimeBasic, Bool.and_eq_true, decide_eq_true_eq, noDivFrom_iff, Nat.prime_def_le_sqrt]
  refine and_congr_right fun _ ↦ forall_congr' fun m ↦ ?_
  constructor
  · exact fun h hm hsq ↦ h hm (by nlinarith [Nat.le_sqrt.mp hsq]) (Nat.le_sqrt.mp hsq)
  · exact fun h hm _ hsq ↦ h hm (Nat.le_sqrt.mpr hsq)

private lemma primes313_bounds : ∀ p ∈ primes313, 2 ≤ p ∧ p ≤ 100000 := by decide +kernel

private lemma primes313_complete :
    ∀ d ∈ List.range 317, isPrimeBasic d = true → d ∈ primes313 := by
  decide +kernel

private lemma testBit_two_pow_sub_one {m n : ℕ} (h : n < m) :
    (2 ^ m - 1).testBit n = true := by
  have hgeom : 2 ^ m - 1 = geomMask m 1 := by simp [geomMask]
  rw [hgeom, geomMask_testBit m 1 le_rfl n]
  exact ⟨one_dvd n, by simpa using h⟩

/-- Exact characterization of `primeMask100k`: bit `n` is `1` iff `n` is prime (`n ≤ 100000`). -/
theorem primeMask100k_testBit {n : ℕ} (hn : n ≤ 100000) :
    primeMask100k.testBit n = true ↔ n.Prime := by
  unfold primeMask100k
  simp only [forceNat_eq, Nat.testBit_xor, testBit_two_pow_sub_one (by omega : n < 100001),
    Bool.true_xor, Bool.not_eq_true', buildCompMask_testBit]
  have hcomp : (Nat.testBit 3 n || primes313.any (fun p ↦ (multMask 100000 p).testBit n)) = false ↔
      n.Prime := by
    rw [Bool.or_eq_false_iff, List.any_eq_false]
    have h3 : Nat.testBit 3 n = false ↔ 2 ≤ n := by
      rcases n with _ | _ | k
      · decide
      · decide
      · have hdiv : 3 / 2 ^ (k + 2) = 0 := Nat.div_eq_of_lt (by
          have : 4 ≤ 2 ^ (k + 2) := by
            simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 2 ≤ k + 2)
          omega)
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    rw [h3]
    constructor
    · rintro ⟨hn2, hno⟩
      by_contra hnp
      have hpf : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hsq : n.minFac * n.minFac ≤ n := by
        simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
      have hlt317 : n.minFac < 317 := by nlinarith
      have hmem : n.minFac ∈ primes313 :=
        primes313_complete n.minFac (List.mem_range.mpr hlt317) ((isPrimeBasic_iff _).mpr hpf)
      have hpb := primes313_bounds n.minFac hmem
      have hlt_n : n.minFac < n := by nlinarith [hpb.1]
      have htb := (multMask_testBit hpb.1 hpb.2 hn).mpr ⟨Nat.minFac_dvd n, hlt_n⟩
      have hfalse := hno n.minFac hmem
      rw [htb] at hfalse
      exact absurd hfalse (by decide)
    · intro hp
      refine ⟨hp.two_le, fun p hmem ↦ ?_⟩
      have hpb := primes313_bounds p hmem
      cases htb : (multMask 100000 p).testBit n
      · decide
      · exfalso
        obtain ⟨hdvd, hlt⟩ := (multMask_testBit hpb.1 hpb.2 hn).mp htb
        rcases (Nat.dvd_prime hp).mp hdvd with h1 | heq <;> omega
  exact hcomp

/-! ### Bit-sliced call-by-value prime & Chebyshev `θ` scanner -/

/-- Scans `len` bits of `w` starting at index `lo`, accumulating `(pi, th)`. -/
def scanWord : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | _, _, 0, pi, th => (pi, th)
  | w, lo, k + 1, pi, th =>
      forceNat w fun w ↦
      forceNat lo fun lo ↦
      forceNat pi fun pi ↦
      forceNat th fun th ↦
      match Nat.beq (w % 2) 1 with
      | true => scanWord (w / 2) (lo + 1) k (pi + 1) (th + logHiNat lo)
      | false => scanWord (w / 2) (lo + 1) k pi th

/-- Scans `mask` over `[lo, lo + len)` by extracting the `len`-bit slice once. -/
def scanIco (mask lo len pi th : ℕ) : ℕ × ℕ :=
  forceNat ((mask / 2 ^ lo) % 2 ^ len) fun w ↦
  scanWord w lo len pi th

private lemma testBit_div_two_pow_mod (mask lo len i : ℕ) (hi : i < len) :
    ((mask / 2 ^ lo) % 2 ^ len).testBit i = mask.testBit (lo + i) := by
  rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and,
    Nat.testBit_div_two_pow, Nat.add_comm]

private lemma scanWord_spec (w lo len pi th : ℕ)
    (hmatch : ∀ i < len, w.testBit i = primeMask100k.testBit (lo + i))
    (hbound : lo + len ≤ 100001) :
    (scanWord w lo len pi th).1 = pi + ((Finset.Ico lo (lo + len)).filter Nat.Prime).card ∧
    ((th : ℝ) / (LOG_SCALE : ℝ)) +
      ∑ p ∈ (Finset.Ico lo (lo + len)).filter Nat.Prime, Real.log (p : ℝ) ≤
      ((scanWord w lo len pi th).2 : ℝ) / (LOG_SCALE : ℝ) := by
  induction len generalizing w lo pi th with
  | zero =>
    simp [scanWord]
  | succ k ih =>
    have hsplit : Finset.Ico lo (lo + (k + 1)) = insert lo (Finset.Ico (lo + 1) (lo + 1 + k)) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : lo ∉ Finset.Ico (lo + 1) (lo + 1 + k) := by
      simp only [Finset.mem_Ico]; omega
    have hlo_le : lo ≤ 100000 := by omega
    have hmatch' : ∀ i < k, (w / 2).testBit i = primeMask100k.testBit (lo + 1 + i) := by
      intro i hi
      have h1 : (w / 2).testBit i = w.testBit (i + 1) := by
        simpa [Nat.pow_one, Nat.add_comm] using Nat.testBit_div_two_pow (x := w) (i := i) (n := 1)
      rw [h1, hmatch (i + 1) (by omega)]
      congr 1; omega
    have hbit0 : Nat.beq (w % 2) 1 = primeMask100k.testBit lo := by
      have h0 := hmatch 0 (Nat.succ_pos k)
      rw [Nat.add_zero, Nat.testBit_zero] at h0
      rw [← h0]
      rcases Nat.mod_two_eq_zero_or_one w with h | h <;> rw [h] <;> decide
    unfold scanWord
    simp only [forceNat_eq, hbit0]
    cases hp : primeMask100k.testBit lo
    · simp only
      have hnp : ¬ lo.Prime := fun h ↦ by
        have := (primeMask100k_testBit hlo_le).mpr h
        rw [hp] at this; exact absurd this (by decide)
      have hrec := ih (w / 2) (lo + 1) pi th hmatch' (by omega)
      have hfilt : (Finset.Ico lo (lo + (k + 1))).filter Nat.Prime =
          (Finset.Ico (lo + 1) (lo + 1 + k)).filter Nat.Prime := by
        rw [hsplit, Finset.filter_insert]; simp only [hnp, ↓reduceIte]
      rw [hfilt]; exact hrec
    · simp only
      have hprime : lo.Prime := (primeMask100k_testBit hlo_le).mp hp
      have hrec := ih (w / 2) (lo + 1) (pi + 1) (th + logHiNat lo) hmatch' (by omega)
      have hfilt : (Finset.Ico lo (lo + (k + 1))).filter Nat.Prime =
          insert lo ((Finset.Ico (lo + 1) (lo + 1 + k)).filter Nat.Prime) := by
        rw [hsplit, Finset.filter_insert]; simp only [hprime, ↓reduceIte]
      have hnm : lo ∉ (Finset.Ico (lo + 1) (lo + 1 + k)).filter Nat.Prime :=
        fun h ↦ hnotmem (Finset.mem_filter.mp h).1
      rw [hfilt, Finset.card_insert_of_notMem hnm, Finset.sum_insert hnm]
      constructor
      · omega
      · have hlog : Real.log (lo : ℝ) ≤ ((logHiNat lo : ℕ) : ℝ) / (LOG_SCALE : ℝ) :=
          (log_bounds_of_pos (by have := hprime.two_le; omega) (by omega)).2
        have hcast : ((th + logHiNat lo : ℕ) : ℝ) / (LOG_SCALE : ℝ) =
            (th : ℝ) / (LOG_SCALE : ℝ) + ((logHiNat lo : ℕ) : ℝ) / (LOG_SCALE : ℝ) := by
          push_cast; ring
        linarith [hrec.2]

theorem scanIco_spec (lo len pi th : ℕ) (hbound : lo + len ≤ 100001) :
    (scanIco primeMask100k lo len pi th).1 = pi + ((Finset.Ico lo (lo + len)).filter Nat.Prime).card ∧
    ((th : ℝ) / (LOG_SCALE : ℝ)) +
      ∑ p ∈ (Finset.Ico lo (lo + len)).filter Nat.Prime, Real.log (p : ℝ) ≤
      ((scanIco primeMask100k lo len pi th).2 : ℝ) / (LOG_SCALE : ℝ) := by
  unfold scanIco
  simp only [forceNat_eq]
  exact scanWord_spec _ lo len pi th
    (fun i hi ↦ testBit_div_two_pow_mod primeMask100k lo len i hi) hbound

/-- Connect `Finset.Ico 0 (n + 1)` card to `Nat.primeCounting n`. -/
lemma primeCounting_eq_card_Ico (n : ℕ) :
    Nat.primeCounting n = ((Finset.Ico 0 (n + 1)).filter Nat.Prime).card := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, Nat.Ico_zero_eq_range]

/-- Connect `Finset.Ico 0 (n + 1)` log-sum to `Chebyshev.theta (n : ℝ)`. -/
lemma theta_nat_eq_sum_Ico (n : ℕ) :
    Chebyshev.theta (n : ℝ) = ∑ p ∈ (Finset.Ico 0 (n + 1)).filter Nat.Prime, Real.log (p : ℝ) := by
  unfold Chebyshev.theta
  rw [Nat.floor_natCast]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨⟨Nat.zero_le p, Nat.lt_succ_of_le hle⟩, hp⟩
  · rintro ⟨⟨_, hlt⟩, hp⟩
    exact ⟨⟨Nat.pos_of_ne_zero hp.ne_zero, Nat.le_of_lt_succ hlt⟩, hp⟩

/-- Additivity of prime count over adjacent `Ico` intervals. -/
lemma primeCounting_add_Ico {a b : ℕ} (hab : a ≤ b) :
    Nat.primeCounting b = Nat.primeCounting a + ((Finset.Ico (a + 1) (b + 1)).filter Nat.Prime).card := by
  rw [primeCounting_eq_card_Ico b, primeCounting_eq_card_Ico a]
  have hu : Finset.Ico 0 (b + 1) = Finset.Ico 0 (a + 1) ∪ Finset.Ico (a + 1) (b + 1) :=
    (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.succ_le_succ hab)).symm
  have hd : Disjoint ((Finset.Ico 0 (a + 1)).filter Nat.Prime)
      ((Finset.Ico (a + 1) (b + 1)).filter Nat.Prime) :=
    Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_Ico] at hm1 hm2; omega
  rw [hu, Finset.filter_union, Finset.card_union_of_disjoint hd]

/-- Additivity of `Chebyshev.theta` over adjacent `Ico` intervals. -/
lemma theta_nat_add_Ico {a b : ℕ} (hab : a ≤ b) :
    Chebyshev.theta (b : ℝ) = Chebyshev.theta (a : ℝ) +
      ∑ p ∈ (Finset.Ico (a + 1) (b + 1)).filter Nat.Prime, Real.log (p : ℝ) := by
  rw [theta_nat_eq_sum_Ico b, theta_nat_eq_sum_Ico a]
  have hu : Finset.Ico 0 (b + 1) = Finset.Ico 0 (a + 1) ∪ Finset.Ico (a + 1) (b + 1) :=
    (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.succ_le_succ hab)).symm
  have hd : Disjoint ((Finset.Ico 0 (a + 1)).filter Nat.Prime)
      ((Finset.Ico (a + 1) (b + 1)).filter Nat.Prime) :=
    Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_Ico] at hm1 hm2; omega
  rw [hu, Finset.filter_union, Finset.sum_union hd]

/-! ### Composable interval verifier for `[2, 100000]` -/

/-- The target RHS of `ButheNumerics.v1.li_minus_pi_below_1e7`. -/
noncomputable def targetRHS (x : ℝ) : ℝ :=
  IEANTN.margin 0 * (Real.sqrt x / Real.log x *
    (1.95 + 3.9 / Real.log x + 19.5 / (Real.log x) ^ (2 : ℕ)))

/-- Upper bound on `LI_SCALE * (li b - li a)` from convex trapezoid quadrature. -/
def liStepHi (a b : ℕ) : ℕ :=
  forceNat (logLoNat a) fun la ↦
  forceNat (logLoNat b) fun lb ↦
  forceNat (2 * la * lb) fun den ↦
  ((b - a) * LI_SCALE * LOG_SCALE * (la + lb) + den - 1) / den

/-- Exact division-free check that `liHi / LI_SCALE - piA ≤ targetRHS x` for all `x ∈ [a, b]`. -/
def rhsLoCheck (a b liHi piA : ℕ) : Bool :=
  match Nat.ble liHi (piA * LI_SCALE) with
  | true => true
  | false =>
    forceNat (liHi - piA * LI_SCALE) fun diff ↦
    forceNat (sqrtLoNat a) fun s ↦
    forceNat (logHiNat b) fun L ↦
    let S := LOG_SCALE
    Nat.ble (diff * 100 * SQRT_SCALE * L * L * L)
      (LI_SCALE * s * S * (195 * L * L + 390 * S * L + 1950 * S * S))

/-- Tail-recursive composable checkpoint verifier across a list of integer knots. -/
def checkStepsAux (mask : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → Option (ℕ × ℕ × ℕ × ℕ)
  | cur, pi, th, liHi, [] => some (cur, pi, th, liHi)
  | cur, pi, th, liHi, nxt :: rest =>
      forceNat cur fun cur ↦
      forceNat pi fun pi ↦
      forceNat th fun th ↦
      forceNat liHi fun liHi ↦
      if Nat.ble (cur + 1) nxt && Nat.ble nxt 100000 &&
         Nat.ble 1 (logLoNat cur) && Nat.ble 1 (logLoNat nxt) then
        forceNat (liHi + liStepHi cur nxt) fun liHi' ↦
        match rhsLoCheck cur nxt liHi' pi with
        | true =>
          let p := scanIco mask (cur + 1) (nxt - cur) pi th
          checkStepsAux mask nxt p.1 p.2 liHi' rest
        | false => none
      else none

/-- Entry point forcing `primeMask100k` exactly once per shard. -/
def checkSteps (a0 pi0 th0 li0 : ℕ) (ks : List ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  forceNat primeMask100k fun mask ↦
  checkStepsAux mask a0 pi0 th0 li0 ks

private lemma liStepHi_sound {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 100000)
    (hla : 0 < logLoNat a) (hlb : 0 < logLoNat b) :
    IEANTN.li (b : ℝ) - IEANTN.li (a : ℝ) ≤ ((liStepHi a b : ℕ) : ℝ) / (LI_SCALE : ℝ) := by
  have ha_r : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hab_r : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have htrap := li_sub_li_le_trapezoid ha_r hab_r
  have hlogA := (log_bounds_of_pos (by omega : 1 ≤ a) (by omega)).1
  have hlogB := (log_bounds_of_pos (by omega : 1 ≤ b) (by omega)).1
  have hS : (0 : ℝ) < (LOG_SCALE : ℝ) := by norm_num [LOG_SCALE]
  have hLI : (0 : ℝ) < (LI_SCALE : ℝ) := by norm_num [LI_SCALE]
  have hla_r : (0 : ℝ) < (logLoNat a : ℝ) := Nat.cast_pos.mpr hla
  have hlb_r : (0 : ℝ) < (logLoNat b : ℝ) := Nat.cast_pos.mpr hlb
  have hinvA : 1 / Real.log (a : ℝ) ≤ (LOG_SCALE : ℝ) / (logLoNat a : ℝ) := by
    have hpos : (0 : ℝ) < (logLoNat a : ℝ) / (LOG_SCALE : ℝ) := div_pos hla_r hS
    calc 1 / Real.log (a : ℝ) ≤ 1 / ((logLoNat a : ℝ) / (LOG_SCALE : ℝ)) :=
          one_div_le_one_div_of_le hpos hlogA
      _ = (LOG_SCALE : ℝ) / (logLoNat a : ℝ) := by field_simp [hla_r.ne', hS.ne']
  have hinvB : 1 / Real.log (b : ℝ) ≤ (LOG_SCALE : ℝ) / (logLoNat b : ℝ) := by
    have hpos : (0 : ℝ) < (logLoNat b : ℝ) / (LOG_SCALE : ℝ) := div_pos hlb_r hS
    calc 1 / Real.log (b : ℝ) ≤ 1 / ((logLoNat b : ℝ) / (LOG_SCALE : ℝ)) :=
          one_div_le_one_div_of_le hpos hlogB
      _ = (LOG_SCALE : ℝ) / (logLoNat b : ℝ) := by field_simp [hlb_r.ne', hS.ne']
  have hba_nn : (0 : ℝ) ≤ ((b : ℝ) - (a : ℝ)) / 2 := by linarith
  have hstep1 : ((b : ℝ) - (a : ℝ)) / 2 * (1 / Real.log (a : ℝ) + 1 / Real.log (b : ℝ)) ≤
      ((b : ℝ) - (a : ℝ)) / 2 * ((LOG_SCALE : ℝ) / (logLoNat a : ℝ) + (LOG_SCALE : ℝ) / (logLoNat b : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hba_nn
  have hden_pos : 0 < 2 * logLoNat a * logLoNat b :=
    Nat.mul_pos (Nat.mul_pos (by decide) hla) hlb
  have hceil := real_div_le_nat_ceil
    ((b - a) * LI_SCALE * LOG_SCALE * (logLoNat a + logLoNat b))
    (2 * logLoNat a * logLoNat b) hden_pos
  have hba_cast : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab
  have halg : ((b : ℝ) - (a : ℝ)) / 2 *
      ((LOG_SCALE : ℝ) / (logLoNat a : ℝ) + (LOG_SCALE : ℝ) / (logLoNat b : ℝ)) =
      ((((b - a) * LI_SCALE * LOG_SCALE * (logLoNat a + logLoNat b) : ℕ) : ℝ) /
        ((2 * logLoNat a * logLoNat b : ℕ) : ℝ)) / (LI_SCALE : ℝ) := by
    push_cast [hba_cast]
    field_simp [hla_r.ne', hlb_r.ne', hLI.ne']
    ring
  have hdiv : ((((b - a) * LI_SCALE * LOG_SCALE * (logLoNat a + logLoNat b) : ℕ) : ℝ) /
        ((2 * logLoNat a * logLoNat b : ℕ) : ℝ)) / (LI_SCALE : ℝ) ≤
      ((liStepHi a b : ℕ) : ℝ) / (LI_SCALE : ℝ) :=
    div_le_div_of_nonneg_right (by simpa [liStepHi, forceNat_eq] using hceil) hLI.le
  linarith

private lemma rhsLoCheck_sound {a b liHi piA : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 100000)
    (hchk : rhsLoCheck a b liHi piA = true) :
    ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ (b : ℝ) →
      (liHi : ℝ) / (LI_SCALE : ℝ) - (piA : ℝ) ≤ targetRHS x := by
  intro x hax hxb
  have hx2 : (2 : ℝ) ≤ x := le_trans (by exact_mod_cast ha) hax
  have hx1 : (1 : ℝ) < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hrhs_nn : 0 ≤ targetRHS x := by
    unfold targetRHS IEANTN.margin
    positivity
  unfold rhsLoCheck at hchk
  cases hle : Nat.ble liHi (piA * LI_SCALE)
  · simp only [hle, forceNat_eq] at hchk
    have hgt_nat : piA * LI_SCALE < liHi := (ble_false_iff _ _).mp hle
    have hchk_nat := Nat.ble_eq.mp hchk
    have hsq_le : ((sqrtLoNat a : ℕ) : ℝ) / (SQRT_SCALE : ℝ) ≤ Real.sqrt x :=
      (sqrtLoNat_le (by omega)).trans (Real.sqrt_le_sqrt hax)
    have hlog_le : Real.log x ≤ ((logHiNat b : ℕ) : ℝ) / (LOG_SCALE : ℝ) :=
      (Real.log_le_log (by linarith) hxb).trans (log_bounds_of_pos (by omega : 1 ≤ b) (by omega)).2
    have hL_pos : (0 : ℝ) < (logHiNat b : ℝ) := by
      have hS : (0 : ℝ) < (LOG_SCALE : ℝ) := by norm_num [LOG_SCALE]
      have : 0 < ((logHiNat b : ℕ) : ℝ) / (LOG_SCALE : ℝ) := lt_of_lt_of_le hlogx_pos hlog_le
      exact (div_pos_iff_of_pos_right hS).mp this
    set L : ℝ := (logHiNat b : ℝ)
    set S : ℝ := (LOG_SCALE : ℝ)
    set s : ℝ := (sqrtLoNat a : ℝ)
    have hS_pos : 0 < S := by norm_num [S, LOG_SCALE]
    have hSQ_pos : (0 : ℝ) < (SQRT_SCALE : ℝ) := by norm_num [SQRT_SCALE]
    have hLI_pos : (0 : ℝ) < (LI_SCALE : ℝ) := by norm_num [LI_SCALE]
    have hLS_pos : 0 < L / S := div_pos hL_pos hS_pos
    have hinv_le : 1 / (L / S) ≤ 1 / Real.log x := one_div_le_one_div_of_le hlogx_pos hlog_le
    have hinv2_le : 1 / (L / S) ^ 2 ≤ 1 / Real.log x ^ 2 :=
      one_div_le_one_div_of_le (pow_pos hlogx_pos 2) (pow_le_pow_left₀ hlogx_pos.le hlog_le 2)
    have hbrack : 1.95 + 3.9 / (L / S) + 19.5 / (L / S) ^ 2 ≤
        1.95 + 3.9 / Real.log x + 19.5 / Real.log x ^ 2 := by
      have h1 : 3.9 / (L / S) ≤ 3.9 / Real.log x := by
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv_le (by norm_num : (0 : ℝ) ≤ 3.9)
      have h2 : 19.5 / (L / S) ^ 2 ≤ 19.5 / Real.log x ^ 2 := by
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv2_le (by norm_num : (0 : ℝ) ≤ 19.5)
      linarith
    have hfac_le : (s / (SQRT_SCALE : ℝ)) / (L / S) ≤ Real.sqrt x / Real.log x := by
      calc (s / (SQRT_SCALE : ℝ)) / (L / S)
          ≤ Real.sqrt x / (L / S) := div_le_div_of_nonneg_right hsq_le hLS_pos.le
        _ ≤ Real.sqrt x / Real.log x := by
            simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv_le (Real.sqrt_nonneg x)
    have hrhs_ge : (s / (SQRT_SCALE : ℝ)) / (L / S) *
        (1.95 + 3.9 / (L / S) + 19.5 / (L / S) ^ 2) ≤ targetRHS x := by
      unfold targetRHS IEANTN.margin
      simp only [pow_zero, one_mul]
      have hbrack_nn : 0 ≤ 1.95 + 3.9 / (L / S) + 19.5 / (L / S) ^ 2 := by
        have h1 : 0 ≤ 3.9 / (L / S) := div_nonneg (by norm_num) hLS_pos.le
        have h2 : 0 ≤ 19.5 / (L / S) ^ 2 := div_nonneg (by norm_num) (pow_nonneg hLS_pos.le 2)
        linarith
      have hfac_nn : 0 ≤ Real.sqrt x / Real.log x := div_nonneg (Real.sqrt_nonneg x) hlogx_pos.le
      exact mul_le_mul hfac_le hbrack hbrack_nn hfac_nn
    have hchk_r : (((liHi - piA * LI_SCALE : ℕ) : ℝ)) * 100 * (SQRT_SCALE : ℝ) * L * L * L ≤
        (LI_SCALE : ℝ) * s * S * (195 * L * L + 390 * S * L + 1950 * S * S) := by
      dsimp only [L, S, s]
      exact_mod_cast hchk_nat
    have hdiff_cast : ((liHi - piA * LI_SCALE : ℕ) : ℝ) = (liHi : ℝ) - (piA : ℝ) * (LI_SCALE : ℝ) := by
      have h1 := Nat.cast_sub (R := ℝ) hgt_nat.le
      push_cast at h1; exact h1
    rw [hdiff_cast] at hchk_r
    have hstep_le : (liHi : ℝ) / (LI_SCALE : ℝ) - (piA : ℝ) ≤
        (s / (SQRT_SCALE : ℝ)) / (L / S) * (1.95 + 3.9 / (L / S) + 19.5 / (L / S) ^ 2) := by
      have hden_pos : 0 < 100 * (LI_SCALE : ℝ) * (SQRT_SCALE : ℝ) * L ^ 3 :=
        mul_pos (mul_pos (mul_pos (by norm_num) hLI_pos) hSQ_pos) (pow_pos hL_pos 3)
      rw [← sub_nonneg]
      have heq : (s / (SQRT_SCALE : ℝ)) / (L / S) * (1.95 + 3.9 / (L / S) + 19.5 / (L / S) ^ 2) -
          ((liHi : ℝ) / (LI_SCALE : ℝ) - (piA : ℝ)) =
          ((LI_SCALE : ℝ) * s * S * (195 * L * L + 390 * S * L + 1950 * S * S) -
           ((liHi : ℝ) - (piA : ℝ) * (LI_SCALE : ℝ)) * 100 * (SQRT_SCALE : ℝ) * L * L * L) /
          (100 * (LI_SCALE : ℝ) * (SQRT_SCALE : ℝ) * L ^ 3) := by
        field_simp [hLI_pos.ne', hSQ_pos.ne', hS_pos.ne', hL_pos.ne']
        ring
      rw [heq]
      exact div_nonneg (by linarith) hden_pos.le
    linarith
  · have hle_nat := Nat.ble_eq.mp hle
    have hle_r : (liHi : ℝ) ≤ (piA : ℝ) * (LI_SCALE : ℝ) := by exact_mod_cast hle_nat
    have hLI : (0 : ℝ) < (LI_SCALE : ℝ) := by norm_num [LI_SCALE]
    have hneg : (liHi : ℝ) / (LI_SCALE : ℝ) - (piA : ℝ) ≤ 0 := by
      rw [sub_nonpos, div_le_iff₀ hLI]; linarith
    linarith

/-- Soundness of the composable checkpoint verifier `checkSteps`. -/
theorem checkSteps_sound {a0 pi0 th0 li0 aEnd piEnd thEnd liEnd : ℕ} {ks : List ℕ}
    (hres : checkSteps a0 pi0 th0 li0 ks = some (aEnd, piEnd, thEnd, liEnd))
    (ha0 : 2 ≤ a0) (ha0_le : a0 ≤ 100000)
    (hpi0 : pi0 = Nat.primeCounting a0)
    (hth0 : Chebyshev.theta (a0 : ℝ) ≤ (th0 : ℝ) / (LOG_SCALE : ℝ))
    (hli0 : IEANTN.li (a0 : ℝ) ≤ (li0 : ℝ) / (LI_SCALE : ℝ)) :
    a0 ≤ aEnd ∧ aEnd ≤ 100000 ∧
    piEnd = Nat.primeCounting aEnd ∧
    Chebyshev.theta (aEnd : ℝ) ≤ (thEnd : ℝ) / (LOG_SCALE : ℝ) ∧
    IEANTN.li (aEnd : ℝ) ≤ (liEnd : ℝ) / (LI_SCALE : ℝ) ∧
    (a0 < aEnd → ∀ x : ℝ, (a0 : ℝ) ≤ x → x ≤ (aEnd : ℝ) →
      IEANTN.li x - IEANTN.primeCounting x ≤ targetRHS x) := by
  unfold checkSteps at hres
  rw [forceNat_eq] at hres
  induction ks generalizing a0 pi0 th0 li0 with
  | nil =>
    simp only [checkStepsAux, Option.some.injEq, Prod.mk.injEq] at hres
    rcases hres with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨le_rfl, ha0_le, hpi0, hth0, hli0, fun h ↦ absurd h (lt_irrefl _)⟩
  | cons nxt rest ih =>
    unfold checkStepsAux at hres
    simp only [forceNat_eq] at hres
    split_ifs at hres with hcond
    cases hchk : rhsLoCheck a0 nxt (li0 + liStepHi a0 nxt) pi0
    · rw [hchk] at hres; cases hres
    · rw [hchk] at hres
      dsimp only at hres
      simp only [Bool.and_eq_true, Nat.ble_eq] at hcond
      rcases hcond with ⟨⟨⟨hlt, hle100⟩, hla⟩, hlb⟩
      have hli_step := liStepHi_sound ha0 (by omega) hle100 (by omega) (by omega)
      have hli_nxt : IEANTN.li (nxt : ℝ) ≤ ((li0 + liStepHi a0 nxt : ℕ) : ℝ) / (LI_SCALE : ℝ) := by
        have hcast : ((li0 + liStepHi a0 nxt : ℕ) : ℝ) / (LI_SCALE : ℝ) =
            (li0 : ℝ) / (LI_SCALE : ℝ) + ((liStepHi a0 nxt : ℕ) : ℝ) / (LI_SCALE : ℝ) := by
          push_cast; ring
        linarith
      have hscan := scanIco_spec (a0 + 1) (nxt - a0) pi0 th0 (by omega)
      have hadd_eq : a0 + 1 + (nxt - a0) = nxt + 1 := by omega
      rw [hadd_eq] at hscan
      have hpi_nxt : (scanIco primeMask100k (a0 + 1) (nxt - a0) pi0 th0).1 = Nat.primeCounting nxt := by
        rw [hscan.1, hpi0, ← primeCounting_add_Ico (a := a0) (b := nxt) (by omega)]
      have hth_nxt : Chebyshev.theta (nxt : ℝ) ≤
          ((scanIco primeMask100k (a0 + 1) (nxt - a0) pi0 th0).2 : ℝ) / (LOG_SCALE : ℝ) := by
        rw [theta_nat_add_Ico (a := a0) (b := nxt) (by omega)]
        linarith [hscan.2]
      have hrec := ih hres (by omega) hle100 hpi_nxt hth_nxt hli_nxt
      have hstep_cov : ∀ x : ℝ, (a0 : ℝ) ≤ x → x ≤ (nxt : ℝ) →
          IEANTN.li x - IEANTN.primeCounting x ≤ targetRHS x := by
        intro x hax hxn
        have hli_x : IEANTN.li x ≤ ((li0 + liStepHi a0 nxt : ℕ) : ℝ) / (LI_SCALE : ℝ) :=
          (li_mono (le_trans (by exact_mod_cast ha0) hax) hxn).trans hli_nxt
        have hpi_x : (pi0 : ℝ) ≤ IEANTN.primeCounting x := by
          unfold IEANTN.primeCounting
          rw [hpi0]
          exact_mod_cast Nat.monotone_primeCounting (Nat.le_floor hax)
        have hrhs := rhsLoCheck_sound ha0 (by omega) hle100 hchk x hax hxn
        linarith
      refine ⟨le_trans (by omega) hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_⟩
      intro _ x hax hxe
      by_cases hxn : x ≤ (nxt : ℝ)
      · exact hstep_cov x hax hxn
      · push Not at hxn
        have hlt_end : nxt < aEnd := by
          by_contra hge
          have heq : aEnd = nxt := by omega
          rw [heq] at hxe
          linarith
        exact hrec.2.2.2.2.2 hlt_end x hxn.le hxe

end ButheNumericsPiSol
