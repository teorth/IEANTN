/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Kernel-checked primality, `π(1500)`, and `θ` certificates for `ButheTheorem2Pi.v1`

Provides:
* `primeCounting_1500 : Nat.primeCounting 1500 = 239`;
* `primorial_1500_sq_le : primorial 1500 ^ 2 ≤ 2 ^ 4219`, giving `θ(1500) ≤ (4219 / 2) * log 2`;
* `theta_tail_bounds`: eight small primorial upper bounds at `3, 5, 7, 11, 16, 28, 62, 244`;
* `theta_le_990_on_Icc`: `Chebyshev.theta u ≤ 0.990 * u` for all `u ∈ [3162, 3800]`, certified in
  a single tail-recursive kernel pass across 26 steps of width ≤ 25.

All finite checks run in the Lean kernel (`decide +kernel`) with zero `native_decide` and only
standard axioms.
-/

namespace ButheTheorem2PiSol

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

theorem primeCounting_1500 : Nat.primeCounting 1500 = 239 := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, filter_prime]
  decide +kernel

theorem primorial_1500_sq_le : primorial 1500 ^ 2 ≤ 2 ^ 4219 := by
  rw [← primRange_zero_eq_primorial]
  decide +kernel

theorem theta_1500_le : Chebyshev.theta 1500 ≤ (4219 : ℝ) / 2 * log 2 := by
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_ofNat]
  have hp : (0 : ℝ) < (primorial 1500 : ℝ) := by exact_mod_cast primorial_pos 1500
  have hsq : ((primorial 1500 : ℝ)) ^ 2 ≤ (2 : ℝ) ^ (4219 : ℕ) := by
    exact_mod_cast primorial_1500_sq_le
  have hlog : log ((primorial 1500 : ℝ) ^ 2) ≤ log ((2 : ℝ) ^ (4219 : ℕ)) :=
    log_le_log (by positivity) hsq
  rw [log_pow, log_pow] at hlog
  push_cast at hlog
  linarith

private lemma theta_of_primorial_le {n k : ℕ} (h : primorial n ≤ 2 ^ k) :
    Chebyshev.theta (n : ℝ) ≤ (k : ℝ) * log 2 := by
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
  have hp : (0 : ℝ) < (primorial n : ℝ) := by exact_mod_cast primorial_pos n
  calc log (primorial n : ℝ) ≤ log ((2 : ℝ) ^ k) :=
        log_le_log hp (by exact_mod_cast h)
    _ = (k : ℝ) * log 2 := by rw [log_pow]

private lemma theta_le_of_le_nat {x : ℝ} {n k : ℕ} (hx : x ≤ (n : ℝ)) (h : primorial n ≤ 2 ^ k) :
    Chebyshev.theta x ≤ (k : ℝ) * log 2 :=
  (Chebyshev.theta_mono hx).trans (theta_of_primorial_le h)

theorem primorial_244_le : primorial 244 ≤ 2 ^ 327 := by
  rw [← primRange_zero_eq_primorial]; decide +kernel

theorem primorial_62_le : primorial 62 ≤ 2 ^ 77 := by
  rw [← primRange_zero_eq_primorial]; decide +kernel

theorem primorial_28_le : primorial 28 ≤ 2 ^ 28 := by
  rw [← primRange_zero_eq_primorial]; decide +kernel

theorem primorial_16_le : primorial 16 ≤ 2 ^ 15 := by
  rw [← primRange_zero_eq_primorial]; decide +kernel

theorem primorial_11_le : primorial 11 ≤ 2 ^ 12 := by
  rw [← primRange_zero_eq_primorial]; decide +kernel

theorem primorial_7_le : primorial 7 ≤ 2 ^ 8 := by
  rw [← primRange_zero_eq_primorial]; decide +kernel

theorem primorial_5_le : primorial 5 ≤ 2 ^ 5 := by
  rw [← primRange_zero_eq_primorial]; decide +kernel

theorem primorial_3_le : primorial 3 ≤ 2 ^ 3 := by
  rw [← primRange_zero_eq_primorial]; decide +kernel

theorem theta_le_of_le_244 {x : ℝ} (hx : x ≤ 244) : Chebyshev.theta x ≤ 327 * log 2 :=
  show Chebyshev.theta x ≤ ((327 : ℕ) : ℝ) * log 2 from
    theta_le_of_le_nat (n := 244) (k := 327) (by exact_mod_cast hx) primorial_244_le

theorem theta_le_of_le_62 {x : ℝ} (hx : x ≤ 62) : Chebyshev.theta x ≤ 77 * log 2 :=
  theta_le_of_le_nat (by norm_num; exact hx) primorial_62_le

theorem theta_le_of_le_28 {x : ℝ} (hx : x ≤ 28) : Chebyshev.theta x ≤ 28 * log 2 :=
  theta_le_of_le_nat (by norm_num; exact hx) primorial_28_le

theorem theta_le_of_le_16 {x : ℝ} (hx : x ≤ 16) : Chebyshev.theta x ≤ 15 * log 2 :=
  theta_le_of_le_nat (by norm_num; exact hx) primorial_16_le

theorem theta_le_of_le_11 {x : ℝ} (hx : x ≤ 11) : Chebyshev.theta x ≤ 12 * log 2 :=
  theta_le_of_le_nat (by norm_num; exact hx) primorial_11_le

theorem theta_le_of_le_7 {x : ℝ} (hx : x ≤ 7) : Chebyshev.theta x ≤ 8 * log 2 :=
  theta_le_of_le_nat (by norm_num; exact hx) primorial_7_le

theorem theta_le_of_le_5 {x : ℝ} (hx : x ≤ 5) : Chebyshev.theta x ≤ 5 * log 2 :=
  theta_le_of_le_nat (by norm_num; exact hx) primorial_5_le

theorem theta_le_of_le_3 {x : ℝ} (hx : x ≤ 3) : Chebyshev.theta x ≤ 3 * log 2 :=
  theta_le_of_le_nat (by norm_num; exact hx) primorial_3_le

/-! ### Single-pass kernel certificate for `θ(u) ≤ 0.990 * u` on `[3162, 3800]` -/

/-- Check a chain of consecutive intervals `[lo, hi]` with bit-length upper bounds `k`:
verifies in one pass that `primorial hi ≤ 2 ^ k` and `k * 6931471808 ≤ 9900000000 * lo`. -/
def checkThetaChain (cur : ℕ) (acc : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (lo, hi, k) :: rest =>
    let acc' := primRange cur (hi + 1) acc
    (cur ≤ hi + 1) && (acc' ≤ 2 ^ k) &&
      (k * 6931471808 ≤ 9900000000 * lo) &&
      checkThetaChain (hi + 1) acc' rest

theorem checkThetaChain_sound (cur acc : ℕ) (steps : List (ℕ × ℕ × ℕ))
    (hacc : acc = primRange 0 cur 1)
    (hchk : checkThetaChain cur acc steps = true) :
    ∀ s ∈ steps, primorial s.2.1 ≤ 2 ^ s.2.2 ∧ s.2.2 * 6931471808 ≤ 9900000000 * s.1 := by
  induction steps generalizing cur acc with
  | nil => intro s hs; simp at hs
  | cons hd tl ih =>
    rcases hd with ⟨lo, hi, k⟩
    simp only [checkThetaChain, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hle, hpow⟩, hrat⟩, htl⟩
    have hacc' : primRange cur (hi + 1) acc = primRange 0 (hi + 1) 1 := by
      rw [hacc, primRange_eq cur (hi + 1) _ hle, primRange_eq 0 cur 1 (Nat.zero_le _),
        primRange_eq 0 (hi + 1) 1 (Nat.zero_le _), one_mul, one_mul]
      have hU : (Finset.Ico 0 cur).filter (isPrime · = true) ∪
          (Finset.Ico cur (hi + 1)).filter (isPrime · = true) =
          (Finset.Ico 0 (hi + 1)).filter (isPrime · = true) := by
        rw [← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le cur) hle]
      have hD : Disjoint ((Finset.Ico 0 cur).filter (isPrime · = true))
          ((Finset.Ico cur (hi + 1)).filter (isPrime · = true)) :=
        Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive 0 cur (hi + 1))
      rw [← hU, Finset.prod_union hD]
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hmem
    · refine ⟨?_, hrat⟩
      rw [← primRange_zero_eq_primorial, ← hacc']
      exact hpow
    · exact ih (hi + 1) (primRange cur (hi + 1) acc) hacc' htl s hmem

def thetaSteps : List (ℕ × ℕ × ℕ) :=
  [(3162, 3187, 4474), (3187, 3212, 4509), (3212, 3237, 4544), (3237, 3262, 4591),
   (3262, 3287, 4603), (3287, 3312, 4638), (3312, 3337, 4696), (3337, 3362, 4743),
   (3362, 3387, 4767), (3387, 3412, 4802), (3412, 3437, 4825), (3437, 3462, 4860),
   (3462, 3487, 4896), (3487, 3512, 4931), (3512, 3537, 4978), (3537, 3562, 5037),
   (3562, 3587, 5073), (3587, 3612, 5096), (3612, 3637, 5155), (3637, 3662, 5179),
   (3662, 3687, 5215), (3687, 3712, 5262), (3712, 3737, 5298), (3737, 3762, 5321),
   (3762, 3787, 5357), (3787, 3800, 5381)]

theorem checkThetaSteps : checkThetaChain 0 1 thetaSteps = true := by
  decide +kernel

/-- Verify that a non-empty list of intervals `[lo, hi]` forms a contiguous chain from `a` to `b`. -/
def isContiguousChain (a b : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => false
  | [(lo, hi, _)] => (a == lo) && (hi == b) && (lo ≤ hi)
  | (lo, hi, _) :: rest => (a == lo) && (lo ≤ hi) && isContiguousChain hi b rest

theorem mem_of_isContiguousChain {a b : ℕ} {steps : List (ℕ × ℕ × ℕ)}
    (hchain : isContiguousChain a b steps = true)
    {u : ℝ} (h1 : (a : ℝ) ≤ u) (h2 : u ≤ (b : ℝ)) :
    ∃ s ∈ steps, (s.1 : ℝ) ≤ u ∧ u ≤ (s.2.1 : ℝ) := by
  induction steps generalizing a with
  | nil => simp [isContiguousChain] at hchain
  | cons hd tl ih =>
    rcases hd with ⟨lo, hi, k⟩
    cases tl with
    | nil =>
      simp only [isContiguousChain, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchain
      rcases hchain with ⟨⟨rfl, rfl⟩, _⟩
      exact ⟨(a, hi, k), List.mem_cons_self .., h1, h2⟩
    | cons hd2 tl2 =>
      simp only [isContiguousChain, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchain
      rcases hchain with ⟨⟨rfl, _⟩, htl⟩
      rcases le_or_gt u (hi : ℝ) with hle | hgt
      · exact ⟨(a, hi, k), List.mem_cons_self .., h1, hle⟩
      · obtain ⟨s, hs, hlo, hhi⟩ := ih htl hgt.le
        exact ⟨s, List.mem_cons_of_mem _ hs, hlo, hhi⟩

theorem thetaSteps_contiguous : isContiguousChain 3162 3800 thetaSteps = true := by
  decide

theorem theta_le_990_on_Icc {u : ℝ} (h1 : (3162 : ℝ) ≤ u) (h2 : u ≤ 3800) :
    Chebyshev.theta u ≤ 0.990 * u := by
  obtain ⟨⟨lo, hi, k⟩, hmem, hlo, hhi⟩ :=
    mem_of_isContiguousChain thetaSteps_contiguous (by norm_num; exact h1) (by norm_num; exact h2)
  have hsound := checkThetaChain_sound 0 1 thetaSteps (by unfold primRange; simp) checkThetaSteps
    (lo, hi, k) hmem
  have hth : Chebyshev.theta u ≤ (k : ℝ) * log 2 := theta_le_of_le_nat hhi hsound.1
  have hrat : (k : ℝ) * 6931471808 ≤ 9900000000 * (lo : ℝ) := by exact_mod_cast hsound.2
  have hl2 : log 2 < 0.6931471808 := log_two_lt_d9
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  calc Chebyshev.theta u ≤ (k : ℝ) * log 2 := hth
    _ ≤ (k : ℝ) * 0.6931471808 := by nlinarith
    _ ≤ 0.990 * (lo : ℝ) := by linarith
    _ ≤ 0.990 * u := by linarith

end ButheTheorem2PiSol
