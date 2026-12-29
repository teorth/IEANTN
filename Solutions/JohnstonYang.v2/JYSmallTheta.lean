/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import JYDefs

/-!
# Chebyshev's theta function between 59 and 599

It suffices to bound the primorial at the endpoints of a short partition. We compare its
square with powers of two, since the primorial itself would give insufficient resolution
on the interval from 61 to 67.
-/

namespace JY

open Real IEANTN

-- The trial division test is adapted from Teddy Tennant's JohnstonYangCounterexamples.v1/Primes.
/-- Trial division by `d, d + 1, …` for at most `k` steps, stopping once `d * d > n`. -/
private def noDivisorFrom (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, d => n < d * d || (n % d != 0 && noDivisorFrom n k (d + 1))

private theorem noDivisorFrom_iff (n k d : ℕ) :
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

/-- A primality test the kernel can run quickly. -/
private def isPrime (n : ℕ) : Bool := 2 ≤ n && noDivisorFrom n n 2

private theorem isPrime_iff (n : ℕ) : isPrime n = true ↔ n.Prime := by
  rw [isPrime, Bool.and_eq_true, decide_eq_true_eq, noDivisorFrom_iff, Nat.prime_def_le_sqrt]
  refine and_congr_right fun _ ↦ forall_congr' fun m ↦ ?_
  constructor
  · exact fun h hm hsq ↦ h hm (by nlinarith [Nat.le_sqrt.mp hsq]) (Nat.le_sqrt.mp hsq)
  · exact fun h hm _ hsq ↦ h hm (Nat.le_sqrt.mpr hsq)

/-- A structurally recursive primorial for the kernel. -/
private def prim : ℕ → ℕ
  | 0 => 1
  | n + 1 => prim n * (if isPrime (n + 1) then n + 1 else 1)

private theorem prim_eq (n : ℕ) : prim n = primorial n := by
  induction n with
  | zero => exact primorial_zero.symm
  | succ n ih =>
    rw [prim, ih, primorial, primorial, Finset.prod_filter, Finset.prod_filter,
      Finset.prod_range_succ (n := n + 1)]
    simp only [isPrime_iff]

/-- Using `0.693 ≤ log 2 ≤ 0.694`, check `0.79 * b ≤ θ(a)` and `θ(b) ≤ 1.21 * a`. -/
private def bounds (a b : ℕ) : Bool :=
  2 ^ ((1580 * b + 692) / 693) ≤ prim a ^ 2 && prim b ^ 2 ≤ 2 ^ (2420 * a / 694)

private def covers (a : ℕ) : List ℕ → Bool
  | [] => 600 ≤ a
  | b :: bs => bounds a b && covers b bs

private theorem certificate : covers 59
    [61, 67, 72, 77, 83, 94, 100, 105, 117, 135, 147, 160, 178, 198, 231,
     265, 307, 357, 416, 484, 576, 600] = true := by
  decide +kernel

private theorem bounds_sound {a b : ℕ} (hc : bounds a b = true) {x : ℝ}
    (ha : a ≤ x) (hb : x ≤ b) : |Chebyshev.theta x - x| ≤ 0.21 * x := by
  simp only [bounds, Bool.and_eq_true, decide_eq_true_eq, prim_eq] at hc
  let u := (1580 * b + 692) / 693
  let v := 2420 * a / 694
  have hu : 1580 * (b : ℝ) ≤ 693 * (u : ℝ) := by
    exact_mod_cast (show 1580 * b ≤ 693 * u by dsimp [u]; omega)
  have hv : 694 * (v : ℝ) ≤ 2420 * (a : ℝ) := by
    exact_mod_cast (show 694 * v ≤ 2420 * a by dsimp [v]; omega)
  have hlo : log ((2 : ℝ) ^ u) ≤ log ((primorial a : ℝ) ^ 2) :=
    log_le_log (by positivity) (by exact_mod_cast hc.1)
  have hhi : log ((primorial b : ℝ) ^ 2) ≤ log ((2 : ℝ) ^ v) :=
    log_le_log (by have := primorial_pos b; positivity) (by exact_mod_cast hc.2)
  rw [log_pow, log_pow] at hlo hhi
  norm_num only [Nat.cast_ofNat] at hlo hhi
  have hl := Chebyshev.theta_mono ha
  have hr := Chebyshev.theta_mono hb
  rw [Chebyshev.theta_eq_log_primorial (a : ℝ), Nat.floor_natCast] at hl
  rw [Chebyshev.theta_eq_log_primorial (b : ℝ), Nat.floor_natCast] at hr
  have h2l : 0.693 ≤ log 2 := by linarith only [log_two_gt_d9]
  have h2r : log 2 ≤ 0.694 := by linarith only [log_two_lt_d9]
  rw [abs_le]
  constructor
  · linarith only [hb, hu, hlo, hl, mul_le_mul_of_nonneg_left h2l (Nat.cast_nonneg u)]
  · linarith only [ha, hv, hhi, hr, mul_le_mul_of_nonneg_left h2r (Nat.cast_nonneg v)]

private theorem covers_sound {x : ℝ} (hx : x ≤ 599) {a : ℕ} {bs : List ℕ}
    (hc : covers a bs = true) (ha : a ≤ x) : |Chebyshev.theta x - x| ≤ 0.21 * x := by
  induction bs generalizing a with
  | nil =>
    simp only [covers, decide_eq_true_eq] at hc
    have h : (600 : ℝ) ≤ a := by exact_mod_cast hc
    linarith
  | cons b bs ih =>
    rw [covers, Bool.and_eq_true] at hc
    rcases le_total x b with hb | hb
    · exact bounds_sound hc.1 ha hb
    · exact ih hc.2 hb

theorem small_theta {x : ℝ} (h : 59 ≤ x) (hx : x ≤ 599) :
    |Chebyshev.theta x - x| ≤ 0.21 * x :=
  covers_sound hx certificate (by norm_num; exact h)

end JY
