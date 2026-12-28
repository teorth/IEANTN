module

public import Mathlib

/-!
# Primes in a class modulo twelve, counted with logarithmic weights

AI wrote the Lean code. Goldbach is open.

`theta12 a x` is the sum of `log p` over the primes `p ≤ x` in the class `a mod 12`, and
`count12 a x` is their number. `theta12_div_log_le_count12` is Abel summation:
`theta12 a x / log x ≤ count12 a x` for `x ≥ 2`. The lab file also held a cited hypothesis from
Ramaré and Rumely 1996 and two theorems conditional on it; they are not used by this entry and
were removed from this copy.
-/

@[expose] public section

noncomputable section
namespace LeanLab.AlmostPrimes.AP12Theta

open Finset Real MeasureTheory

/-- The sum of log p over primes p at most x in the class a modulo twelve. -/
def theta12 (a : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ Icc 0 ⌊x⌋₊, if p.Prime ∧ p % 12 = a % 12 then log p else 0

/-- The number of primes at most x in the class a modulo twelve. -/
def count12 (a : ℕ) (x : ℝ) : ℝ :=
  (((Icc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 12 = a % 12)).card : ℝ)

/-- The theta sum is nonnegative. -/
lemma theta12_nonneg (a : ℕ) (x : ℝ) : 0 ≤ theta12 a x := by
  apply sum_nonneg
  intro p hp
  split_ifs with h
  · exact log_nonneg (by exact_mod_cast h.1.one_lt.le)
  · exact le_rfl

/-- Abel summation for primes in one class modulo twelve. This is a finite identity. -/
theorem count12_eq_theta_div_log_add_integral (a : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    count12 a x = theta12 a x / log x +
      ∫ t in 2..x, theta12 a t / (t * log t ^ 2) := by
  let c : ℕ → ℝ := fun n => if n.Prime ∧ n % 12 = a % 12 then log n else 0
  have hc0 : c 0 = 0 := by simp [c]
  have hc1 : c 1 = 0 := by simp [c]
  have hs : count12 a x = ∑ n ∈ Icc 0 ⌊x⌋₊, (log n)⁻¹ * c n := by
    simp only [count12, card_eq_sum_ones, sum_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
    apply sum_congr rfl
    intro n hn
    by_cases h : n.Prime ∧ n % 12 = a % 12
    · have hnlog : log (n : ℝ) ≠ 0 :=
        log_ne_zero_of_pos_of_ne_one (by exact_mod_cast h.1.pos)
          (by exact_mod_cast h.1.ne_one)
      simp [c, h, hnlog]
    · simp [c, h]
  rw [hs, sum_mul_eq_sub_integral_mul₁ c (f := fun t : ℝ => (log t)⁻¹) hc0 hc1]
  · rw [← intervalIntegral.integral_of_le hx]
    have hi : (∫ u in 2..x, deriv (fun t : ℝ => (log t)⁻¹) u *
        ∑ n ∈ Icc 0 ⌊u⌋₊, c n) =
        -(∫ u in 2..x, theta12 a u / (u * log u ^ 2)) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro u hu
      simp [theta12, c, field]
    rw [hi]
    simp [theta12, c, div_eq_mul_inv, mul_comm]
  · intro z hz
    have : z ≠ 0 := by linarith [hz.1]
    have : log z ≠ 0 := log_ne_zero_of_pos_of_ne_one (by linarith [hz.1])
      (by linarith [hz.1])
    fun_prop
  · refine ContinuousOn.integrableOn_Icc fun z hz => ContinuousWithinAt.congr ?_
      (fun _ _ => deriv_inv_log_apply) deriv_inv_log_apply
    have : z ≠ 0 := by linarith [hz.1]
    have : log z ^ 2 ≠ 0 := pow_ne_zero 2
      (log_ne_zero_of_pos_of_ne_one (by linarith [hz.1]) (by linarith [hz.1]))
    exact ContinuousAt.continuousWithinAt (by fun_prop)

/-- The remainder in Abel summation is nonnegative. -/
lemma theta12_div_log_le_count12 (a : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    theta12 a x / log x ≤ count12 a x := by
  rw [count12_eq_theta_div_log_add_integral a hx]
  have hi : 0 ≤ ∫ t in 2..x, theta12 a t / (t * log t ^ 2) := by
    apply intervalIntegral.integral_nonneg hx
    intro t ht
    exact div_nonneg (theta12_nonneg a t) (mul_nonneg (by linarith [ht.1]) (sq_nonneg _))
  linarith

end LeanLab.AlmostPrimes.AP12Theta
