/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Solution.Error
import Solution.Mellin
import Solution.Divisor
import Solution.Origin

/-! # Weighted Chebyshev cancellation

`weighted_cancellation` turns the weighted discrepancy for `ψ` into a quadrature
error. The only hypotheses on the kernel are integrability and the derivative
formula on the open interval. Neither endpoint value of `P` matters.
-/

noncomputable section
open Finset MeasureTheory intervalIntegral
open scoped ArithmeticFunction
namespace Cancel

theorem continuousOn_W : ContinuousOn W (Set.Icc 0 1) := by
  intro s hs
  rcases hs.1.eq_or_lt with rfl | h
  · exact continuousWithinAt_W_zero.mono Set.Icc_subset_Ici_self
  exact (continuousAt_W h).continuousWithinAt

variable {P : ℝ → ℝ} {z : ℝ}

theorem integral_P_linear (hint : IntervalIntegrable P volume 0 1)
    (hder : ∀ s ∈ Set.Ioo 0 1, HasDerivAt W (P s) s) (z : ℝ) :
    (∫ s in (0 : ℝ)..1, P s * (z*s)) = z/20 := by
  have h := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := 0) (b := 1)
    (u := W) (v := fun s => z*s) (u' := P) (v' := fun _ => z)
    (by rw [Set.uIcc_of_le zero_le_one]; exact continuousOn_W) (by fun_prop)
    (by simpa using hder) (by intro x _; simpa using (hasDerivAt_id' x).const_mul z)
    hint intervalIntegrable_const
  rw [intervalIntegral.integral_mul_const, integral_W continuousOn_W, W_one] at h
  linarith

private def jump (P : ℝ → ℝ) (z : ℝ) (d : ℕ) :=
  (Set.Ici ((d : ℝ) / z)).indicator (fun s => Λ d * P s)

private theorem sum_jump (P : ℝ → ℝ) (hz : 0 < z) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    P s * Chebyshev.psi (z*s) = ∑ d ∈ Icc 1 ⌊z⌋₊, jump P z d s := by
  have hsz : 0 ≤ z*s := mul_nonneg hz.le hs.1
  have hfilter : (Icc 1 ⌊z⌋₊).filter (fun d : ℕ => (d : ℝ)/z ≤ s) = Ioc 0 ⌊z*s⌋₊ := by
    ext d
    simp only [mem_filter, mem_Icc, mem_Ioc, div_le_iff₀ hz, mul_comm s z,
      ← Nat.le_floor_iff hsz]
    have hle : ⌊z*s⌋₊ ≤ ⌊z⌋₊ := Nat.floor_mono (mul_le_of_le_one_right hz.le hs.2)
    omega
  rw [Chebyshev.psi, ← hfilter, mul_comm, sum_mul, sum_filter]
  simp [jump, Set.indicator]

/-- Integrate the finitely many jumps, with no endpoint differentiability assumption. -/
theorem integral_P_psi (hz : 1 ≤ z) (hint : IntervalIntegrable P volume 0 1)
    (hder : ∀ s ∈ Set.Ioo 0 1, HasDerivAt W (P s) s) :
    (∫ s in (0 : ℝ)..1, P s * Chebyshev.psi (z*s)) =
      -∑ n ∈ Icc 1 ⌊z⌋₊, w (n/z) * Real.log n := by
  have hz' := zero_lt_one.trans_le hz
  have hj (d : ℕ) (_ : d ∈ Icc 1 ⌊z⌋₊) : IntervalIntegrable (jump P z d) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (hint.1.const_mul _).indicator measurableSet_Ici
  rw [integral_congr (g := fun s => ∑ d ∈ Icc 1 ⌊z⌋₊, jump P z d s)
    (by rw [Set.uIcc_of_le zero_le_one]; exact fun s hs => sum_jump P hz' hs),
    integral_finsetSum hj, ← divisor_sum hz, ← sum_neg_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from (mem_Icc.mp hd).1)
  have ha : 0 < (d : ℝ)/z := div_pos hd' hz'
  have hb : (d : ℝ)/z ≤ 1 := (div_le_one hz').mpr
    ((Nat.le_floor_iff hz'.le).mp (mem_Icc.mp hd).2)
  have hset : Set.Ioc 0 1 ∩ Set.Ici ((d : ℝ)/z) = Set.Icc ((d : ℝ)/z) 1 := by
    ext t
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨ha.trans_le h.1, h.2⟩, h.1⟩⟩
  have hs : Set.Icc ((d : ℝ)/z) 1 ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc ha.le le_rfl
  unfold jump
  rw [integral_of_le zero_le_one, setIntegral_indicator measurableSet_Ici, hset,
    integral_Icc_eq_integral_Ioc, ← integral_of_le hb, intervalIntegral.integral_const_mul,
    integral_eq_sub_of_hasDerivAt_of_le hb (continuousOn_W.mono hs)
      (fun s h => hder s ⟨ha.trans h.1, h.2⟩)
      (hint.mono_set (by rw [Set.uIcc_of_le hb, Set.uIcc_of_le zero_le_one]; exact hs)), W_one]
  ring

theorem integrable_P_psi (hz : 0 < z) (hint : IntervalIntegrable P volume 0 1) :
    IntervalIntegrable (fun s => P s * Chebyshev.psi (z*s)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine (integrable_finsetSum (Icc 1 ⌊z⌋₊) (f := jump P z)
    (fun d _ => (hint.1.const_mul _).indicator measurableSet_Ici)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact (sum_jump P hz ⟨hs.1.le, hs.2⟩).symm

/-- The discrepancy weighted by the derivative of the multiple sum. -/
def E (P : ℝ → ℝ) (z : ℝ) := ∫ s in (0 : ℝ)..1, P s * (z*s - Chebyshev.psi (z*s))

theorem weighted_cancellation (hz : 1 ≤ z) (hint : IntervalIntegrable P volume 0 1)
    (hder : ∀ s ∈ Set.Ioo 0 1, HasDerivAt W (P s) s) :
    E P z = (∑ n ∈ Icc 1 ⌊z⌋₊, w (n/z) * Real.log n) -
      ∫ t in (0 : ℝ)..z, w (t/z) * Real.log t := by
  have hpsi := integrable_P_psi (zero_lt_one.trans_le hz) hint
  unfold E
  simp_rw [mul_sub]
  rw [integral_sub (hint.mul_continuousOn (by fun_prop)) hpsi,
    integral_P_linear hint hder, integral_P_psi hz hint hder,
    integral_w_log (zero_lt_one.trans_le hz)]
  ring

theorem E_abs_le (hz : 1 ≤ z) (hint : IntervalIntegrable P volume 0 1)
    (hder : ∀ s ∈ Set.Ioo 0 1, HasDerivAt W (P s) s) :
    |E P z| ≤ 0.304 * (Real.log z + 1) := by
  rw [weighted_cancellation hz hint hder]
  exact err_abs_le hz

theorem E_bounds (hz : 1 ≤ z) (hint : IntervalIntegrable P volume 0 1)
    (hder : ∀ s ∈ Set.Ioo 0 1, HasDerivAt W (P s) s) :
    -0.56 * (Real.log z + 1) ≤ E P z ∧ E P z ≤ 0.304 * Real.log z + 0.56 := by
  rw [weighted_cancellation hz hint hder]
  exact err_bounds hz

end Cancel
