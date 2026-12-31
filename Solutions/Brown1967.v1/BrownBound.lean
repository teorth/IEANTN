/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Sampling

/-! Uniform bounds on the symmetric sampling kernels. -/

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology
namespace Brown1967.Sampling

/-- The error after extracting the alternating harmonic part of one tail. -/
private def sincError (a : ℝ) (n : ℕ) : ℝ :=
  sinc (π * (a + n)) - (-1) ^ n * (sin (π * a) / π) / n

private theorem summable_sincError (a : ℝ) : Summable (sincError a) := by
  have hs := (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).mul_left
    (2 * |sin (π * a) / π| * |a|)
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2 * |a|))]
    with n hn
  have hp : (0 : ℝ) < n := by linarith [abs_nonneg a]
  have ha : (n : ℝ) / 2 < a + n := by linarith [neg_le_abs a]
  have hq : 0 < a + (n : ℝ) := by linarith
  have he : sincError a n =
      -((-1) ^ n * (sin (π * a) / π) * a) / ((a + n) * n) := by
    unfold sincError
    rw [sinc_of_ne_zero (mul_pos pi_pos hq).ne', mul_add, mul_comm π (n : ℝ),
      sin_add_nat_mul_pi, ← mul_comm π (n : ℝ), ← mul_add]
    field_simp
    ring
  rw [he, Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_pos (mul_pos hq hp)]
  calc
    _ ≤ |sin (π * a) / π| * |a| / ((n / 2 : ℝ) * n) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right ha.le hp.le)
    _ = _ := by ring

private theorem kernel_succ (a x : ℝ) (N : ℕ) :
    kernel a x (N+1) = kernel a x N +
      (wave (-((N+1 : ℕ) : ℝ) * x) * (sinc (π * (a + (N+1 : ℕ))) : ℂ) +
       wave (((N+1 : ℕ) : ℝ) * x) * (sinc (π * (a - (N+1 : ℕ))) : ℂ)) := by
  have hi : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N+1 : ℕ) : ℤ) =
      insert (-((N+1 : ℕ) : ℤ)) (insert ((N+1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) N)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  unfold kernel
  rw [hi, Finset.sum_insert, Finset.sum_insert]
  · simp only [Int.cast_neg, Int.cast_natCast, sub_neg_eq_add]
    ring
  · simp
  · simp only [Finset.mem_insert, Finset.mem_Icc]
    omega

private def sineCoeff (a : ℝ) : ℂ := -2 * Complex.I * (↑(sin (π * a) / π) : ℂ)

private def pairError (a x : ℝ) (n : ℕ) : ℂ :=
  wave (-(n : ℝ) * x) * (sincError a n : ℂ) + wave (n * x) * (sincError (-a) n : ℂ)

private theorem split_pair (a x : ℝ) (n : ℕ) :
    wave (-(n : ℝ) * x) * (sinc (π * (a + n)) : ℂ) +
      wave (n * x) * (sinc (π * (a - n)) : ℂ) =
    pairError a x n + sineCoeff a * (↑(sin (n * (x + π)) / n) : ℂ) := by
  have hw : wave (-(n : ℝ) * x) = wave (n * x) - 2 * (sin (n * x) : ℂ) * Complex.I := by
    rw [neg_mul]
    simp only [wave, Complex.ofReal_neg, mul_comm Complex.I, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
    ring
  unfold pairError sincError sineCoeff
  rw [hw, show π * (-a + n) = -(π * (a - n)) by ring, sinc_neg,
    mul_neg, sin_neg, mul_add (n : ℝ) x π, sin_add_nat_mul_pi]
  push_cast
  ring

/-- Pairing opposite frequencies leaves a uniformly absolutely summable error. -/
private theorem kernel_split (a x : ℝ) (N : ℕ) :
    kernel a x N = -(sinc (π * a) : ℂ) +
      ∑ n ∈ Finset.range (N+1), pairError a x n +
      sineCoeff a * (↑(∑ n ∈ Finset.range (N+1), sin (n * (x + π)) / (n : ℝ)) : ℂ) := by
  induction N with
  | zero =>
    simp [kernel, pairError, sincError, wave, mul_neg]
  | succ N ih =>
    rw [kernel_succ, ih, split_pair, Finset.sum_range_succ _ (N+1),
      Finset.sum_range_succ _ (N+1), Complex.ofReal_add]
    ring

theorem kernel_bound
    (hs : ∃ B : ℝ, ∀ y : ℝ, ∀ N : ℕ,
      |∑ n ∈ Finset.range (N+1), Real.sin (n * y) / (n : ℝ)| ≤ B) :
    ∀ a : ℝ, ∃ C : ℝ, ∀ x N, ‖kernel a x N‖ ≤ C := by
  obtain ⟨B, hB⟩ := hs
  intro a
  let e (n : ℕ) := |sincError a n| + |sincError (-a) n|
  have he : Summable e := (summable_sincError a).abs.add (summable_sincError (-a)).abs
  refine ⟨1 + (∑' n, e n) + ‖sineCoeff a‖ * B, ?_⟩
  intro x N
  rw [kernel_split]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact abs_sinc_le_one _
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans
      (he.sum_le_tsum _ (fun n _ => add_nonneg (abs_nonneg _) (abs_nonneg _))))
    intro n _
    unfold pairError
    refine (norm_add_le _ _).trans ?_
    simp [e]
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hB _ _) (norm_nonneg _)

end Brown1967.Sampling
