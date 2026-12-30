/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import IEANTN.Nodes.Trudgian2011.v1.Conclusions

/-!
# Examples for `Trudgian2011.v1`
-/

namespace Trudgian2011.v1.Examples

open IEANTN MeasureTheory Set

/-- Turing's test on an eight-unit window up to height `3 · 10¹²`. Let `D` be the count
found minus the smooth term in the counting formula. Adding back the cumulative number
`missed` gives the paper's `S`, hence **minus** `zetaS`, almost everywhere.

An integral of `D` at least `-4.22` certifies completeness through `T`: a zero already
missed would cost eight units of area, while the integral of `S` has magnitude below
`3.78`. An integral at most `-3.78` detects a miss by `T + 8`. If both tests pass,
the window itself contains a missed zero. -/
example (h : integral_S_bound) (T : ℝ) (hT : 168 * Real.pi < T) (htop : T + 8 ≤ 3 * 10 ^ 12)
    (D : ℝ → ℝ) (missed : ℝ → ℕ) (hD : IntegrableOn D (Ioc T (T + 8)))
    (hm : MonotoneOn missed (Icc T (T + 8)))
    (hcount : ∀ᵐ t ∂volume.restrict (Ioc T (T + 8)), D t + missed t = -zetaS t) :
    let A := ∫ t in Ioc T (T + 8), D t
    (-4.22 ≤ A → missed T = 0) ∧ (A ≤ -3.78 → 0 < missed (T + 8)) := by
  have hlog : Real.log (T + 8) ≤ 29 := by
    rw [Real.log_le_iff_le_exp (by linarith [Real.pi_pos])]
    calc T + 8 ≤ 3 * 10 ^ 12 := htop
      _ ≤ (2.7 : ℝ) ^ 29 := by norm_num
      _ ≤ Real.exp 1 ^ 29 := by gcongr; linarith [Real.exp_one_gt_d9]
      _ = Real.exp 29 := by rw [← Real.exp_nat_mul]; norm_num
  have hS := abs_le.mp (h T (T + 8) hT (by linarith))
  have hmono : MonotoneOn (fun t ↦ (missed t : ℝ)) (Icc T (T + 8)) := by
    intro x hx y hy hxy
    exact Nat.cast_le.mpr (hm hx hy hxy)
  have hi : IntegrableOn (fun t ↦ (missed t : ℝ)) (Ioc T (T + 8)) :=
    (hmono.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have heq := integral_congr_ae hcount
  rw [integral_add hD hi, integral_neg] at heq
  dsimp only
  constructor
  · intro hA
    by_contra hmiss
    have hone : 1 ≤ (missed T : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hmiss
    have harea : (∫ _ in Ioc T (T + 8), (1 : ℝ)) ≤ ∫ t in Ioc T (T + 8), (missed t : ℝ) := by
      refine setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne) hi measurableSet_Ioc ?_
      intro t ht
      exact hone.trans (hmono (left_mem_Icc.mpr (by linarith)) (Ioc_subset_Icc_self ht) ht.1.le)
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul] at harea
    linarith [hS.1]
  · intro hA
    by_contra! hmiss
    have harea : (∫ t in Ioc T (T + 8), (missed t : ℝ)) ≤ ∫ _ in Ioc T (T + 8), (0 : ℝ) := by
      refine setIntegral_mono_on hi integrableOn_zero measurableSet_Ioc ?_
      intro t ht
      have hle := hm (Ioc_subset_Icc_self ht) (right_mem_Icc.mpr (by linarith)) ht.2
      exact_mod_cast hle.trans hmiss
    rw [integral_zero] at harea
    linarith [hS.2]

end Trudgian2011.v1.Examples
