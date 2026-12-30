/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.TruncatedPerron.v1.Conclusions

/-!
# Examples for `TruncatedPerron.v1`
-/

namespace TruncatedPerron.v1.Examples

open Complex Real Filter
open scoped Topology

/-- The Dirichlet series supported at `1` recovers the missing `y = 1` case of the
Perron kernel. Both the half weight and the error come from `n = x`. -/
example (h : perron_general) (c T : ℝ) (hc : 0 < c) (hT : 0 < T) :
    ‖(1 / (2 * π) : ℂ) * (∫ t in (-T)..T, 1 / ((c : ℂ) + t * I)) - 1 / 2‖ ≤
      c / (π * T) := by
  have hs : LSeriesSummable LSeries.delta 0 := by
    apply summable_of_ne_finset_zero (s := {1})
    simp [LSeries.term_delta]
  have ha : LSeries.abscissaOfAbsConv LSeries.delta < (c : EReal) :=
    hs.abscissaOfAbsConv_le.trans_lt (by simpa using hc)
  have hb := h LSeries.delta c 1 T hc ha zero_lt_one hT
  rw [tsum_eq_single 1, LSeries_delta, norm_sub_rev] at hb
  · simpa [LSeries.delta] using hb
  · intro n hn
    simp [LSeries.delta, hn]

/-- At the first jump of `ψ`, the truncated integrals tend to half of `log 2`.
The nearest *other* prime power is `3`, so the distance in the error term is `1`. -/
example (h : perron_psi) :
    let c := ((1 + 1 / Real.log 2 : ℝ) : ℂ)
    Tendsto (fun T : ℝ ↦ (1 / (2 * π) : ℂ) * ∫ t in (-T)..T,
      LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) (c + t * I) *
        (2 : ℂ) ^ (c + t * I) / (c + t * I)) atTop (𝓝 ((Real.log 2 : ℂ) / 2)) := by
  have hgap : sInf {d : ℝ | ∃ q : ℕ, IsPrimePow q ∧ (q : ℝ) ≠ 2 ∧ d = |2 - (q : ℝ)|} = 1 := by
    apply IsLeast.csInf_eq
    refine ⟨⟨3, Nat.prime_three.isPrimePow, by norm_num, by norm_num⟩, ?_⟩
    rintro _ ⟨q, _, hq, rfl⟩
    have hne : q ≠ 2 := by exact_mod_cast hq
    rcases show q ≤ 1 ∨ 3 ≤ q by omega with hl | hr
    · refine le_trans ?_ (le_abs_self _)
      linarith [show (q : ℝ) ≤ 1 by exact_mod_cast hl]
    · refine le_trans ?_ (neg_le_abs _)
      linarith [show (3 : ℝ) ≤ q by exact_mod_cast hr]
  have hΛ : ArithmeticFunction.vonMangoldt 2 = Real.log 2 := by
    simpa using ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two
  have hψ : Chebyshev.psi 2 = Real.log 2 := by
    norm_num [Chebyshev.psi, show Finset.Ioc 0 2 = ({1, 2} : Finset ℕ) by decide, hΛ]
  obtain ⟨C, hC⟩ := h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (g := fun T ↦ C * (2 * Real.log 2 ^ 2 / T +
      Real.log 2 * min 1 (2 / T))) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hb := hC 2 T le_rfl hT
    rw [hgap, mul_one, hψ, norm_sub_rev] at hb
    simpa [hΛ, sub_half] using hb
  · have ht (a : ℝ) : Tendsto (fun T : ℝ ↦ a / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using ((ht (2 * Real.log 2 ^ 2)).add
      (((tendsto_const_nhds (x := (1 : ℝ))).min (ht 2)).const_mul (Real.log 2))).const_mul C

end TruncatedPerron.v1.Examples
