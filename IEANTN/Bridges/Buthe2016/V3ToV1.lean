/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Buthe2016.v1.Conclusions
import IEANTN.Nodes.Buthe2016.v3.Conclusions

/-!
# Bridge: `Buthe2016.v3` implies `Buthe2016.v1`'s table conclusions

`Buthe2016.v1` records Theorem 1 only through the `(b, T, δ₀)` columns of Tables 1 and 2.
`Buthe2016.v3` states Theorem 1 in its Logan-kernel form and, separately, that each row's `δ₀`
bounds Theorem 1's output at that row's `c`, `T` and `α`. Applying `theorem_1` at `ε = c/T` and
`x₀ = e^{b − αε}` gives `|ψ(x) − x| ≤ δ₀ x` for `x ≥ e^{αε}x₀ = e^b`, which is v1's claim for the
row. v1's tables are v3's with the `c` and `α` columns dropped, and `rfl` checks that.
-/

namespace IEANTN.Bridges.Buthe2016

open IEANTN

/-- One row: Theorem 1 at the row's parameters, with the row's output bound. -/
theorem v3_row_bound (h : Buthe2016.v3.theorem_1) (b : ℕ) (c T α δ₀ : ℝ)
    (hyp : Buthe2016.v3.theorem1Hypotheses c (c / T) (Real.exp ((b : ℝ) - α * (c / T))) α)
    (hle : Real.exp (α * (c / T)) *
        (Buthe2016.v3.theorem1E1 c (c / T) (Real.exp ((b : ℝ) - α * (c / T))) α +
          Buthe2016.v3.theorem1E2 c (c / T) (Real.exp ((b : ℝ) - α * (c / T))) +
          Buthe2016.v3.theorem1E3 c (c / T) (Real.exp ((b : ℝ) - α * (c / T)))) ≤
        margin 0 * δ₀)
    (hRH : RiemannHypothesisUpTo T) (x : ℝ) (hx : Real.exp (b : ℝ) ≤ x) :
    |Chebyshev.psi x - x| ≤ margin 0 * δ₀ * x := by
  have hc : c ≠ 0 := by have := hyp.2.2.1; positivity
  have hx₀ : Real.exp (α * (c / T)) * Real.exp ((b : ℝ) - α * (c / T)) ≤ x := by
    rwa [← Real.exp_add, add_sub_cancel]
  have hψ := h c (c / T) _ α hyp (by rwa [div_div_cancel₀ hc]) x hx₀
  have hx0 : 0 ≤ x := (Real.exp_pos _).le.trans hx
  calc |Chebyshev.psi x - x| ≤ x * _ := hψ
    _ ≤ x * (margin 0 * δ₀) := mul_le_mul_of_nonneg_left hle hx0
    _ = margin 0 * δ₀ * x := mul_comm _ _

/-- v1's Table 1 is v3's with the `c` and `α` columns dropped. -/
theorem table1_eq : Buthe2016.v1.table1 =
    Buthe2016.v3.table1.map fun r ↦ (r.1, r.2.2.1, r.2.2.2.2) := rfl

/-- v1's Table 2 is v3's with the `c` and `α` columns dropped. -/
theorem table2_eq : Buthe2016.v1.table2 =
    Buthe2016.v3.table2.map fun r ↦ (r.1, r.2.2.1, r.2.2.2.2) := rfl

/-- **The bridge for Table 1.** -/
theorem v3_to_v1_table1 (h : Buthe2016.v3.theorem_1)
    (ht : Buthe2016.v3.table1_theorem_1_output) : Buthe2016.v1.theorem_1_table1 := by
  intro p hp hRH x hx
  rw [table1_eq, List.mem_map] at hp
  obtain ⟨⟨b, c, T, α, δ₀⟩, hr, rfl⟩ := hp
  obtain ⟨hyp, hle⟩ := ht b c T α δ₀ hr
  exact v3_row_bound h b c T α δ₀ hyp hle hRH x hx

/-- **The bridge for Table 2.** -/
theorem v3_to_v1_table2 (h : Buthe2016.v3.theorem_1)
    (ht : Buthe2016.v3.table2_theorem_1_output) : Buthe2016.v1.theorem_1_table2 := by
  intro p hp hRH x hx
  rw [table2_eq, List.mem_map] at hp
  obtain ⟨⟨b, c, T, α, δ₀⟩, hr, rfl⟩ := hp
  obtain ⟨hyp, hle⟩ := ht b c T α δ₀ hr
  exact v3_row_bound h b c T α δ₀ hyp hle hRH x hx

end IEANTN.Bridges.Buthe2016
