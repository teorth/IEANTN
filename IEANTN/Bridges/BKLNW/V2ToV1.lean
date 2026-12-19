/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Nodes.BKLNW.v1.Conclusions
import IEANTN.Nodes.BKLNW.v2.Conclusions

/-!
# Bridge: `BKLNW.v2` to `BKLNW.v1`

Connects the Comparator-verified pipeline conclusions of `BKLNW.v2` (`corollary_5_1` and
`table8_psi_bound_above`) back to the paper node `BKLNW.v1`:

* `corollary_5_1_of_v2`: `BKLNW.v2.corollary_5_1 → BKLNW.v1.corollary_5_1`, via the pointwise
  equalities `BKLNW.v2.f = BKLNW.v1.f` and `BKLNW.v2.a₂ = BKLNW.v1.a₂`;
* `table8_psi_bound_above_of_v2`: `BKLNW.v2.table8_psi_bound_above` implies
  `BKLNW.v1.table8_psi_bound_above`, matching the identical statement over `BKLNW.v1.table8`;
* `table8_psi_bound_of_v2`: `BKLNW.v2.table8_psi_bound_above → BKLNW.v1.table8_psi_bound`, using
  that every consecutive pair `((b, ε), (b', ε'))` in `BKLNW.v1.table8.zip BKLNW.v1.table8.tail`
  has `(b, ε) ∈ BKLNW.v1.table8` and `b' ≤ 25000`.

## References

* Samuel Broadbent, Habiba Kadiri, Allysa Lumley, Nathan Ng, and Kirsten Wilk,
  *Sharper bounds for the Chebyshev function `θ(x)`*, Math. Comp. **90** (2021), no. 331,
  2281–2315 (`arXiv:2002.11068`), Corollary 5.1, Theorem 2, and Table 8.
-/

namespace IEANTN.Bridges.BKLNW

/-- The auxiliary sum `BKLNW.v2.f` agrees pointwise with `BKLNW.v1.f`. -/
theorem f_v2_eq_v1 (x : ℝ) : BKLNW.v2.f x = BKLNW.v1.f x := by
  unfold BKLNW.v2.f BKLNW.v1.f
  -- Both definitions expand to the identical finite sum over `Finset.Icc 3 ⌊log x / log 2⌋₊`.
  rfl

/-- The coefficient `BKLNW.v2.a₂` agrees pointwise with `BKLNW.v1.a₂`. -/
theorem a₂_v2_eq_v1 (b : ℝ) : BKLNW.v2.a₂ b = BKLNW.v1.a₂ b := by
  unfold BKLNW.v2.a₂ BKLNW.v1.a₂
  rw [f_v2_eq_v1, f_v2_eq_v1]

/-- Every abscissa occurring in `BKLNW.v1.table8` is at most `25000`. -/
private theorem table8_fst_le_25000 :
    ∀ b ∈ BKLNW.v1.table8.map Prod.fst, b ≤ 25000 := by
  simp only [BKLNW.v1.table8, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  decide

/-- For every consecutive pair `p` of `BKLNW.v1.table8`, the right abscissa satisfies
`p.2.1 ≤ 25000`. -/
private theorem table8_zip_snd_fst_le_25000
    {p : (ℕ × ℝ) × (ℕ × ℝ)} (hp : p ∈ BKLNW.v1.table8.zip BKLNW.v1.table8.tail) :
    p.2.1 ≤ 25000 := by
  have hp2_tail : p.2 ∈ BKLNW.v1.table8.tail := (List.of_mem_zip hp).2
  have hp2 : p.2 ∈ BKLNW.v1.table8 := List.mem_of_mem_tail hp2_tail
  exact table8_fst_le_25000 p.2.1 (List.mem_map_of_mem hp2)

/-- `BKLNW.v2.corollary_5_1` implies `BKLNW.v1.corollary_5_1`. -/
theorem corollary_5_1_of_v2 (h : BKLNW.v2.corollary_5_1) : BKLNW.v1.corollary_5_1 := by
  intro b hb7 hb_hi x hx
  have hbound := h b hb7 hb_hi x hx
  rw [a₂_v2_eq_v1 b] at hbound
  exact hbound

/-- `BKLNW.v2.table8_psi_bound_above` implies `BKLNW.v1.table8_psi_bound_above`. -/
theorem table8_psi_bound_above_of_v2 (h : BKLNW.v2.table8_psi_bound_above) :
    BKLNW.v1.table8_psi_bound_above := by
  intro p hp x hlo hhi
  exact h p hp x hlo hhi

/-- `BKLNW.v2.table8_psi_bound_above` implies the consecutive-interval form
`BKLNW.v1.table8_psi_bound`, since every consecutive right abscissa in Table 8 is at most
`25000`. -/
theorem table8_psi_bound_of_v2 (h : BKLNW.v2.table8_psi_bound_above) :
    BKLNW.v1.table8_psi_bound := by
  intro p hp x hlo hhi
  have hp1 : p.1 ∈ BKLNW.v1.table8 := (List.of_mem_zip hp).1
  have hb2_le : (p.2.1 : ℝ) ≤ (25000 : ℝ) := by
    exact_mod_cast table8_zip_snd_fst_le_25000 hp
  have hx_le : x ≤ Real.exp 25000 := hhi.trans (Real.exp_le_exp.mpr hb2_le)
  exact h p.1 hp1 x hlo hx_le

end IEANTN.Bridges.BKLNW
