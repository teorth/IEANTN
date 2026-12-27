/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.ZetaZeroLocations.v1.Conclusions

/-!
# Examples: `ZetaZeroLocations.v1`

Consequences of `located_0_1000`, `unique_0_1000` and `count_0_1000`, taken as hypotheses,
together with the table itself: no zero of `ζ` has ordinate in `(0, 14]`, the first listed
ordinate carries a simple zero on the critical line, and the count with multiplicity used by
`ZeroCount.v1` is `649` at height `1000`.
-/

namespace ZetaZeroLocations.v1.Examples

open IEANTN

/-- Every entry of the table is at least the first one, `14134725141734693790457252`. -/
private lemma first_le : ∀ m ∈ ordinates_0_1000, 14134725141734693790457252 ≤ m := by
  decide +kernel

/-- No zero of `ζ`, with any real part, has ordinate in `(0, 14]`. -/
example (h : located_0_1000) (s : ℂ) (hs : riemannZeta s = 0) (h0 : 0 < s.im)
    (h14 : s.im ≤ 14) : False := by
  obtain ⟨-, -, m, hm, hd⟩ := h s ⟨Set.mem_univ _, ⟨h0, by linarith⟩, hs⟩
  have hm' : (14134725141734693790457252 : ℝ) ≤ m := by exact_mod_cast first_le m hm
  have := (abs_le.mp hd).1
  have : (14134725141734693790457252 : ℝ) / 10 ^ 24 ≤ m / 10 ^ 24 := by gcongr
  norm_num at *
  linarith

/-- The first table entry is a simple zero on the critical line at height `14.1347…`. -/
example (hl : located_0_1000) (hu : unique_0_1000) :
    ∃ s : ℂ, riemannZeta s = 0 ∧ s.re = 1 / 2 ∧ zetaOrder s = 1 ∧
      |s.im - 14134725141734693790457252 / 10 ^ 24| ≤ 1 / 10 ^ 20 := by
  obtain ⟨s, ⟨hs, hd⟩, -⟩ := hu 14134725141734693790457252 (by decide +kernel)
  push_cast at hd
  have := abs_le.mp hd
  obtain ⟨hre, hord, -⟩ := hl s ⟨Set.mem_univ _, ⟨by linarith, by linarith⟩, hs⟩
  exact ⟨s, hs, hre, hord, hd⟩

/-- Simplicity turns the plain count into the count with multiplicity: `N(1000) = 649` in the
`Set.Ioc` convention of `ZeroCount.v1` and `Rosser1941.v1`. -/
example (hl : located_0_1000) (hc : count_0_1000) :
    zetaZeroesSum Set.univ (Set.Ioc 0 1000) (fun _ ↦ (1 : ℝ)) = 649 := by
  have hfin : (zetaZeroesIn Set.univ (Set.Ioc 0 1000)).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [hc]; norm_num)
  have : Fintype (zetaZeroesIn Set.univ (Set.Ioc 0 1000)) := hfin.fintype
  have h1 : ∀ ρ : zetaZeroesIn Set.univ (Set.Ioc 0 1000),
      (1 : ℝ) * ((zetaOrder ρ : ℤ) : ℝ) = 1 := fun ρ ↦ by
    rw [(hl ρ ρ.2).2.1]; simp
  unfold zetaZeroesSum
  rw [tsum_fintype]
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hc]
  norm_num

end ZetaZeroLocations.v1.Examples
