/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.OliveiraESilva2014.v1.Conclusions
import IEANTN.Nodes.PrimeGapRecords.v1.Conclusions

/-!
# Examples: `PrimeGapRecords.v1`

Once the individual gaps in Table 8 are known to be genuine, the remaining claim is that
no gap exceeds all the listed gaps starting at or before it.

The forward implication adapts Steve Hubbard's `gap_le_row` in
`Solutions/RamareSaouter2003.v2/Solution.lean`.
-/

namespace PrimeGapRecords.v1.Examples

open OliveiraESilva2014.v1

private lemma row_bounds : ∀ r ∈ table8, r.1 ≤ 4 * 10 ^ 18 ∧ 0 < r.2 := by
  decide +kernel

private lemma row_order : ∀ r ∈ table8, ∀ s ∈ table8, r.1 < s.1 → r.2 < s.2 := by
  decide +kernel

private lemma row_index (hc : consecutive) {p g : ℕ} (hr : (p, g) ∈ table8) :
    ∃ k : ℕ, Nat.nth Nat.Prime k = p ∧ Nat.nth Nat.Prime (k + 1) - p = g := by
  obtain ⟨hp, hq, hnone⟩ := hc p g hr
  let k := Nat.count Nat.Prime p
  have hk : Nat.nth Nat.Prime k = p := Nat.nth_count hp
  have hnext : Nat.nth Nat.Prime (k + 1) = p + g := by
    have hlt : p < Nat.nth Nat.Prime (k + 1) :=
      hk ▸ Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k)
    apply le_antisymm
    · by_contra! h
      have hle := Nat.le_nth_of_lt_nth_succ h hq
      rw [hk] at hle
      exact (Nat.lt_add_of_pos_right (row_bounds _ hr).2).not_ge hle
    · exact le_of_not_gt fun h => hnone _ hlt h (Nat.prime_nth_prime _)
  exact ⟨k, hk, by rw [hnext, Nat.add_sub_cancel_left]⟩

/-- Table 8 gives exactly the records if and only if its rows bound every gap in range. -/
example (hc : consecutive) :
    maximal_prime_gaps ↔ ∀ k : ℕ, Nat.nth Nat.Prime k ≤ 4 * 10 ^ 18 →
      ∃ P g : ℕ, (P, g) ∈ table8 ∧ P ≤ Nat.nth Nat.Prime k ∧
        Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k ≤ g := by
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  constructor
  · intro hT k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      by_cases h : ∀ j < k, Nat.nth Nat.Prime (j + 1) - Nat.nth Nat.Prime j <
          Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k
      · exact ⟨_, _, (hT _ _).mpr ⟨hk, k, rfl, rfl, h⟩, le_rfl, le_rfl⟩
      · push Not at h
        obtain ⟨j, hj, hle⟩ := h
        have hjk := (hmono hj).le
        obtain ⟨P, g, hmem, hP, hg⟩ := ih j hj (hjk.trans hk)
        exact ⟨P, g, hmem, hP.trans hjk, hle.trans hg⟩
  · intro hbound p g
    constructor
    · intro hr
      obtain ⟨k, hk, hg⟩ := row_index hc hr
      have hp : p ≤ 4 * 10 ^ 18 := (row_bounds _ hr).1
      refine ⟨hp, k, hk, hg, ?_⟩
      intro j hj
      have hjp : Nat.nth Nat.Prime j < p := (hmono hj).trans_eq hk
      obtain ⟨P, G, hmem, hP, hG⟩ := hbound j (hjp.le.trans hp)
      exact hG.trans_lt (row_order _ hmem _ hr (hP.trans_lt hjp))
    · rintro ⟨hp, k, rfl, rfl, hrecord⟩
      obtain ⟨P, G, hmem, hP, hG⟩ := hbound k hp
      obtain ⟨i, rfl, rfl⟩ := row_index hc hmem
      rcases (hmono.le_iff_le.mp hP).eq_or_lt with rfl | hi
      · exact hmem
      · exact absurd hG (hrecord i hi).not_ge

end PrimeGapRecords.v1.Examples
