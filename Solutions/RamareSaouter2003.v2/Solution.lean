/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import IEANTN.Nodes.KadiriLumley.v1.Conclusions
import IEANTN.Nodes.OliveiraESilva2014.v1.Conclusions
import IEANTN.Nodes.RamareSaouter2003.v2.Conclusions
import Chain

/-!
# Solution: `RamareSaouter2003.v2`

Let `D = 28 314 000`. The proof has three ranges.

* `x ≥ 4·10¹⁸`: the first row of Kadiri and Lumley's Table 2, since `36 082 898 > D`.
* `10 815 948 000 ≤ x < 4·10¹⁸`: let `p` be the largest prime at or below `x`. The gap after `p` is
  at most the gap `g` of some row `(P, g)` of the table of maximal gaps with `P ≤ p`. Every row has
  `g ≤ 382` or `g D ≤ P`, so `g D ≤ x`, and `x - p < g`.
* `10 726 905 041 < x < 10 815 948 000`: the chain of primes in `Chain.lean`, whose steps are at
  most `378`, and `378 D < 10 726 905 041`.
-/

namespace RamareSaouter2003Sol

/-- Below `4·10¹⁸` the gap after a prime is at most that of a table row at or below the prime. -/
theorem gap_le_row (hT : OliveiraESilva2014.v1.maximal_prime_gaps) (k : ℕ) :
    Nat.nth Nat.Prime k ≤ 4 * 10 ^ 18 → ∃ P g : ℕ, (P, g) ∈ OliveiraESilva2014.v1.table8 ∧
      P ≤ Nat.nth Nat.Prime k ∧ Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k ≤ g := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases h : ∀ j < k, Nat.nth Nat.Prime (j + 1) - Nat.nth Nat.Prime j <
        Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k
    · exact ⟨_, _, (hT _ _).mpr ⟨hk, k, rfl, rfl, h⟩, le_rfl, le_rfl⟩
    · push Not at h
      obtain ⟨j, hj, hle⟩ := h
      have hjk : Nat.nth Nat.Prime j ≤ Nat.nth Nat.Prime k :=
        Nat.nth_monotone Nat.infinite_setOfPred_prime hj.le
      obtain ⟨P, g, hmem, hP, hg⟩ := ih j hj (hjk.trans hk)
      exact ⟨P, g, hmem, hP.trans hjk, hle.trans hg⟩

/-- Every row of the table has gap at most `382`, or is long enough past its gap. -/
theorem row_bound : ∀ r ∈ OliveiraESilva2014.v1.table8, r.2 ≤ 382 ∨ r.2 * 28314000 ≤ r.1 := by
  decide +kernel

end RamareSaouter2003Sol

open IEANTN RamareSaouter2003Sol in
theorem RamareSaouter2003.v2.challenge_prime_in_short_interval
    (kadirilumley_v1_table_2 : KadiriLumley.v1.table_2)
    (oliveiraesilva2014_v1_maximal_prime_gaps : OliveiraESilva2014.v1.maximal_prime_gaps) :
    RamareSaouter2003.v2.prime_in_short_interval := by
  intro x hx
  have hx0 : (0 : ℝ) ≤ x := by linarith
  -- a prime at or below `x` by less than `x / D` is enough
  have finish : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ x → x - p < x / 28314000 →
      HasPrimeInInterval (x * (1 - 1 / 28314000)) (x / 28314000) := by
    intro p hp h1 h2
    exact ⟨p, hp, by linarith, by linarith⟩
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hfl' : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  by_cases hbig : 4 * 10 ^ 18 ≤ x
  · obtain ⟨p, hp, h1, h2⟩ := kadirilumley_v1_table_2.1 x hbig
    exact finish p hp h2.le (by linarith)
  push Not at hbig
  have hlow : 10726905041 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx.le)
  by_cases hmid : ⌊x⌋₊ < 10815948000
  · obtain ⟨p, hp, h1, h2⟩ := good_ladder.2.2 ⌊x⌋₊ hlow (by omega)
    have h1' : (p : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h1
    have h2' : (⌊x⌋₊ : ℝ) + 1 ≤ p + 378 := by exact_mod_cast h2
    exact finish p hp (h1'.trans hfl) (by linarith)
  · push Not at hmid
    -- the largest prime at or below `x` is `nth Prime k`
    have hc : Nat.count Nat.Prime 3 ≤ Nat.count Nat.Prime (⌊x⌋₊ + 1) :=
      Nat.count_monotone _ (by omega)
    have hc3 : Nat.count Nat.Prime 3 = 1 := by decide
    obtain ⟨k, hk⟩ : ∃ k, Nat.count Nat.Prime (⌊x⌋₊ + 1) = k + 1 :=
      ⟨Nat.count Nat.Prime (⌊x⌋₊ + 1) - 1, by omega⟩
    have hple : Nat.nth Nat.Prime k ≤ ⌊x⌋₊ :=
      Nat.lt_succ_iff.mp (Nat.nth_lt_of_lt_count (by rw [Nat.succ_eq_add_one, hk]; omega))
    have hq : ⌊x⌋₊ + 1 ≤ Nat.nth Nat.Prime (k + 1) := by
      rw [← hk]
      exact Nat.le_nth_count Nat.infinite_setOfPred_prime _
    have hp4 : Nat.nth Nat.Prime k ≤ 4 * 10 ^ 18 := by
      have : ((Nat.nth Nat.Prime k : ℕ) : ℝ) ≤ ((4 * 10 ^ 18 : ℕ) : ℝ) := by
        have h : ((Nat.nth Nat.Prime k : ℕ) : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hple
        push_cast
        linarith
      exact_mod_cast this
    obtain ⟨P, g, hmem, hP, hg⟩ := gap_le_row oliveiraesilva2014_v1_maximal_prime_gaps k hp4
    have hgx : g * 28314000 ≤ ⌊x⌋₊ := by
      rcases row_bound _ hmem with h | h <;> simp only at h <;> omega
    have h1 : ((Nat.nth Nat.Prime k : ℕ) : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hple
    have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (Nat.nth Nat.Prime k : ℕ) + g := by
      exact_mod_cast (show ⌊x⌋₊ + 1 ≤ Nat.nth Nat.Prime k + g by omega)
    have h3 : (g : ℝ) * 28314000 ≤ ⌊x⌋₊ := by exact_mod_cast hgx
    exact finish _ (Nat.prime_nth_prime k) (h1.trans hfl) (by linarith)
