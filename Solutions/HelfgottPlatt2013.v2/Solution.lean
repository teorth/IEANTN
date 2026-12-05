/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import IEANTN.Nodes.OliveiraESilva2014.v1.Conclusions
import IEANTN.Nodes.HelfgottPlatt2013.v1.Conclusions
import IEANTN.Nodes.HelfgottPlatt2013.v2.Conclusions
import Mathlib

/-!
# Solution: `HelfgottPlatt2013.v2`

`HelfgottPlatt2013.v2.odd_up_to_8_875e30` is proved from its two imports, the ladders of §4 and
the even verification to `4·10¹⁸`. Below `4·10¹⁸ + 4` subtract `3`. Above it, let `m = n − 4` and
`W = 2⁵⁴·10⁹`, and let `i = m / W`. If the first rung of ladder `i` is at most `m`, take the highest
rung of that ladder at or below `m`; otherwise take the highest rung of ladder `i − 1` at or below
`m`. Either way `n − p` is even and lies in `[4, 4·10¹⁸]`, inside the even range. In the second
case the bound uses that the first rung of ladder `i` is odd, so it is strictly below
`i·W + 2·10¹⁸`.

The ladders, `HelfgottPlatt2013.v1.proth_ladders`, are the paper's computation; they are a
hypothesis here and stay `numerical` in `HelfgottPlatt2013.v1`.
-/

namespace HelfgottPlatt2013Sol

/-- In an increasing ladder with steps at most `E`, every point at or above the first rung has a
rung at or below it, either less than `E` below it or the last rung. -/
theorem ladder_cover (E : ℕ) :
    ∀ (l : List ℕ) (a : ℕ), (a :: l).IsChain (fun x y => x < y ∧ y ≤ x + E) →
      ∀ m, a ≤ m → ∃ p ∈ a :: l, a ≤ p ∧ p ≤ m ∧ (m < p + E ∨ p = l.getLastD a) := by
  intro l
  induction l with
  | nil =>
    intro a _ m ham
    exact ⟨a, List.mem_singleton_self a, le_rfl, ham, Or.inr rfl⟩
  | cons b l ih =>
    intro a hc m ham
    rw [List.isChain_cons_cons] at hc
    obtain ⟨⟨hab, hstep⟩, hc'⟩ := hc
    by_cases hmb : m < b
    · exact ⟨a, List.mem_cons_self, le_rfl, ham, Or.inl (by omega)⟩
    · obtain ⟨p, hp, hbp, hpm, hor⟩ := ih b hc' m (by omega)
      refine ⟨p, List.mem_cons_of_mem a hp, by omega, hpm, ?_⟩
      rcases hor with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [h, List.getLastD_cons])

end HelfgottPlatt2013Sol

open IEANTN in
theorem HelfgottPlatt2013.v2.challenge_odd_up_to_8_875e30
    (helfgottplatt2013_v1_proth_ladders : HelfgottPlatt2013.v1.proth_ladders)
    (oliveiraesilva2014_v1_even_up_to_4e18 : OliveiraESilva2014.v1.even_up_to_4e18) :
    HelfgottPlatt2013.v2.odd_up_to_8_875e30 := by
  obtain ⟨L, hL⟩ := helfgottplatt2013_v1_proth_ladders
  have heven : GoldbachEvenUpTo 4000000000000000000 := by
    have h := oliveiraesilva2014_v1_even_up_to_4e18
    unfold OliveiraESilva2014.v1.even_up_to_4e18 at h
    norm_num at h
    exact h
  have hL' : ∀ i < 492700, ∃ h t, L i = h :: t ∧ 3 ≤ h ∧ (∀ p ∈ h :: t, Nat.Prime p) ∧
      (h :: t).IsChain (fun a b => a < b ∧ b ≤ a + 3999999999999999998) ∧
      h ≤ i * 18014398509481984000000000 + 2000000000000000000 ∧
      (i + 1) * 18014398509481984000000000 < t.getLastD h + 2000000000000000000 := by
    intro i hi
    have := hL i hi
    norm_num at this ⊢
    exact this
  intro n hn hodd
  rw [Finset.mem_Icc] at hn
  -- the last step: a prime `p ≥ 3` with `p + 4 ≤ n` and `n − p ≤ 4·10¹⁸ + 1`
  have finish : ∀ p, Nat.Prime p → 3 ≤ p → p + 4 ≤ n → n - p ≤ 4000000000000000001 →
      ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ n = p + q + r := by
    intro p hpp hp3 hpn hnp
    have hpo : Odd p := hpp.odd_of_ne_two (by omega)
    have hev : Even (n - p) := Nat.Odd.sub_odd hodd hpo
    obtain ⟨a, ha⟩ := hodd
    obtain ⟨b, hb⟩ := hpo
    obtain ⟨q, r, hq, hr, hqr⟩ := heven (n - p) (by rw [Finset.mem_Icc]; omega) hev
    exact ⟨p, q, r, hpp, hq, hr, by omega⟩
  by_cases hsmall : n ≤ 4000000000000000003
  · obtain ⟨k, hk⟩ := hodd
    obtain ⟨p, q, hp, hq, hpq⟩ := heven (n - 3)
      (by rw [Finset.mem_Icc]; omega) ⟨k - 1, by omega⟩
    exact ⟨p, q, 3, hp, hq, Nat.prime_three, by omega⟩
  · obtain ⟨k, hk⟩ := hodd
    set i := (n - 4) / 18014398509481984000000000 with hi
    have hi1 : i * 18014398509481984000000000 ≤ n - 4 := by omega
    have hi2 : n - 4 < (i + 1) * 18014398509481984000000000 := by omega
    have hilt : i < 492700 := by omega
    obtain ⟨h, t, -, h3, hpr, hch, hfirst, hlast⟩ := hL' i hilt
    have hW : i * 18014398509481984000000000 = 2 * (i * 9007199254740992000000000) := by ring
    by_cases hcase : h ≤ n - 4
    · -- ladder `i` starts at or below `n − 4`: its highest rung at or below `n − 4`
      obtain ⟨p, hp, hhp, hpm, hor⟩ :=
        HelfgottPlatt2013Sol.ladder_cover _ t h hch (n - 4) hcase
      refine finish p (hpr p hp) (by omega) (by omega) ?_
      rcases hor with hor | hor
      · omega
      · rw [← hor] at hlast
        have : (i + 1) * 18014398509481984000000000 = i * 18014398509481984000000000 + 18014398509481984000000000 := by ring
        omega
    · -- ladder `i` starts above `n − 4`, so `i ≥ 1`: use ladder `i − 1`
      have hi0 : 1 ≤ i := by
        by_contra h0
        have : i = 0 := by omega
        rw [this] at hfirst
        omega
      have hho : Odd h := (hpr h List.mem_cons_self).odd_of_ne_two (by omega)
      obtain ⟨c, hc⟩ := hho
      obtain ⟨h', t', -, h3', hpr', hch', hfirst', hlast'⟩ := hL' (i - 1) (by omega)
      have e1 : (i - 1) * 18014398509481984000000000 + 18014398509481984000000000 = i * 18014398509481984000000000 := by
        rw [← add_one_mul, Nat.sub_add_cancel hi0]
      have e2 : (i - 1 + 1) * 18014398509481984000000000 = i * 18014398509481984000000000 := by
        rw [Nat.sub_add_cancel hi0]
      rw [e2] at hlast'
      obtain ⟨p, hp, hhp, hpm, hor⟩ :=
        HelfgottPlatt2013Sol.ladder_cover _ t' h' hch' (n - 4) (by omega)
      refine finish p (hpr' p hp) (by omega) (by omega) ?_
      rcases hor with hor | hor
      · omega
      · rw [← hor] at hlast'
        omega
