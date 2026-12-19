/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import IEANTN.Nodes.Dusart2010.v1.Conclusions
import IEANTN.Nodes.KadiriLumley.v2.Conclusions
import IEANTN.Nodes.MontgomeryVaughan1973.v1.Conclusions
import IEANTN.Nodes.PlattTrudgian.v1.Conclusions
import IEANTN.Nodes.Rosser1941.v1.Conclusions
import LeanLab.KadiriLumley2014.Row59Budget

/-!
# Solution: `KadiriLumley.v2`

The row of Table 2 at `log x₀ = 59` of Kadiri and Lumley, arXiv:1407.7902v1, from its four
imports. The development is the lab's `Row59Budget.row59_of_inputs`, ported under `LeanLab/`.
This file converts the imports to the lab's forms and closes the endpoint `x = exp 59`.

* `PlattTrudgian.v1.rh_up_to_exact`, a `RiemannHypothesisUpTo`, gives the lab's `VerifiedHeight`
  through the functional equation and conjugation, which reflect a zero left of the line into the
  excluded region, and through the non-vanishing of `ζ` on `Re s = 1`.
* `Rosser1941.v1.theorem_19` sums over `zetaZeroesIn` with `zetaOrder`; the lab sums over all of
  `ℂ` with `analyticOrderAt`. The two orders agree away from `1`, and the strict bound gives the
  lab's non-strict one.
* `MontgomeryVaughan1973.v1.theorem_2` states a difference of `primeCounting`; the lab counts the
  primes in `Ioc ⌊x⌋₊ ⌊x + y⌋₊`.
* `Dusart2010.v1.theorem_5_2_k2_005` is the lab's hypothesis verbatim.

The lab proves the row for `x > exp 59`. At `x = exp 59` apply it at a point between `exp 59` and
the next integer: `exp 59` is not an integer, by explicit bounds on `e`, so the prime found lies
below `exp 59`.
-/

namespace KadiriLumleyV2Sol

open Real IEANTN

/-- `e` to thirty-five decimals, from the Taylor series with thirty-six terms. -/
theorem exp_one_bounds :
    (2.71828182845904523536028747135266249 : ℝ) < exp 1 ∧
      exp 1 < 2.71828182845904523536028747135266250 := by
  have h := Real.exp_bound (x := 1) (by norm_num) (n := 36) (by norm_num)
  simp only [abs_one, one_pow, one_mul, Nat.succ_eq_add_one] at h
  rw [abs_le] at h
  obtain ⟨h1, h2⟩ := h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1 h2
  constructor <;> linarith

/-- `exp 59` lies strictly between two consecutive integers. -/
theorem exp_59_bounds :
    (42012104037905142549565934 : ℝ) < exp 59 ∧ exp 59 < 42012104037905142549565935 := by
  have he : exp 59 = exp 1 ^ 59 := by rw [← Real.exp_nat_mul]; norm_num
  obtain ⟨h1, h2⟩ := exp_one_bounds
  rw [he]
  constructor
  · calc (42012104037905142549565934 : ℝ)
          < (2.71828182845904523536028747135266249 : ℝ) ^ 59 := by norm_num
      _ < exp 1 ^ 59 := by gcongr
  · calc exp 1 ^ 59 < (2.71828182845904523536028747135266250 : ℝ) ^ 59 := by gcongr
      _ < 42012104037905142549565935 := by norm_num

/-- `RiemannHypothesisUpTo H` gives the lab's `VerifiedHeight H`: every zero with real part in
`[0, 1]` and ordinate in `[0, H]` is on the critical line. -/
theorem verifiedHeight_of_RH {H : ℝ} (hRH : RiemannHypothesisUpTo H) :
    LeanLab.KadiriLumley2014.Task259.VerifiedHeight H := by
  intro z hz h0 h1 hp hH
  have hnot : ∀ w : ℂ, riemannZeta w = 0 → 1 / 2 < w.re → w.re < 1 → 0 ≤ w.im → w.im ≤ H →
      False :=
    fun w hw a b c d ↦ hRH.false ⟨w, ⟨a, b⟩, ⟨c, d⟩, hw⟩
  rcases lt_trichotomy z.re (1 / 2) with h | h | h
  · have hn : ∀ n : ℕ, z ≠ -n := by
      intro n hn
      have hre : z.re = -(n : ℝ) := by rw [hn]; simp
      have hn0 : n = 0 := by
        have : (n : ℝ) ≤ 0 := by linarith
        exact_mod_cast le_antisymm this (Nat.cast_nonneg n)
      rw [hn, hn0] at hz
      simp [riemannZeta_zero] at hz
    have hz1' : z ≠ 1 := by
      intro e; rw [e] at h; norm_num at h
    have hz1 : riemannZeta (1 - z) = 0 := by rw [riemannZeta_one_sub hn hz1', hz, mul_zero]
    have hz2 : riemannZeta (starRingEnd ℂ (1 - z)) = 0 := by
      rw [riemannZeta_conj, hz1, map_zero]
    have hre : (starRingEnd ℂ (1 - z)).re = 1 - z.re := by simp
    have him : (starRingEnd ℂ (1 - z)).im = z.im := by simp
    rcases h0.lt_or_eq with h' | h'
    · exact (hnot _ hz2 (by rw [hre]; linarith) (by rw [hre]; linarith) (by rw [him]; exact hp)
        (by rw [him]; exact hH)).elim
    · exact absurd hz2 (riemannZeta_ne_zero_of_one_le_re (by rw [hre]; linarith))
  · exact h
  · rcases h1.lt_or_eq with h' | h'
    · exact (hnot z hz h h' hp hH).elim
    · exact absurd hz (riemannZeta_ne_zero_of_one_le_re h'.ge)

/-- Away from the pole, `zetaOrder` and the lab's `analyticOrderAt` count agree. -/
theorem zetaOrder_eq_toNat {z : ℂ} (hz : z ≠ 1) :
    ((zetaOrder z : ℤ) : ℝ) = ((analyticOrderAt riemannZeta z).toNat : ℝ) := by
  have han : AnalyticAt ℂ riemannZeta z := by
    have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
    have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
      fun w hw ↦ (differentiableAt_riemannZeta hw).differentiableWithinAt
    exact hd.analyticAt (hopen.mem_nhds hz)
  unfold zetaOrder
  rw [han.meromorphicOrderAt_eq]
  cases h : analyticOrderAt riemannZeta z with
  | top => simp
  | coe n =>
    simp only [ENat.map_natCast, ENat.toNat_natCast]
    rw [show WithTop.untopD (0 : ℤ) ((n : ℤ) : WithTop ℤ) = (n : ℤ) from rfl]
    push_cast
    rfl

/-- Rosser's count in the network's form gives the lab's `RosserTheorem19`. -/
theorem rosser_of_node (hR : Rosser1941.v1.theorem_19) :
    LeanLab.KadiriLumley2014.Row59Budget.RosserTheorem19 := by
  intro T hT
  have key : zetaZeroesSum Set.univ (Set.Ioc 0 T) (fun _ ↦ (1 : ℝ)) =
      ∑' z : ℂ, if 0 < z.im ∧ z.im ≤ T then
        ((analyticOrderAt riemannZeta z).toNat : ℝ) else 0 := by
    unfold zetaZeroesSum
    rw [tsum_subtype (zetaZeroesIn Set.univ (Set.Ioc 0 T))
      (fun ρ : ℂ ↦ (1 : ℝ) * ((zetaOrder ρ : ℤ) : ℝ))]
    congr 1
    funext z
    by_cases hm : z ∈ zetaZeroesIn Set.univ (Set.Ioc 0 T)
    · obtain ⟨-, ⟨a, b⟩, -⟩ := id hm
      have hz1 : z ≠ 1 := by intro e; rw [e] at a; simp at a
      rw [Set.indicator_of_mem hm, if_pos ⟨a, b⟩, one_mul, zetaOrder_eq_toNat hz1]
    · rw [Set.indicator_of_notMem hm]
      split_ifs with hc
      · have hz1 : z ≠ 1 := by intro e; rw [e] at hc; simp at hc
        have hne : riemannZeta z ≠ 0 := fun h0 ↦ hm ⟨trivial, hc, h0⟩
        have han : AnalyticAt ℂ riemannZeta z := by
          have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
            fun w hw ↦ (differentiableAt_riemannZeta hw).differentiableWithinAt
          exact hd.analyticAt (isOpen_compl_singleton.mem_nhds hz1)
        rw [han.analyticOrderAt_eq_zero.mpr hne]
        simp
      · rfl
  have h := hR T hT
  unfold LeanLab.KadiriLumley2014.Task259.countMain LeanLab.KadiriLumley2014.Task259.countRemainder
  rw [← key]
  exact h.le

/-- Montgomery and Vaughan's Theorem 2 in the network's form gives the lab's
`MVBrunTitchmarsh`. -/
theorem mv_of_node (hMV : MontgomeryVaughan1973.v1.theorem_2) :
    LeanLab.RamareSaouter2003.Thm4Parts.MVBrunTitchmarsh := by
  intro x y hx hy
  have hxy : ⌊x⌋₊ ≤ ⌊x + y⌋₊ := Nat.floor_mono (by linarith)
  have hcard : (((Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℝ) =
      primeCounting (x + y) - primeCounting x := by
    have hs : (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime =
        Nat.primesLE ⌊x + y⌋₊ \ Nat.primesLE ⌊x⌋₊ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Nat.mem_primesLE]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨b, c⟩, fun h ↦ by omega⟩
      · rintro ⟨⟨b, c⟩, d⟩; exact ⟨⟨by by_contra e; exact d ⟨by omega, c⟩, b⟩, c⟩
    rw [hs, Finset.card_sdiff_of_subset (Nat.primesLE_mono hxy),
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting,
      Nat.cast_sub (Nat.monotone_primeCounting hxy)]
    rfl
  rw [hcard]
  exact hMV x y hx hy

end KadiriLumleyV2Sol

open IEANTN in
theorem KadiriLumley.v2.challenge_prime_in_interval_above_exp_59
    (platttrudgian_v1_rh_up_to_exact : PlattTrudgian.v1.rh_up_to_exact)
    (rosser1941_v1_theorem_19 : Rosser1941.v1.theorem_19)
    (montgomeryvaughan1973_v1_theorem_2 : MontgomeryVaughan1973.v1.theorem_2)
    (dusart2010_v1_theorem_5_2_k2_005 : Dusart2010.v1.theorem_5_2_k2_005) :
    KadiriLumley.v2.prime_in_interval_above_exp_59 := by
  have hrow := LeanLab.KadiriLumley2014.Row59Budget.row59_of_inputs
    dusart2010_v1_theorem_5_2_k2_005
    (KadiriLumleyV2Sol.mv_of_node montgomeryvaughan1973_v1_theorem_2)
    (KadiriLumleyV2Sol.verifiedHeight_of_RH platttrudgian_v1_rh_up_to_exact)
    (KadiriLumleyV2Sol.rosser_of_node rosser1941_v1_theorem_19)
  -- the strict row, with the factor on the other side
  have hstrict : ∀ x : ℝ, Real.exp 59 < x →
      ∃ p : ℕ, Nat.Prime p ∧ x * (1 - 1 / 1946282821) < p ∧ (p : ℝ) < x := by
    intro x hx
    obtain ⟨p, hp, h1, h2⟩ := hrow x hx
    exact ⟨p, hp, by rw [mul_comm]; exact h1, h2⟩
  intro x hx
  rcases hx.lt_or_eq with hx | hx
  · exact hstrict x hx
  · -- the endpoint: apply the strict row between `exp 59` and the next integer
    subst hx
    obtain ⟨hlo, hhi⟩ := KadiriLumleyV2Sol.exp_59_bounds
    have hmid : Real.exp 59 < (Real.exp 59 + 42012104037905142549565935) / 2 := by linarith
    obtain ⟨p, hp, h1, h2⟩ := hstrict _ hmid
    refine ⟨p, hp, lt_of_le_of_lt ?_ h1, ?_⟩
    · exact mul_le_mul_of_nonneg_right hmid.le (by norm_num)
    · have hpN : (p : ℝ) < 42012104037905142549565935 := by linarith
      have hpN' : p < 42012104037905142549565935 := by exact_mod_cast hpN
      have hpN'' : (p : ℝ) ≤ 42012104037905142549565934 := by
        exact_mod_cast (show p ≤ 42012104037905142549565934 by omega)
      linarith
