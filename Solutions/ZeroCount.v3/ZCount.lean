/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard, Teddy Tennant
-/
import ZTable
import Mathlib.Order.Interval.Finset.Fin

/-!
# The zero count up to height 6000

Adapted from Joshua Pinckard's counting argument in `ZeroCount.v2/Solution.lean`.
-/

namespace ZC

open IEANTN Real ZeroCount.v1

/-- If two points lie within `10^-20` of `ordAt i / 10^24` and `ordAt j / 10^24` for `i < j`,
then the first is strictly smaller than the second. -/
private lemma im_lt_of_index_lt {i j : Fin 5598} (hij : i < j) {y₁ y₂ : ℝ}
    (h1 : |y₁ - (ordAt i : ℝ) / 10 ^ 24| ≤ 1 / 10 ^ 20)
    (h2 : |y₂ - (ordAt j : ℝ) / 10 ^ 24| ≤ 1 / 10 ^ 20) :
    y₁ < y₂ := by
  have hsep := ords_sep hij
  have hsep' : (ordAt i : ℝ) + 10 ^ 21 < (ordAt j : ℝ) := by
    exact_mod_cast hsep
  have h1u := (abs_sub_le_iff.mp h1).1
  have h2l := (abs_sub_le_iff.mp h2).2
  linarith

/-- Identify the closed count with the number of table zeros at height at most `t`. -/
private lemma zetaNClosed_eq_card
    (hloc : ∀ s ∈ zetaZeroesIn Set.univ (Set.Ioc 0 6000),
      zetaOrder s = 1 ∧ ∃ m ∈ ords, |s.im - (m : ℝ) / 10 ^ 24| ≤ 1 / 10 ^ 20)
    (huniq : ∀ m ∈ ords, ∃! s : ℂ,
      s ∈ zetaZeroes ∧ |s.im - (m : ℝ) / 10 ^ 24| ≤ 1 / 10 ^ 20)
    {t : ℝ} (ht' : t ≤ 6000) :
    ∃ z : Fin 5598 → ℂ,
      (∀ k : Fin 5598, |(z k).im - (ordAt k : ℝ) / 10 ^ 24| ≤ 1 / 10 ^ 20) ∧
      StrictMono (fun k : Fin 5598 => (z k).im) ∧
      zetaNClosed t = ((Finset.univ.filter (fun k : Fin 5598 => (z k).im ≤ t)).card : ℝ) := by
  choose z hz_prop hz_uniq using fun k : Fin 5598 => huniq (ordAt k) (ordAt_mem k)
  have hz_zero : ∀ k, z k ∈ zetaZeroes := fun k => (hz_prop k).1
  have hz_ball : ∀ k, |(z k).im - (ordAt k : ℝ) / 10 ^ 24| ≤ 1 / 10 ^ 20 :=
    fun k => (hz_prop k).2
  have hz_mono : StrictMono (fun k : Fin 5598 => (z k).im) := fun i j hij =>
    im_lt_of_index_lt hij (hz_ball i) (hz_ball j)
  have hz_inj : Function.Injective z := fun i j hij => by
    have him : (z i).im = (z j).im := congrArg Complex.im hij
    exact hz_mono.injective him
  have hz_pos : ∀ k, 0 < (z k).im := fun k => by
    have hb := (ords_bounds k).1
    have hball := (abs_sub_le_iff.mp (hz_ball k)).2
    have hpi : (0 : ℝ) < 2 * π := by positivity
    linarith
  -- Identify the zero set `zetaZeroesIn Set.univ (Set.Ioc 0 t)` with the image of `F` under `z`.
  set F : Finset (Fin 5598) := Finset.univ.filter (fun k : Fin 5598 => (z k).im ≤ t)
  have hset : zetaZeroesIn Set.univ (Set.Ioc 0 t) = (F.image z : Set ℂ) := by
    ext s
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, F, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, ⟨hs0, hst⟩, hsz⟩
      obtain ⟨-, m, hm_mem, hm_ball⟩ := hloc s ⟨trivial, ⟨hs0, hst.trans ht'⟩, hsz⟩
      obtain ⟨k, rfl⟩ := ordAt_surj hm_mem
      have hseq : s = z k := hz_uniq k s ⟨hsz, hm_ball⟩
      exact ⟨k, hseq ▸ hst, hseq.symm⟩
    · rintro ⟨k, hkt, rfl⟩
      exact ⟨trivial, ⟨hz_pos k, hkt⟩, hz_zero k⟩
  -- Every element of `zetaZeroesIn Set.univ (Set.Ioc 0 t)` has `zetaOrder = 1`.
  have hord : ∀ ρ : zetaZeroesIn Set.univ (Set.Ioc 0 t), zetaOrder (ρ : ℂ) = 1 := by
    rintro ⟨s, ⟨-, ⟨hs0, hst⟩, hsz⟩⟩
    exact (hloc s ⟨trivial, ⟨hs0, hst.trans ht'⟩, hsz⟩).1
  have hfin : (zetaZeroesIn Set.univ (Set.Ioc 0 t)).Finite := by
    rw [hset]
    exact (F.image z).finite_toSet
  have hsum : zetaNClosed t = (F.card : ℝ) := by
    unfold zetaNClosed zetaZeroesSum
    let _ : Fintype (zetaZeroesIn Set.univ (Set.Ioc 0 t)) := hfin.fintype
    rw [tsum_fintype]
    have hconst :
        (∑ ρ : zetaZeroesIn Set.univ (Set.Ioc 0 t), (1 : ℝ) * (zetaOrder (ρ : ℂ) : ℤ)) =
          (Fintype.card (zetaZeroesIn Set.univ (Set.Ioc 0 t)) : ℝ) := by
      simp [hord]
    rw [hconst]
    have hcard : Fintype.card (zetaZeroesIn Set.univ (Set.Ioc 0 t)) = (F.image z).card := by
      have h1 := Set.toFinset_card (zetaZeroesIn Set.univ (Set.Ioc 0 t))
      have h2 : (zetaZeroesIn Set.univ (Set.Ioc 0 t)).toFinset = F.image z := by
        ext s
        simp [hset]
      rw [← h1, h2]
    rw [hcard, Finset.card_image_of_injective F hz_inj]
  exact ⟨z, hz_ball, hz_mono, hsum⟩

/-- The rows counted at height `t` form an initial segment. -/
private lemma filter_le_of_strictMono {n : ℕ} {f : Fin n → ℝ} (hf : StrictMono f) (t : ℝ) :
    let F := Finset.univ.filter (fun k : Fin n => f k ≤ t)
    (∀ k : Fin n, k.val < F.card → f k ≤ t) ∧
    (∀ k : Fin n, F.card ≤ k.val → t < f k) := by
  intro F
  have hmem (k : Fin n) : k ∈ F ↔ f k ≤ t := by simp [F]
  constructor
  · intro k hk
    by_contra! hlt
    have hsub : F ⊆ Finset.Iio k := by
      intro j hj
      exact Finset.mem_Iio.mpr (hf.lt_iff_lt.mp (((hmem j).mp hj).trans_lt hlt))
    exact hk.not_ge (by simpa only [Fin.card_Iio] using Finset.card_le_card hsub)
  · intro k hk
    by_contra! hle
    have hsub : Finset.Iic k ⊆ F := by
      intro j hj
      exact (hmem j).mpr ((hf.monotone (Finset.mem_Iic.mp hj)).trans hle)
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard
    exact hk.not_gt hcard

/-- Bound the error between consecutive zeros, including the two ends of the table. -/
lemma finite_error
    (hloc : ∀ s ∈ zetaZeroesIn Set.univ (Set.Ioc 0 6000),
      zetaOrder s = 1 ∧ ∃ m ∈ ords, |s.im - (m : ℝ) / 10 ^ 24| ≤ 1 / 10 ^ 20)
    (huniq : ∀ m ∈ ords, ∃! s : ℂ,
      s ∈ zetaZeroes ∧ |s.im - (m : ℝ) / 10 ^ 24| ≤ 1 / 10 ^ 20)
    {t : ℝ} (ht : 1 ≤ t) (ht' : t ≤ 6000) : |zetaNClosed t - rvmMain t| ≤ 2 := by
  obtain ⟨z, hz_ball, hz_mono, hcount⟩ := zetaNClosed_eq_card hloc huniq ht'
  set F := Finset.univ.filter (fun k : Fin 5598 => (z k).im ≤ t)
  set N := F.card
  have hN_le : N ≤ 5598 := by simpa only [Fintype.card_fin] using Finset.card_le_univ F
  have hsegment : (∀ k : Fin 5598, k.val < N → (z k).im ≤ t) ∧
      (∀ k : Fin 5598, N ≤ k.val → t < (z k).im) := filter_le_of_strictMono hz_mono t
  rw [hcount, abs_le]
  clear_value N
  by_cases ht_pi : t ≤ 2 * π
  · -- The lower endpoints are at least `2π`, so at most one zero can be counted.
    have hN : N ≤ 1 := by
      by_contra! h
      have hz1 : (z 1).im ≤ t := hsegment.1 1 h
      have hz01 : (z 0).im < (z 1).im := hz_mono (by decide : (0 : Fin 5598) < 1)
      linarith only [hz1, hz01, ht_pi, (ords_bounds 0).1, (abs_sub_le_iff.mp (hz_ball 0)).2]
    have hN' : (N : ℝ) ≤ 1 := by exact_mod_cast hN
    have hmain := abs_lt.mp (abs_rvmMain_lt_one_of_le_two_pi (by linarith) ht_pi)
    constructor <;> linarith only [hmain.1, hmain.2, hN', Nat.cast_nonneg (α := ℝ) N]
  have ht_ge : 2 * π ≤ t := (lt_of_not_ge ht_pi).le
  constructor
  · -- Bound the main term from above using the next row, or the endpoint 6000.
    rcases hN_le.eq_or_lt with hN | hN
    · rw [hN]
      norm_num
      linarith only [rvmMain_mono ht_ge ht', rvmMain_6000]
    · let k : Fin 5598 := ⟨N, hN⟩
      have hnext : t < (z k).im := hsegment.2 k le_rfl
      have hhi : t ≤ (ordAt k : ℝ) / 10 ^ 24 + 1 / 10 ^ 20 := by
        linarith only [hnext, (abs_sub_le_iff.mp (hz_ball k)).1]
      have hb : rvmMain ((ordAt k : ℝ) / 10 ^ 24 + 1 / 10 ^ 20) < (N : ℝ) + 2 :=
        (ords_bounds k).2.2.2
      linarith only [hb, rvmMain_mono ht_ge hhi]
  · -- Bound it from below using the last counted row, or the minimum at `2π`.
    by_cases hN : N = 0
    · rw [hN, Nat.cast_zero]
      linarith only [rvmMain_mono (le_refl _) ht_ge, rvmMain_two_pi]
    · let k : Fin 5598 := ⟨N - 1, by omega⟩
      have hprev : (z k).im ≤ t := hsegment.1 k (by change N - 1 < N; omega)
      have hlo : (ordAt k : ℝ) / 10 ^ 24 - 1 / 10 ^ 20 ≤ t := by
        linarith only [hprev, (abs_sub_le_iff.mp (hz_ball k)).2]
      have hcast : (k.val : ℝ) = (N : ℝ) - 1 := by
        change ((N - 1 : ℕ) : ℝ) = _
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hb := ords_bounds k
      linarith only [hcast, hb.2.2.1, rvmMain_mono hb.1 hlo]

end ZC
