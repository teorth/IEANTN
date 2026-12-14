/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Nodes.ZeroCount.v2.Conclusions
import IEANTN.Nodes.ZetaZeroLocations.v1.Conclusions
import ZeroCountCert

/-!
# Solution: `ZeroCount.v2`

Proves `ZeroCount.v2.challenge_rvm_error_small` purely from
`ZetaZeroLocations.v1.located_0_1000` and `ZetaZeroLocations.v1.unique_0_1000`.
-/

namespace ZeroCountV2Solution

open IEANTN Real ZeroCount.v1 ZeroCountV2Cert

/-- Every `m ∈ ordinates_0_1000` with `(m : ℝ) / 10^24 ≤ 281` lies in `ords280`. -/
lemma mem_ords280_of_le {m : ℕ} (hm : m ∈ ZetaZeroLocations.v1.ordinates_0_1000)
    (hle : (m : ℝ) / 10 ^ 24 ≤ 281) : ∃ k : Fin 126, ordAt k = m := by
  rcases ordinates_mem_or_gt hm with h1 | h2
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h1
    exact ⟨⟨i, ords280_length ▸ hi⟩, rfl⟩
  · have hgt' : (281 : ℝ) * 10 ^ 24 < (m : ℝ) := by exact_mod_cast h2
    linarith

/-- If two points lie within `10^-20` of `ordAt i / 10^24` and `ordAt j / 10^24` for `i < j`,
then the first is strictly smaller than the second. -/
lemma im_lt_of_index_lt {i j : Fin 126} (hij : i < j) {y₁ y₂ : ℝ}
    (h1 : |y₁ - (ordAt i : ℝ) / 10 ^ 24| ≤ 1 / 10 ^ 20)
    (h2 : |y₂ - (ordAt j : ℝ) / 10 ^ 24| ≤ 1 / 10 ^ 20) :
    y₁ < y₂ := by
  have hsep := ords280_sep hij
  have hsep' : (ordAt i : ℝ) + 10 ^ 21 < (ordAt j : ℝ) := by
    exact_mod_cast hsep
  have h1u := (abs_sub_le_iff.mp h1).1
  have h2l := (abs_sub_le_iff.mp h2).2
  linarith

/-- Given `unique_0_1000` and `located_0_1000`, count the zeros in `(0, t]` for `0 < t ≤ 280`. -/
lemma zetaNClosed_eq_card
    (hloc : ZetaZeroLocations.v1.located_0_1000)
    (huniq : ZetaZeroLocations.v1.unique_0_1000)
    {t : ℝ} (ht280 : t ≤ 280) :
    ∃ z : Fin 126 → ℂ,
      (∀ k : Fin 126, |((z k).im) - (ordAt k : ℝ) / 10 ^ 24| ≤ 1 / 10 ^ 20) ∧
      StrictMono (fun k : Fin 126 => (z k).im) ∧
      zetaNClosed t = ((Finset.univ.filter (fun k : Fin 126 => (z k).im ≤ t)).card : ℝ) := by
  choose z hz_prop hz_uniq using fun k : Fin 126 => huniq (ordAt k) (ordAt_mem k)
  have hz_zero : ∀ k, z k ∈ zetaZeroes := fun k => (hz_prop k).1
  have hz_ball : ∀ k, |(z k).im - (ordAt k : ℝ) / 10 ^ 24| ≤ 1 / 10 ^ 20 :=
    fun k => (hz_prop k).2
  have hz_mono : StrictMono (fun k : Fin 126 => (z k).im) := fun i j hij =>
    im_lt_of_index_lt hij (hz_ball i) (hz_ball j)
  have hz_inj : Function.Injective z := fun i j hij => by
    have him : (z i).im = (z j).im := congrArg Complex.im hij
    exact hz_mono.injective him
  have hz_pos : ∀ k, 0 < (z k).im := fun k => by
    have hb := (ords280_bounds k).1
    have hball := (abs_sub_le_iff.mp (hz_ball k)).2
    have hpi : (0 : ℝ) < 2 * π := by positivity
    linarith
  have hz_le_280 : ∀ k, (z k).im ≤ 280 := fun k => by
    have hb := (ords280_bounds k).2.1
    have hball := (abs_sub_le_iff.mp (hz_ball k)).1
    linarith
  -- Identify the zero set `zetaZeroesIn Set.univ (Set.Ioc 0 t)` with the image of `F` under `z`.
  set F : Finset (Fin 126) := Finset.univ.filter (fun k : Fin 126 => (z k).im ≤ t)
  have hset : zetaZeroesIn Set.univ (Set.Ioc 0 t) = (F.image z : Set ℂ) := by
    ext s
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, F, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, ⟨hs0, hst⟩, hsz⟩
      have hs1000 : s ∈ zetaZeroesIn Set.univ (Set.Ioc 0 1000) :=
        ⟨trivial, ⟨hs0, hst.trans (by linarith)⟩, hsz⟩
      obtain ⟨-, -, m, hm_mem, hm_ball⟩ := hloc s hs1000
      have hm_le : (m : ℝ) / 10 ^ 24 ≤ 281 := by
        have hbl := (abs_sub_le_iff.mp hm_ball).2
        linarith
      obtain ⟨k, rfl⟩ := mem_ords280_of_le hm_mem hm_le
      have hseq : s = z k := hz_uniq k s ⟨hsz, hm_ball⟩
      exact ⟨k, hseq ▸ hst, hseq.symm⟩
    · rintro ⟨k, hkt, rfl⟩
      exact ⟨trivial, ⟨hz_pos k, hkt⟩, hz_zero k⟩
  -- Every element of `zetaZeroesIn Set.univ (Set.Ioc 0 t)` has `zetaOrder = 1`.
  have hord : ∀ ρ : zetaZeroesIn Set.univ (Set.Ioc 0 t), zetaOrder (ρ : ℂ) = 1 := by
    rintro ⟨s, ⟨-, ⟨hs0, hst⟩, hsz⟩⟩
    exact (hloc s ⟨trivial, ⟨hs0, hst.trans (by linarith)⟩, hsz⟩).2.1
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

/-- For a strictly monotone function `f : Fin n → ℝ`, the set `{k | f k ≤ t}` is an initial segment
of cardinality `N`: every `k < N` satisfies `f k ≤ t`, and every `k ≥ N` satisfies `t < f k`. -/
lemma filter_le_of_strictMono {n : ℕ} {f : Fin n → ℝ} (hf : StrictMono f) (t : ℝ) :
    let F := Finset.univ.filter (fun k : Fin n => f k ≤ t)
    (∀ k : Fin n, k.val < F.card → f k ≤ t) ∧
    (∀ k : Fin n, F.card ≤ k.val → t < f k) := by
  intro F
  have hdown : ∀ a b : Fin n, a ≤ b → b ∈ F → a ∈ F := by
    intro a b hab hb
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact (hf.monotone hab).trans hb
  -- Every element not in `F` is strictly larger than every element in `F`.
  have hcard_lt : ∀ k : Fin n, k ∉ F → F.card ≤ k.val := by
    intro k hk
    have hsub : F ⊆ Finset.univ.filter (fun j : Fin n => j.val < k.val) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hge
      have hle : k ≤ j := Fin.le_def.mpr (Nat.le_of_not_lt hge)
      exact hk (hdown k j hle hj)
    have hle := Finset.card_le_card hsub
    have hcount : (Finset.univ.filter (fun j : Fin n => j.val < k.val)).card = k.val := by
      have hbij : (Finset.univ.filter (fun j : Fin n => j.val < k.val)).card =
          (Finset.range k.val).card := by
        apply Finset.card_bij (fun j _ => j.val)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr hj
        · intro a _ b _ hab
          exact Fin.ext hab
        · intro m hm
          have hmk : m < k.val := Finset.mem_range.mp hm
          refine ⟨⟨m, hmk.trans k.isLt⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hmk
      rw [hbij, Finset.card_range]
    omega
  have hcard_ge : ∀ k : Fin n, k ∈ F → k.val < F.card := by
    intro k hk
    have hsub : Finset.univ.filter (fun j : Fin n => j.val ≤ k.val) ⊆ F := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hdown j k (Fin.le_def.mpr hj) hk
    have hle := Finset.card_le_card hsub
    have hcount : (Finset.univ.filter (fun j : Fin n => j.val ≤ k.val)).card = k.val + 1 := by
      have hbij : (Finset.univ.filter (fun j : Fin n => j.val ≤ k.val)).card =
          (Finset.range (k.val + 1)).card := by
        apply Finset.card_bij (fun j _ => j.val)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
        · intro a _ b _ hab
          exact Fin.ext hab
        · intro m hm
          have hmk : m ≤ k.val := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
          refine ⟨⟨m, Nat.lt_of_le_of_lt hmk k.isLt⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hmk
      rw [hbij, Finset.card_range]
    omega
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · by_contra hnot
    have hmem : k ∉ F := by simpa [F] using hnot
    exact absurd (hcard_lt k hmem) (Nat.not_le_of_lt hk)
  · by_contra hnot
    have hle : f k ≤ t := not_lt.mp hnot
    have hmem : k ∈ F := by simpa [F] using hle
    exact absurd (hcard_ge k hmem) (Nat.not_lt_of_ge hk)

end ZeroCountV2Solution

open ZeroCountV2Solution ZeroCountV2Cert ZeroCount.v1 Real in
theorem ZeroCount.v2.challenge_rvm_error_small
    (zetazerolocations_v1_located_0_1000 : ZetaZeroLocations.v1.located_0_1000)
    (zetazerolocations_v1_unique_0_1000 : ZetaZeroLocations.v1.unique_0_1000) :
    ZeroCount.v2.rvm_error_small := by
  intro t ht0 ht280
  obtain ⟨z, hz_ball, hz_mono, hcount⟩ :=
    zetaNClosed_eq_card zetazerolocations_v1_located_0_1000
      zetazerolocations_v1_unique_0_1000 ht280
  set F : Finset (Fin 126) := Finset.univ.filter (fun k : Fin 126 => (z k).im ≤ t)
  set N : ℕ := F.card
  have hN_le : N ≤ 126 := by
    have := Finset.card_le_univ F
    simpa [Fintype.card_fin] using this
  have ⟨hF_lt, hF_ge⟩ := filter_le_of_strictMono hz_mono t
  rw [hcount]
  by_cases ht_pi : t ≤ 2 * π
  · -- On `(0, 2π]`, no zero has ordinate ≤ t, so N = 0 and |rvmMain t| < 1.
    have hN0 : N = 0 := by
      by_contra hpos
      have h0lt : 0 < N := Nat.pos_of_ne_zero hpos
      have hz0_le : (z ⟨0, by norm_num⟩).im ≤ t := hF_lt ⟨0, by norm_num⟩ h0lt
      have hb0 := (ords280_bounds ⟨0, by norm_num⟩).1
      have hball0 := (abs_sub_le_iff.mp (hz_ball ⟨0, by norm_num⟩)).2
      -- Even sharper: ords280[0] >= 14 * 10^24, while 2 * pi < 7, so z 0 > 2*pi strictly!
      have hgt : 2 * π < (z ⟨0, by norm_num⟩).im := by
        have hm0 : (14 : ℝ) * 10 ^ 24 ≤ (ordAt ⟨0, by norm_num⟩ : ℝ) := by
          have : 14 * 10 ^ 24 ≤ ordAt ⟨0, by norm_num⟩ := by decide
          exact_mod_cast this
        have hpi := pi_lt_pi_hi
        unfold PI_HI at hpi
        linarith
      linarith
    rw [hN0, Nat.cast_zero, zero_sub, abs_neg]
    exact abs_rvmMain_lt_one_of_le_two_pi ht0 ht_pi
  · -- On `(2π, 280]`, `rvmMain` is monotone.
    have ht_gt_pi : 2 * π ≤ t := (lt_of_not_ge ht_pi).le
    rw [abs_lt]
    constructor
    · -- Want `-1 < (N : ℝ) - rvmMain t`, i.e., `rvmMain t < N + 1`.
      by_cases hN126 : N = 126
      · rw [hN126]
        have h1 : rvmMain t ≤ rvmMain 280 := rvmMain_mono ht_gt_pi ht280
        have h2 : rvmMain 280 < 127 := rvmMain_280_lt_127
        norm_num
        linarith
      · have hN_lt : N < 126 := lt_of_le_of_ne hN_le hN126
        let kN : Fin 126 := ⟨N, hN_lt⟩
        have ht_lt : t < (z kN).im := hF_ge kN (le_refl N)
        have hball := (abs_sub_le_iff.mp (hz_ball kN)).1
        have hbd := ords280_bounds kN
        have ht_le_hi : t ≤ (ordAt kN : ℝ) / 10 ^ 24 + 1 / 10 ^ 20 := by linarith
        have hmono := rvmMain_mono ht_gt_pi ht_le_hi
        have hhi : rvmMain ((ordAt kN : ℝ) / 10 ^ 24 + 1 / 10 ^ 20) < (N : ℝ) + 1 := hbd.2.2.2
        linarith
    · -- Want `(N : ℝ) - rvmMain t < 1`, i.e., `N - 1 < rvmMain t`.
      by_cases hN0 : N = 0
      · rw [hN0, Nat.cast_zero]
        have h1 : rvmMain (2 * π) ≤ rvmMain t := rvmMain_mono (le_refl _) ht_gt_pi
        rw [rvmMain_two_pi] at h1
        linarith
      · have hN_pos : 0 < N := Nat.pos_of_ne_zero hN0
        let kPrev : Fin 126 := ⟨N - 1, by omega⟩
        have hz_le_t : (z kPrev).im ≤ t := hF_lt kPrev (by change N - 1 < N; omega)
        have hball := (abs_sub_le_iff.mp (hz_ball kPrev)).2
        have hbd := ords280_bounds kPrev
        have hlo_le_t : (ordAt kPrev : ℝ) / 10 ^ 24 - 1 / 10 ^ 20 ≤ t := by linarith
        have hmono := rvmMain_mono hbd.1 hlo_le_t
        have hlo : ((N - 1 : ℕ) : ℝ) < rvmMain ((ordAt kPrev : ℝ) / 10 ^ 24 - 1 / 10 ^ 20) :=
          hbd.2.2.1
        have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.succ_le_of_lt hN_pos)]
          simp
        linarith
