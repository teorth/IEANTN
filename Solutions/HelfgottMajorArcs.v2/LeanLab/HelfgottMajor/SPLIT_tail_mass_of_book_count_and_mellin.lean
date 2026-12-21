module

public import LeanLab.HelfgottMajor.SPLIT_bookEnv_pair_of_mellin
public import LeanLab.HelfgottMajor.SPLIT_book_tail_pair_budget
public import LeanLab.HelfgottMajor.SPLIT_small_side_mass_of_book_765
public import LeanLab.HelfgottMajor.TailZeroShift1129
public import LeanLab.HelfgottMajor.S16TailWired
public import LeanLab.HelfgottMajor.UpperWeightedTail748

/-!
The paired Gaussian tail with the two cited book estimates explicit.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor
open Real MeasureTheory LeanLab.HelfgottArcs
open SplitGaussian123 S11TailSplit S16LargeSide S16LargeCount
open scoped ComplexConjugate

/-- LEAF. Class MEDIUM. P0014 pages 40 to 42, Lemma 4.5, with
Helfgott Part IV pages 380 and 431 and pages 437 to 439. Conjugate
reflection pairs the opposite sign Mellin terms across the critical
line at fixed ordinate. Retain the count endpoint on that half plane. -/
theorem tail_mass_of_book_count_and_mellin
    (hB : MainHyps123.BookZeroCount) (hM : type_of% @S16LargeSide.book_theorem_15_1)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (δ T : ℝ) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    Summable (fun ρ : TailIdx χ T => mellinMassTerm χ δ ρ.val) ∧
    (∑' ρ : TailIdx χ T, mellinMassTerm χ δ ρ.val) ≤
      4.226 * (TailIntegral123.expTailIntegral q T + TailIntegral123.gaussianTailIntegral q δ T) := by
  have h100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 ≤ T := by linarith
  let m := fun ρ : TailIdx χ T => mellinMassTerm χ δ ρ.val
  let S := largeSide χ δ T
  obtain ⟨hsSmall, hsmall⟩ := small_side_mass_of_book_765 hB q χ hχ δ T hT
  change Summable (Set.indicator Sᶜ m) at hsSmall
  change (∑' ρ, Set.indicator Sᶜ m ρ) ≤ _ at hsmall
  by_cases hδ : δ = 0
  · subst δ
    have hS : S = ∅ := by ext ρ; simp [S, largeSide]
    rw [hS, Set.compl_empty, Set.indicator_univ] at hsSmall hsmall
    rw [TailIntegral123.gaussianTailIntegral, ite_eq_left rfl, add_zero]
    exact ⟨hsSmall, hsmall.trans (S16SmallBound.small_bound_zero_shift_proved q T h100)⟩
  have h4 : 4 * π * |δ| ≤ T := by
    have hp : 0 ≤ π * |δ| := by positivity
    nlinarith only [(le_max_left (4 * π ^ 2 * |δ|) (100 : ℝ)).trans hT,
      mul_nonneg (show 0 ≤ π - 1 by linarith [pi_gt_three]) hp]
  have h40 : max (4 * π * |δ|) 40 ≤ T := max_le h4 (by linarith)
  have hf := S16TailWired.bookEnv_antitone_wired δ T hδ h40
  have hfi := S16EnvProof.bookEnv_integrable_S16 q δ T hδ h40
  have hfn (t : ℝ) (ht : T ≤ t) : 0 ≤ bookEnv δ t :=
    bookEnv_nonneg δ (by linarith)
  have hup (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) :=
    upper_weighted_tail_of_book_count ψ h100 (fun t ht => hB q ψ hψ (hT1.trans ht))
      (bookEnv δ) hf hfn hfi
  let g := fun ρ : TailIdx χ T => Set.indicator S
    (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) * bookEnv δ |ρ.val.im|) ρ
  have hg : Summable g ∧ (∑' ρ, g ρ) ≤
      (∫ t in Set.Ioi T, bookEnv δ t * TailIntegral123.countDensity q t) +
        2 * bookEnv δ T * ZeroCount1623.bookError q T := by
    rcases lt_or_gt_of_ne hδ with hneg | hpos
    · obtain ⟨hss, hsb⟩ := hup χ hχ
      have h := large_hasSum_of_neg χ hneg hT0 (bookEnv δ) _ hss.hasSum
      exact ⟨h.summable, h.tsum_eq.trans_le hsb⟩
    · obtain ⟨hss, hsb⟩ := hup χ⁻¹ (TailZeroShift1129.isPrimitive_inv hχ)
      have h := large_hasSum_of_pos χ hpos hT0 (bookEnv δ) _ hss.hasSum
      exact ⟨h.summable, h.tsum_eq.trans_le hsb⟩
  let e := TailZeroShift1129.oneSubConjEquiv hχ T
  let mS := Set.indicator S m
  have hpair (ρ : TailIdx χ T) : mS ρ + mS (e ρ) ≤ (7 / 6) * g ρ := by
    have hvalue : (e ρ).val = 1 - conj ρ.val := rfl
    have him : (e ρ).val.im = ρ.val.im := by rw [hvalue]; simp
    have hmem : e ρ ∈ S ↔ ρ ∈ S := by
      change (δ ≠ 0 ∧ δ * (e ρ).val.im < 0) ↔ (δ ≠ 0 ∧ δ * ρ.val.im < 0)
      rw [him]
    by_cases hρ : ρ ∈ S
    · have hρ' : e ρ ∈ S := hmem.mpr hρ
      have h := bookEnv_pair_of_mellin hM δ ρ.val ρ.property.2.1.le
        ρ.property.2.2.1.le hδ hρ.2 (hT.trans ρ.property.2.2.2.le)
      have hm := TailZeroShift1129.mult_one_sub_conj hχ ⟨ρ.property.2.1, ρ.property.2.2.1⟩
      have hb := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (ZeroCount1623.mult χ ρ.val))
      dsimp only [mS, g]
      rw [Set.indicator_of_mem hρ, Set.indicator_of_mem hρ', Set.indicator_of_mem hρ]
      change (ZeroCount1623.mult χ ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ +
        (ZeroCount1623.mult χ (e ρ).val : ℝ) * ‖gaussianMellin δ (e ρ).val‖ ≤
        (7 / 6) * ((ZeroCount1623.mult χ ρ.val : ℝ) * bookEnv δ |ρ.val.im|)
      rw [hvalue, hm]
      linarith only [hb]
    · have hρ' : e ρ ∉ S := fun he => hρ (hmem.mp he)
      dsimp only [mS, g]
      rw [Set.indicator_of_notMem hρ, Set.indicator_of_notMem hρ', Set.indicator_of_notMem hρ]
      norm_num
  have hm0 (ρ : TailIdx χ T) : 0 ≤ mS ρ := by
    apply Set.indicator_nonneg
    intro z _
    dsimp [m, mellinMassTerm]
    positivity
  have hmS : Summable mS := Summable.of_nonneg_of_le hm0
    (fun ρ => (le_add_of_nonneg_right (hm0 (e ρ))).trans (hpair ρ))
    (hg.1.mul_left (7 / 6))
  have hlarge : (∑' ρ, mS ρ) ≤
      (7 / 12) * ((∫ t in Set.Ioi T, bookEnv δ t * TailIntegral123.countDensity q t) +
        2 * bookEnv δ T * ZeroCount1623.bookError q T) := by
    have hsPair : Summable (fun ρ => mS ρ + mS (e ρ)) :=
      hmS.add ((e.summable_iff (f := mS)).mpr hmS)
    have hle := hsPair.tsum_le_tsum hpair (hg.1.mul_left (7 / 6))
    rw [← Prep1121TailReal.two_mul_tsum_eq_tsum_add e hmS, tsum_mul_left] at hle
    linarith only [hle, hg.2]
  have hdecomp : (fun ρ => mS ρ + Set.indicator Sᶜ m ρ) = m :=
    funext (Set.indicator_self_add_compl_apply S m)
  have hsum : Summable m := hdecomp ▸ hmS.add hsSmall
  refine ⟨hsum, ?_⟩
  change (∑' ρ, m ρ) ≤ _
  have hsumEq := hmS.tsum_add hsSmall
  change (∑' ρ, (mS ρ + Set.indicator Sᶜ m ρ)) =
    (∑' ρ, mS ρ) + (∑' ρ, Set.indicator Sᶜ m ρ) at hsumEq
  rw [hdecomp] at hsumEq
  rw [hsumEq]
  have hb := book_tail_pair_budget q δ T hδ hT
  linarith only [hlarge, hb, hsmall]

/-- The cited inputs give the exact sealed tail statement. -/
example (hB : MainHyps123.BookZeroCount) (hM : type_of% @S16LargeSide.book_theorem_15_1) :
    SplitGaussian123.tail_mass_of_corollary := by
  intro q _ χ hχ δ T hT _ _
  exact tail_mass_of_book_count_and_mellin hB hM q χ hχ δ T hT

end LeanLab.HelfgottMajor
