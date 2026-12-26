module

public import LeanLab.HelfgottMajor.S11TailSmallProofs
public import LeanLab.HelfgottMajor.S11TailWire

/-!
The small side of the tail with the cited count as a hypothesis.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor
open Real MeasureTheory LeanLab.HelfgottArcs
open SplitGaussian123 S11TailSplit S11TailSmallLayer

private theorem small_env_sum_of_book (hB : MainHyps123.BookZeroCount) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    Summable (fun ρ : TailIdx χ T =>
      (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im|) ∧
    (∑' ρ : TailIdx χ T, (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im|) ≤
      smallBound q δ T := by
  have hT1 : (1 : ℝ) ≤ T := by have := (le_max_right _ _).trans hT; linarith
  set U : ℝ → ℝ := fun t => 2 * (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
    2 * (ZeroCount1623.bookError q t + ZeroCount1623.bookError q T) with hUdef
  obtain ⟨hgint, -⟩ := S11TailSmallProofs.smallEnv_eq_integral δ hT1
  obtain ⟨hgU, hint⟩ := S11TailSmallProofs.small_ibp q δ hT1
  have hU : ∀ t, T < t →
      Prep1121TailRepair.twoSidedCount χ t - Prep1121TailRepair.twoSidedCount χ T ≤ U t :=
    fun t ht => Prep1121TailRepair.count_increment_le hB χ hχ hT1 ht.le
  obtain ⟨hsum, hle⟩ := Prep1121TailRepair.layer_cake_le χ T (smallEnvDeriv δ) U
    (fun t ht => smallEnvDeriv_nonneg δ (hT1.trans ht.le)) hgint hU hgU
  have hpt : ∀ ρ : TailIdx χ T,
      (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im| =
        (ZeroCount1623.mult χ ρ.val : ℝ) * ∫ t in Set.Ioi |ρ.val.im|, smallEnvDeriv δ t := by
    intro ρ
    have h1 : (1 : ℝ) ≤ |ρ.val.im| := by linarith [ρ.property.2.2.2]
    rw [(S11TailSmallProofs.smallEnv_eq_integral δ h1).2]
  have hfun : (fun ρ : TailIdx χ T =>
      (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im|) =
      fun ρ : TailIdx χ T =>
        (ZeroCount1623.mult χ ρ.val : ℝ) * ∫ t in Set.Ioi |ρ.val.im|, smallEnvDeriv δ t :=
    funext hpt
  have hdens := S11TailSmallProofs.small_density_le q δ hT1
  refine ⟨hfun ▸ hsum, ?_⟩
  rw [hfun]
  refine hle.trans ?_
  rw [hint]
  unfold smallBound
  linarith

/-- LEAF. Class MEDIUM. P0014 pages 10 and 38 to 41, display 3.3 and
Lemmas 4.3 and 4.5. The same sign half plane is bounded by the small
side allowance from the cited one sided count with its cutoff term. -/
theorem small_side_mass_of_book_765 (hB : MainHyps123.BookZeroCount) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    Summable (fun ρ : TailIdx χ T =>
      Set.indicator (largeSide χ δ T)ᶜ (fun ρ => mellinMassTerm χ δ ρ.val) ρ) ∧
    (∑' ρ : TailIdx χ T,
      Set.indicator (largeSide χ δ T)ᶜ (fun ρ => mellinMassTerm χ δ ρ.val) ρ) ≤
      smallBound q δ T := by
  obtain ⟨hs, hb⟩ := small_env_sum_of_book hB q χ hχ δ T hT
  have hle : ∀ ρ : TailIdx χ T,
      Set.indicator (largeSide χ δ T)ᶜ (fun ρ => mellinMassTerm χ δ ρ.val) ρ ≤
        (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im| := by
    intro ρ
    by_cases hρ : ρ ∈ (largeSide χ δ T)ᶜ
    · rw [Set.indicator_of_mem hρ]
      exact S11TailWire.small_side_pointwise_high χ δ T hT ρ hρ
    · rw [Set.indicator_of_notMem hρ]
      exact mul_nonneg (Nat.cast_nonneg _) (smallEnv_nonneg δ (abs_nonneg _))
  have hnn : ∀ ρ : TailIdx χ T,
      0 ≤ Set.indicator (largeSide χ δ T)ᶜ (fun ρ => mellinMassTerm χ δ ρ.val) ρ := by
    intro ρ
    apply Set.indicator_nonneg
    intro ρ _
    unfold mellinMassTerm
    positivity
  have hsi := Summable.of_nonneg_of_le hnn hle hs
  exact ⟨hsi, (hsi.tsum_le_tsum hle hs).trans hb⟩

end LeanLab.HelfgottMajor
