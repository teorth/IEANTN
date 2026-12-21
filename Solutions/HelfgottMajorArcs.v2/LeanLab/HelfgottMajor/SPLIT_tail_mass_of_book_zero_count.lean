module

public import LeanLab.HelfgottMajor.SPLIT_tail_mass_of_book_count_and_mellin
public import LeanLab.HelfgottMajor.SPLIT_tail_window_book_mellin_neg
public import LeanLab.HelfgottMajor.MainAssembly123
public import LeanLab.HelfgottMajor.Prep1121A33Reduce
public import LeanLab.HelfgottMajor.Lemma41Frontier1122
public import LeanLab.HelfgottMajor.PolyaVinogradov123

/-!
P0014 Lemma 4.5 and Theorem 1.1, conditional on the cited book zero count.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor.SplitGaussian123

open Real S11TailSplit

/-- P0014 pages 40 to 42, Lemma 4.5, displays 4.33 to 4.35.
Conditional on the half weighted zero count of Helfgott Part I page 86, display 3.95. -/
theorem tail_mass_of_book_zero_count
    (hB : MainHyps123.BookZeroCount) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    Summable (fun ρ : TailIdx χ T => mellinMassTerm χ δ ρ.val) ∧
    (∑' ρ : TailIdx χ T, mellinMassTerm χ δ ρ.val) ≤
      4.226 * (TailIntegral123.expTailIntegral q T + TailIntegral123.gaussianTailIntegral q δ T) :=
  tail_mass_of_book_count_and_mellin hB book_mellin_opposite_sign_closed_strip q χ hχ δ T hT

/-- P0014 Theorem 1.1, page 3 and pages 56 to 57, in the lab formulation.
Conditional on the book count of Part I page 86, display 3.95, and the verified zeros
input in the lab statement. -/
theorem major_arcs_of_book_zero_count (hB : MainHyps123.BookZeroCount) : Decomp123.Theorem11 :=
  MainAssembly123.theorem_1_1_of_named Prep1121A33Reduce.helfgottA33_holds
    (fun _ _ χ hχ hq => PolyaVinogradov123.polya_vinogradov_4_20 χ hχ hq) hB
    (fun hCount q _ χ hχ δ T hT _ _ => (tail_mass_of_book_zero_count hCount q χ hχ δ T hT).2)
    (@Lemma41Frontier1122.lemma_4_1_gaussian_corrected_frontier)

end LeanLab.HelfgottMajor.SplitGaussian123
