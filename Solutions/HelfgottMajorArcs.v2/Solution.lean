/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import IEANTN.Nodes.HelfgottMajorArcs.v2.Conclusions
import IEANTN.Nodes.HelfgottTernary.v1.Conclusions
import IEANTN.Nodes.Platt2016.v1.Conclusions
import LeanLab.HelfgottMajor.SPLIT_tail_mass_of_book_zero_count

/-!
# Solution: `HelfgottMajorArcs.v2`

Theorem 1.1 of Helfgott, Major arcs for Goldbach's problem, arXiv:1305.2897v4, page 3, from its two
imports. The development under `LeanLab/` ends in `major_arcs_of_book_zero_count`. This file
converts the imports and the conclusion.

* `Platt2016.v1.theorem_10_1` gives the verification that the paper quotes in Section 1.2.
* `HelfgottTernary.v1.zero_count_3_95` is the zero count of the development, summed over a finite
  set there and by `finsum` in the node.
* The weight of the development is `0` for `t ≤ 0`, so its sum and its transform are those of the
  node.
-/

namespace HelfgottMajorArcsV2Sol

open LeanLab.HelfgottMajor LeanLab.HelfgottArcs Real

/-- Theorem 10.1 of Platt covers the zeros that Helfgott quotes: a larger height for odd `q`, the same height for even `q`. -/
theorem platt_gives (h : Platt2016.v1.theorem_10_1) : HelfgottInput := by
  intro q _ χ hχ s hs h0 h1 hc
  have hq : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rcases hc with ⟨ho, hq3, hi⟩ | ⟨he, hq4, hi⟩
  · exact h q χ hχ (by omega) s hs h0 h1 (hi.trans (le_max_left _ _))
  · refine h q χ hχ hq4 s hs h0 h1 (hi.trans ?_)
    rw [ite_eq_left he, add_comm]

/-- The count of the node, a `finsum` over a set, is the count of the development, a sum over a finite set. -/
theorem count_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) :
    HelfgottTernary.v1.zeroCount χ T = ZeroCount1623.bookCount χ T := by
  classical
  unfold HelfgottTernary.v1.zeroCount ZeroCount1623.bookCount
  have hset : {ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      0 ≤ ρ.im ∧ ρ.im ≤ T} =
      ↑((ZeroCount1623.stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im)) := by
    ext ρ
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Set.Finite.mem_toFinset,
      ZeroCount1623.stripZeros]
    constructor
    · rintro ⟨a, b, c, d, e⟩; exact ⟨⟨a, b, c, by rwa [abs_of_nonneg d]⟩, d⟩
    · rintro ⟨⟨a, b, c, e⟩, d⟩; exact ⟨a, b, c, d, by rwa [abs_of_nonneg d] at e⟩
  rw [hset, finsum_mem_coe_finset]
  rfl

/-- The imported count is display 3.95 in the form that the development uses. -/
theorem count_gives (h : HelfgottTernary.v1.zero_count_3_95) : MainHyps123.BookZeroCount := by
  intro q _ χ hχ T hT
  have := h q χ hχ T hT
  rw [count_eq] at this
  exact this

/-- The sums agree for `x > 0`: the term `n = 0` vanishes, and the one-sided weight is the Gaussian at `n / x > 0`. -/
theorem schi_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (δ : ℝ) {x : ℝ} (hx : 0 < x) :
    HelfgottMajorArcs.v2.twistedSum χ δ x = Schi etaHeart χ δ x := by
  unfold HelfgottMajorArcs.v2.twistedSum Schi
  congr 1; ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : 0 < (n:ℝ) / x := by positivity
    simp only [etaHeart, ite_eq_left this]
    rfl

/-- The integral over `(0, ∞)` is the transform of the one-sided weight at `-δ`. -/
theorem transform_eq (δ : ℝ) :
    HelfgottMajorArcs.v2.gaussianTransform δ = fhat etaHeart (-δ) := by
  unfold HelfgottMajorArcs.v2.gaussianTransform fhat
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
  congr 1; ext t
  by_cases ht : 0 < t
  · rw [Set.indicator_of_mem (Set.mem_Ioi.2 ht)]
    simp only [etaHeart, ite_eq_left ht]
    have : -(t * -δ) = δ * t := by ring
    rw [this]; rfl
  · rw [Set.indicator_of_notMem (by simpa using ht)]
    simp [etaHeart, ht]

/-- Theorem 1.1 in the form of the development gives the conclusion of the node. -/
theorem matches_node (hP : Platt2016.v1.theorem_10_1) (hT : Decomp123.Theorem11) :
    HelfgottMajorArcs.v2.theorem_1_1 := by
  intro x hx q _ hq χ hχ δ hδ
  have h := hT (platt_gives hP) x hx q hq χ hχ δ hδ
  have hx0 : 0 < x := by linarith
  unfold MajorShape at h
  rw [schi_eq χ δ hx0, transform_eq]
  exact h

end HelfgottMajorArcsV2Sol

theorem HelfgottMajorArcs.v2.challenge_theorem_1_1
    (platt2016_v1_theorem_10_1 : Platt2016.v1.theorem_10_1)
    (helfgottternary_v1_zero_count_3_95 : HelfgottTernary.v1.zero_count_3_95) :
    HelfgottMajorArcs.v2.theorem_1_1 :=
  HelfgottMajorArcsV2Sol.matches_node platt2016_v1_theorem_10_1
    (LeanLab.HelfgottMajor.SplitGaussian123.major_arcs_of_book_zero_count
      (HelfgottMajorArcsV2Sol.count_gives helfgottternary_v1_zero_count_3_95))
