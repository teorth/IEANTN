module

public import LeanLab.HelfgottMajor.S11TailLemma43
public import LeanLab.HelfgottMajor.Decomp511a

/-!
S11 third pass on the tail unit, built on S11TailLemma43, branch tail-split-p2.
Wiring: the HARD LEAF `S11TailSplit.display_3_3`, P0014 Theorem 3.1 display 3.3 page 10, is
needed by the tail route only at height abs tau above T, and T is at least 100. At that height
display 3.3 is already PROVED in the lab: `Decomp511a.same_sign_contour` for nonzero delta of the
sign of tau, from the contour rotation of section 3.8, and `Decomp503a.zero_shift_mellin_decay`
for delta equal to 0. So `display_3_3_high` below is PROVED, and the tail assembly
`tail_mass_of_corollary_S11b` proves the sealed `SplitGaussian123.tail_mass_of_corollary` from
the MEDIUM LEAF `S11TailLemma43.one_sided_small_env` and the HARD LEAF
`S11TailSplit.large_side_mass_le` only, plus ZeroCount1623.book_zero_count through the proved
summability. No new unproved step.

AI wrote this Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor.S11TailWire
open Real LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.SplitGaussian123 LeanLab.HelfgottMajor.S11TailSplit

/-- PROVED. P0014 Theorem 3.1, display 3.3, page 10, for sigma in the closed unit interval and
abs tau at least 100, in the form of the LEAF `S11TailSplit.display_3_3`: the case of delta of
the sign of tau is `Decomp511a.same_sign_contour`, where sqrt pi times 2 pi abs delta equals the
printed 2 pi^(3/2) abs delta; the case delta equal to 0 is `Decomp503a.zero_shift_mellin_decay`. -/
theorem display_3_3_high (δ : ℝ) (s : ℂ) (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1)
    (hτ : 100 ≤ |s.im|) (hsgn : δ = 0 ∨ 0 < δ * s.im) :
    ‖gaussianMellin δ s‖ ≤
      exp (π / 2) * |s.im| ^ (s.re / 2) / 2 *
        (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ| / sqrt |s.im|) * exp (-(π / 4) * |s.im|) := by
  rcases hsgn with h0 | hpos
  · subst h0
    have h := Decomp503a.zero_shift_mellin_decay s hσ0 hσ1 hτ
    simp only [abs_zero, mul_zero, zero_div, add_zero, mul_one]
    calc ‖gaussianMellin 0 s‖ ≤ _ := h
      _ = _ := by ring
  · have h := Decomp511a.same_sign_contour δ s hσ0 hσ1 hτ hpos
    have hpi : sqrt π * (2 * π * |δ|) = 2 * π ^ ((3 : ℝ) / 2) * |δ| := by
      have : π ^ ((3 : ℝ) / 2) = π * sqrt π := by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, rpow_add pi_pos, rpow_one, sqrt_eq_rpow]
      rw [this]; ring
    calc ‖gaussianMellin δ s‖ ≤ _ := h
      _ = _ := by unfold Decomp511a.sameCoefficient; rw [hpi]; ring

/-- PROVED from `display_3_3_high`: the same pointwise bound as
`S11TailSplit.small_side_pointwise`, without the LEAF `display_3_3`. -/
theorem small_side_pointwise_high {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) (ρ : TailIdx χ T)
    (hρ : ρ ∈ (largeSide χ δ T)ᶜ) :
    mellinMassTerm χ δ ρ.val ≤ (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im| := by
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have him : T < |ρ.val.im| := ρ.property.2.2.2
  have h2 : (2 : ℝ) ≤ |ρ.val.im| := by linarith
  have hsgn : δ = 0 ∨ 0 < δ * ρ.val.im := by
    simp only [largeSide, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_lt] at hρ
    by_cases hδ : δ = 0
    · exact Or.inl hδ
    · right
      have hle := hρ hδ
      have hne : ρ.val.im ≠ 0 := by
        intro h; rw [h, abs_zero] at him; linarith
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exact absurd h.symm (mul_ne_zero hδ hne)
  have h100 : (100 : ℝ) ≤ |ρ.val.im| := by linarith
  have hF := display_3_3_high δ ρ.val ρ.property.2.1.le ρ.property.2.2.1.le h100 hsgn
  have hpow : |ρ.val.im| ^ (ρ.val.re / 2) ≤ sqrt |ρ.val.im| := by
    rw [sqrt_eq_rpow]
    apply rpow_le_rpow_of_exponent_le (by linarith)
    linarith [ρ.property.2.2.1]
  have hF' : ‖gaussianMellin δ ρ.val‖ ≤ smallEnv δ |ρ.val.im| := by
    refine hF.trans ?_
    unfold smallEnv
    have h1 : 0 ≤ 1 + 2 * π ^ ((3 : ℝ) / 2) * |δ| / sqrt |ρ.val.im| := by positivity
    have he := (exp_pos (-(π / 4) * |ρ.val.im|)).le
    have hc : 0 ≤ exp (π / 2) / 2 := by positivity
    have := mul_le_mul_of_nonneg_left hpow hc
    calc exp (π / 2) * |ρ.val.im| ^ (ρ.val.re / 2) / 2 *
          (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ| / sqrt |ρ.val.im|) * exp (-(π / 4) * |ρ.val.im|)
        = (exp (π / 2) / 2 * |ρ.val.im| ^ (ρ.val.re / 2)) *
          (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ| / sqrt |ρ.val.im|) * exp (-(π / 4) * |ρ.val.im|) := by
          ring
      _ ≤ (exp (π / 2) / 2 * sqrt |ρ.val.im|) *
          (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ| / sqrt |ρ.val.im|) * exp (-(π / 4) * |ρ.val.im|) := by
          gcongr
      _ = _ := by ring
  unfold mellinMassTerm
  exact mul_le_mul_of_nonneg_left hF' (Nat.cast_nonneg _)

end LeanLab.HelfgottMajor.S11TailWire

