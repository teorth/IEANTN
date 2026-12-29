/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.LSeries.Nonvanishing
import IEANTN.Nodes.Kadiri2005.v1.Conclusions
import IEANTN.Nodes.Wedeniwski.v1.Conclusions

/-!
# Examples for `Wedeniwski.v1`

Split Kadiri's region at the precise ZetaGrid height she quotes.
-/

namespace Wedeniwski.v1.Examples

/-- Given the verification, only the open tail remains to prove. Already at `t = 2` the
left edge of Kadiri's region lies strictly to the right of the critical line. The portion
with `σ ≥ 1` is not covered by the verification and uses nonvanishing separately. -/
example (h : rh_up_to) : Kadiri2005.v1.zero_free_region ↔
    ∀ σ t : ℝ, 3330657430.697 < t → 1 - 1 / (5.69693 * Real.log t) ≤ σ →
      riemannZeta (σ + t * Complex.I) ≠ 0 := by
  refine ⟨fun hk σ t ht => hk σ t (by linarith), ?_⟩
  intro htail σ t ht hσ
  rcases lt_or_ge 3330657430.697 t with hhigh | hlow
  · exact htail σ t hhigh hσ
  have hlog : 2 < 5.69693 * Real.log t := by
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) ht, Real.log_two_gt_d9]
  have hβ : 1 / 2 < σ := by
    have : 1 / (5.69693 * Real.log t) < 1 / 2 := by
      rw [div_lt_iff₀ (by linarith : 0 < 5.69693 * Real.log t)]
      linarith
    linarith
  rcases lt_or_ge σ 1 with hlt | hge
  · intro hz
    exact h.false ⟨σ + t * Complex.I, by simpa using And.intro hβ hlt,
      by simpa using And.intro (by linarith : 0 ≤ t) hlow, hz⟩
  · exact riemannZeta_ne_zero_of_one_le_re (by simpa using hge)

end Wedeniwski.v1.Examples
