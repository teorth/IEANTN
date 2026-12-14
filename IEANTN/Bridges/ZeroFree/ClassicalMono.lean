/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard (AI-assisted)
-/
import IEANTN.Nodes.MTY.v1.Conclusions
import IEANTN.Nodes.MT.v1.Conclusions
import IEANTN.Nodes.Kadiri2005.v1.Conclusions

/-!
# Bridge: Monotonicity of `ClassicalZeroFreeRegion` (`MTY.v1` → `MT.v1`, `Kadiri2005.v1`)

A smaller constant `R > 0` and a smaller height threshold `t₀ > 1` yield a strictly wider
classical zero-free region `{σ + i t | t ≥ t₀, σ ≥ 1 − 1 / (R log t)}`. Consequently,
Mossinghoff–Trudgian–Yang's `R = 5.558691` (`MTY.v1.classical_zero_free_region`) implies both
Mossinghoff–Trudgian's sharpened `R = 5.5666305` (`MT.v1.zero_free_region_sharpened`) and
unsharpened `R = 5.573412` (`MT.v1.zero_free_region`), as well as Kadiri's `R = 5.69693`
(`Kadiri2005.v1.zero_free_region`).

## Why these are spare justifications rather than designated grounds

Each target node (`MT.v1`, `Kadiri2005.v1`) records what earlier papers established and fed into
downstream work on their own terms. Designating `MTY.v1` would obscure that historical provenance.
Keeping these bridges as spare `bridged` justifications (matching `IEANTN/Bridges/Platt/`) keeps
the cross-paper implications compiled in the core build on every push while allowing downstream
consumers to re-ground on `MTY.v1` once it acquires a stronger justification.
-/

namespace IEANTN.Bridges.ZeroFree

open IEANTN

/-- `ClassicalZeroFreeRegion` is monotone in both the constant `R` and the height threshold `t₀`:
a smaller `R > 0` and a smaller `t₀ > 1` give a larger zero-free region. -/
theorem classicalZeroFreeRegion_mono {R₁ R₂ t₁ t₂ : ℝ}
    (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂) (ht₁ : 1 < t₁) (ht : t₁ ≤ t₂)
    (h : ClassicalZeroFreeRegion R₁ t₁) :
    ClassicalZeroFreeRegion R₂ t₂ := by
  intro σ t ht₂ hσ
  have ht₁_le : t₁ ≤ t := le_trans ht ht₂
  have hlog : 0 < Real.log t := Real.log_pos (lt_of_lt_of_le ht₁ ht₁_le)
  have hdenom₁ : 0 < R₁ * Real.log t := mul_pos hR₁ hlog
  have hmul : R₁ * Real.log t ≤ R₂ * Real.log t :=
    mul_le_mul_of_nonneg_right hR hlog.le
  have hdiv : 1 / (R₂ * Real.log t) ≤ 1 / (R₁ * Real.log t) :=
    one_div_le_one_div_of_le hdenom₁ hmul
  exact h σ t ht₁_le (by linarith)

/-- `MTY.v1` (`R = 5.558691`, `t₀ = 2`) implies `MT.v1.zero_free_region_sharpened`
(`R = 5.5666305`, `t₀ = 2`). -/
theorem bridge_mty_to_mt_sharpened (h : MTY.v1.classical_zero_free_region) :
    MT.v1.zero_free_region_sharpened :=
  classicalZeroFreeRegion_mono (by norm_num) (by norm_num) (by norm_num) le_rfl h

/-- `MTY.v1` (`R = 5.558691`, `t₀ = 2`) implies `MT.v1.zero_free_region`
(`R = 5.573412`, `t₀ = 2`). -/
theorem bridge_mty_to_mt (h : MTY.v1.classical_zero_free_region) :
    MT.v1.zero_free_region :=
  classicalZeroFreeRegion_mono (by norm_num) (by norm_num) (by norm_num) le_rfl h

/-- `MTY.v1` (`R = 5.558691`, `t₀ = 2`) implies `Kadiri2005.v1.zero_free_region`
(`R = 5.69693`, `t₀ = 2`). -/
theorem bridge_mty_to_kadiri2005 (h : MTY.v1.classical_zero_free_region) :
    Kadiri2005.v1.zero_free_region :=
  classicalZeroFreeRegion_mono (by norm_num) (by norm_num) (by norm_num) le_rfl h

end IEANTN.Bridges.ZeroFree
