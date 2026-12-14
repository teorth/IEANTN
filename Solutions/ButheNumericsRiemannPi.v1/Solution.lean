/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Nodes.ButheNumerics.v1.Conclusions
import IEANTN.Nodes.ButheNumericsRiemannPi.v1.Conclusions
import SmallRange
import LargeRange

/-!
# Solution: `ButheNumericsRiemannPi.v1`

Proves `ButheNumericsRiemannPi.v1.challenge_li_minus_riemann_pi_below_1e7` (matching
`ButheNumerics.v1.li_minus_riemann_pi_below_1e7` verbatim) solely from
`ButheNumerics.v1.eq_6_2`, with 0 `sorry`, 0 `native_decide`, and standard axioms only.
-/

theorem ButheNumericsRiemannPi.v1.challenge_li_minus_riemann_pi_below_1e7
    (buthenumerics_v1_eq_6_2 : ButheNumerics.v1.eq_6_2) :
    ButheNumericsRiemannPi.v1.li_minus_riemann_pi_below_1e7 := by
  intro x hx2 hx1e7
  have hmargin : IEANTN.margin 0 = 1 := by simp [IEANTN.margin]
  rw [hmargin, one_mul]
  obtain ⟨hsmall, hClo, hChi⟩ := ButheNumericsRiemannPi.v1.Dev.small_range_and_C3000
  rcases le_or_gt x 3000 with hle | hgt
  · exact hsmall x hx2 hle
  · exact ButheNumericsRiemannPi.v1.Dev.large_range_bound
      buthenumerics_v1_eq_6_2 hClo hChi x hgt.le hx1e7
