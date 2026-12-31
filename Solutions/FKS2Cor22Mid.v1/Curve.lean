/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Stieltjes
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Mid22
open Real IEANTN

noncomputable def F (t : ℝ) : ℝ :=
  (t / 5.5666305) ^ ((3 : ℝ) / 2) * exp (-2 * √(t / 5.5666305))

noncomputable def C (t : ℝ) : ℝ :=
  if t ≤ 1000 then 4 else if t ≤ 4000 then 114 else 121.057

lemma F_pos {t : ℝ} (ht : 0 < t) : 0 < F t := by
  unfold F
  positivity

end Mid22
