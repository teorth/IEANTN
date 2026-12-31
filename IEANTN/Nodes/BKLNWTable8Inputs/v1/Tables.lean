/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Vocabulary.Numerics

/-! # Five applications of Büthe's Theorem 1 for BKLNW Table 8 -/

namespace BKLNWTable8Inputs.v1

/-- `(log threshold, c, T, α, δ)`. These are new choices of parameters, not a
transcription. The first threshold is `10^19`, not `exp 40`. -/
noncomputable def rows : List (ℝ × ℝ × ℝ × ℝ × ℝ) :=
  [ (19 * Real.log 10, 25, 2900000000, 0.11, 1.93378e-8),
    (45, 28, 6000000000, 0.12, 1.09073e-8),
    (50, 31, 71000000000, 0.116, 1.11990e-9),
    (100, 33, 3000000000000, 0.06, 2.45299e-12),
    (200, 33, 3000000000000, 0.03, 1.92279e-12) ]

end BKLNWTable8Inputs.v1
