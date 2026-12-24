/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.BKLNW.v1.Tables

/-!
# Tables: `BKLNW.v4`

`BKLNW.v1.table15` with one value rounded up. Data only; what is claimed about it is
`thm_1b_table` in `Conclusions.lean`.
-/

namespace BKLNW.v4

/-- **Table 15 with `M₁` in the row `b = log 10¹⁰` raised from `3.7787 · 10⁻⁴` to
`3.7788 · 10⁻⁴`.** Every other row, and the other four values of this one, are
`BKLNW.v1.table15` unchanged; the row is index `9` there, counting the `b = 0` row as `0`.

Built from `BKLNW.v1.table15` rather than copied, so the 85 untouched rows cannot drift from the
transcription that was checked against the paper's LaTeX and against PrimeNumberTheoremAnd.

Why this value: `M₁` in this row is the paper's Table 13 entry `𝒟₁(10¹⁰, 2 · 10¹⁰) = 3.77870 · 10⁻⁴`
at five figures, and Table 15 rounds Table 13 up (`8.75253 · 10⁻³` becomes
`8.7526 · 10⁻³` two columns over, and `1.85559 · 10⁻⁴` becomes `1.8556 · 10⁻⁴` in the row
`log(5 · 10¹⁰)`). Table 13's six figures hide the excess: the true supremum is `3.7787000056 · 10⁻⁴`,
approached as `x` tends to the prime `11467849447` from below, so rounding it up gives
`3.7788 · 10⁻⁴`. See issue #369. -/
noncomputable def table15 : List (ℝ × (Fin 5 → ℝ)) :=
  BKLNW.v1.table15.set 9 (Real.log 1e10, ![3.7788e-4, 8.7526e-3, 2.0274e-1, 5.7184e1, 1.3441e5])

end BKLNW.v4
