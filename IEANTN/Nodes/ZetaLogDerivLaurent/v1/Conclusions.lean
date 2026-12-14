/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Node `ZetaLogDerivLaurent.v1`

Pipeline proof of the alternating-sign Laurent expansion of `-(ζ'/ζ)(s)` at `s = 1`
(Kalmynin's lemma / Chirre–Helfgott Lemma A.7), matching
`ZetaLogDerivValues.v1.logDeriv_laurent_alternating` verbatim.

Instead of bounding `|G(s)|` by interval-arithmetic box bisection in Arb, the solution derives
the entire expansion and strict positivity `a n > 0` uniformly for all `n` from two
Comparator-verified nodes with zero unproved leaves:

* `ZetaHadamard.v1.logDeriv_partial_fractions` (paired Hadamard partial fractions for `ζ'/ζ`), and
* `LowZeroes.v1.no_zeroes_below_first_ordinate` (`ζ` has no zeroes with `0 < Im ρ < 14.134725`).

Expanding the paired partial fraction at `w = 2` together with the Gauss series for
`Complex.digamma` around `s = 1` gives `a 0 = γ` and, for every `n ≥ 1`,
`a n = ∑_{k ≥ 0} (2k + 3)^{-(n+1)} + ∑_ρ (1 - ρ)^{-(n+1)}`.
Evaluating the paired partial fraction at `(s, w) = (0, 2)` and bounding `-(ζ'/ζ)(2)` below by
its first seven von Mangoldt terms gives `∑_ρ m_ρ / ‖1 - ρ‖² < 0.105 < 1 / 9`, whence the single
trivial-zero term `3^{-(n+1)}` strictly dominates the entire non-trivial zero sum for every `n ≥ 1`.
-/

namespace ZetaLogDerivLaurent.v1

/-- **The Laurent coefficients of `-ζ'/ζ` at `1` alternate in sign** (Kalmynin's lemma /
Chirre–Helfgott Lemma A.7).

`-ζ'/ζ(s) = 1/(s-1) + ∑_{n≥0} (-1)^{n+1} aₙ (s-1)ⁿ` for `s ≠ 1`, `‖s - 1‖ < 3`,
with every `aₙ > 0` and `a₀ = γ`, Euler's constant.

Identical statement (same canonical statement fingerprint) to
`ZetaLogDerivValues.v1.logDeriv_laurent_alternating`. -/
def logDeriv_laurent_alternating : Prop :=
  ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ a 0 = Real.eulerMascheroniConstant ∧
    ∀ s : ℂ, s ≠ 1 → ‖s - 1‖ < 3 →
      HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) * (a n : ℂ) * (s - 1) ^ n)
        (-(deriv riemannZeta s / riemannZeta s) - 1 / (s - 1))

end ZetaLogDerivLaurent.v1
