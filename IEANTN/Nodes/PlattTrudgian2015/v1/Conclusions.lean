/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Vocabulary.Zeta

/-!
# Node `PlattTrudgian2015.v1`

Platt and Trudgian, *An improved explicit bound on `|ζ(1/2 + it)|`*, J. Number Theory 147 (2015),
842–851; [arXiv:1402.3953](https://arxiv.org/abs/1402.3953).

The paper proves `|ζ(1/2 + it)| ≤ 0.732 t^{1/6} log t` for `t ≥ 2`. It splits at `5.867 · 10⁹`:
below that the bound comes from a computation and the `t^{1/4}` bound, above it from Cheng and
Graham's exponential sum lemmas with adjustments. Those include Cheng and Graham's Lemma 3, which
is erroneous. `HiaryPatelYang.v1`'s `0.618` covers the printed `0.732` for `t ≥ 3`, and
`IEANTN/Bridges/PlattTrudgian2015/FromHiaryPatelYang.lean` derives Theorem 1 from it and the
small-`t` lemma.

Numbering below is that of the arXiv v2 source.
-/

namespace PlattTrudgian2015.v1

open IEANTN

/-- **Lemma 4** (proof of Theorem 1 for small `t`). `|ζ(1/2 + it)| < 0.732 · t^{1/6} · log t` for
every `t ∈ [2, 5.867 · 10⁹]`. The inequality is strict and the interval closed, as printed. -/
def lemma_small_t : Prop :=
  ∀ t : ℝ, 2 ≤ t → t ≤ 5.867e9 →
    ‖riemannZeta (1 / 2 + t * Complex.I)‖ < 0.732 * t ^ ((1 : ℝ) / 6) * Real.log t

/-- **Theorem 1.** `|ζ(1/2 + it)| ≤ 0.732 · t^{1/6} · log t` for every `t ≥ 2`. -/
def theorem_1 : Prop :=
  ∀ t : ℝ, 2 ≤ t →
    ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤ 0.732 * t ^ ((1 : ℝ) / 6) * Real.log t

/-- **Corollary 2** (end of the small-`t` section). For every real `t`, of either sign, and every
`Q ≥ 4.678`, `|ζ(1/2 + it)| < 0.732 · |Q + it|^{1/6} · log |Q + it|`.

The constant `4.678` is set by `t = 0` and is nearly sharp there. -/
def corollary_q : Prop :=
  ∀ t Q : ℝ, 4.678 ≤ Q →
    ‖riemannZeta (1 / 2 + t * Complex.I)‖ <
      0.732 * ‖(Q : ℂ) + t * Complex.I‖ ^ ((1 : ℝ) / 6) * Real.log ‖(Q : ℂ) + t * Complex.I‖

/-- **Corollary 1.** `|S(T)| ≤ 0.110 log T + 0.290 log log T + 2.290` for `T ≥ e`, stated here for
those `T` that are not the ordinate of a zero.

`zetaS` is `+(1/π) Im ∫_{1/2}^∞ (ζ'/ζ)(σ + iT) dσ`, which is `-S(T)` for the paper's `S`
(continuous variation of `arg ζ` from `2` to `2 + iT` to `1/2 + iT`). The absolute value makes the
sign irrelevant. At an ordinate of a zero the paper takes the mean of the two one-sided limits and
`zetaS` does not, so the hypothesis on `σ` leaves those `T` out. -/
def corollary_1 : Prop :=
  ∀ T : ℝ, Real.exp 1 ≤ T →
    (∀ σ : ℝ, 1 / 2 ≤ σ → riemannZeta (σ + T * Complex.I) ≠ 0) →
      |zetaS T| ≤ 0.110 * Real.log T + 0.290 * Real.log (Real.log T) + 2.290

end PlattTrudgian2015.v1
