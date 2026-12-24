/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Vocabulary.Zeta

/-!
# Node `HiaryPatelYang.v1`

Hiary, Patel and Yang, *An improved explicit estimate for `ζ(1/2 + it)`*, J. Number Theory 256
(2024), 195–217; [arXiv:2207.02366](https://arxiv.org/abs/2207.02366).

The explicit van der Corput bound on the critical line after the Cheng–Graham correction.
`Hiary2016.v1` states Hiary's 2016 bound with the constant moved from the printed `0.63` to `0.77`,
because Cheng–Graham's Kusmin–Landau lemma has `1/π` where `2/π` is right. This paper redoes the
argument with the correct lemma and gets `0.618`. Its concluding remarks say what that means for the
older papers: "Our work restores the `0.63` constant and improves it. Therefore, we leave intact
several works that have subsequently used the bound in [Hiary, Theorem 1.1]."

`0.618 ≤ 0.77`, so this conclusion implies `Hiary2016.v1.zeta_half_line_bound`; the bridge is
`IEANTN/Bridges/HiaryPatelYang/ToHiary2016.lean`.
-/

namespace HiaryPatelYang.v1

open IEANTN

/-- **Theorem 1.1.** `|ζ(1/2 + it)| ≤ 0.618 · t^{1/6} · log t` for every `t ≥ 3`.

Same shape and range as `Hiary2016.v1.zeta_half_line_bound`, with the paper's constant. -/
def zeta_half_line_bound : Prop :=
  ∀ t : ℝ, 3 ≤ t →
    ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤ 0.618 * t ^ ((1 : ℝ) / 6) * Real.log t

end HiaryPatelYang.v1
