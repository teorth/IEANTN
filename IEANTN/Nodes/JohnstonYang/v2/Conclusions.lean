/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Vocabulary.ErrorTerms

/-!
# Node `JohnstonYang.v2`: the `θ` and `π` lines of Theorem 1.4 with thresholds that work

Johnston and Yang, *Some explicit estimates for the error term in the prime number theorem*,
[arXiv:2204.01980](https://arxiv.org/abs/2204.01980), Theorem 1.4, state (1.8) and (1.9) for
`x ≥ 23`. Both are false there: `JohnstonYang.v1.theorem_1_4_theta` and `theorem_1_4_pi` are
refuted, see issue #284.

The constants and the shape here are the paper's. The thresholds are not printed anywhere, so both
conclusions are `asserted`. `59` is the right end of the last failure interval `(58.0085, 59)` of the
`θ` line, and `71` that of the last failure interval `(68.7057, 71)` of the `π` line.

Both ranges are closed. Each failure interval is open at its right end, which is a prime: `θ` and
`π` have already jumped at `59` and `71`, and both bounds hold at those points.

`JohnstonYang.v1` stays. Its other conclusions are not refuted, and its two refuted ones record what
the paper prints.
-/

namespace JohnstonYang.v2

open IEANTN

/-- **Theorem 1.4, equation (1.8), from `59`.**
`|θ(x) − x| ≤ 0.027 x (log x)^1.801 exp(−0.1853 (log x)^{3/5} (log log x)^{−1/5})` for every
`x ≥ 59`.

The paper prints `x ≥ 23`. The last failure interval is `(58.0085, 59)`; at `x = 59` itself the
left side is `9.99` and the right side `13.39`. -/
def theorem_1_4_theta : Prop :=
  HasVinogradovBound Eθ 0.027 1.801 0.1853 59

/-- **Theorem 1.4, equation (1.9), with `li`, from `71`.**
`|π(x) − li(x)| ≤ 0.028 x (log x)^0.801 exp(−0.1853 (log x)^{3/5} (log log x)^{−1/5})` for every
`x ≥ 71`.

The paper prints `x ≥ 23`, and `|π(x) − x|` for the left side, a typo recorded on
`JohnstonYang.v1.theorem_1_4_pi`. The last failure interval is `(68.7057, 71)`; at `x = 71` itself
the left side is `3.60` and the right side `4.21`. -/
def theorem_1_4_pi : Prop :=
  ∀ x : ℝ, 71 ≤ x →
    |primeCounting x - li x| ≤
      0.028 * x * Real.log x ^ (0.801 : ℝ) *
        Real.exp (-0.1853 * Real.log x ^ ((3 : ℝ) / 5) / Real.log (Real.log x) ^ ((1 : ℝ) / 5))

end JohnstonYang.v2
