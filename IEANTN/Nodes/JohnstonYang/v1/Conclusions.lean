/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Vocabulary.ErrorTerms
import IEANTN.Nodes.JohnstonYang.v1.Tables

/-!
# Node `JohnstonYang.v1`

Johnston and Yang, *Some explicit estimates for the error term in the prime number theorem*,
J. Math. Anal. Appl. **527** (2023) 127460; [arXiv:2204.01980](https://arxiv.org/abs/2204.01980).

Classical-shape bounds for `|ψ(x) − x|`, `|θ(x) − x|` and `|π(x) − li(x)|` from `x = 2`, with
sharper constants for `log x ≥ X` in Table 1 (Theorem 1.1, Corollaries 1.2 and 1.3);
Vinogradov–Korobov-shape bounds from `x = 23` (Theorem 1.4); and Ramanujan's inequality from
`e^3361` (Theorem 1.5).

The `θ` and `π` lines of Theorem 1.4 are false for small `x`, both at `x = 23` itself. The paper
covers that range by direct computation, which these two lines fail. Both conclusions are stated as
printed, apart from the `π` line's typo noted on it, and carry `refuted` blocks in the node's
`formalization.yaml`.

All `π` statements here are against `li`, the logarithmic integral from `0`, which is how the paper
defines it. `Eπ` is against `Li`, so they are written out rather than put in that shape.
-/

namespace JohnstonYang.v1

open IEANTN

/-- **Theorem 1.1, headline.** `|ψ(x) − x| ≤ 9.39 x (log x)^1.515 exp(−0.8274 √(log x))` for every
`x ≥ 2`.

The paper's logarithms are not rescaled, so `R = 1`. This is the first row of `table1`, stated on
its own because it is the form a consumer cites. -/
def theorem_1_1 : Prop :=
  HasClassicalBound Eψ 9.39 1.515 0.8274 1 2

/-- **Theorem 1.1, the classical half of Table 1.** For each row `(X, A, B, C, ε₀)`,
`|ψ(x) − x| ≤ A x (log x)^B exp(−C √(log x))` for every `x` with `log x ≥ X`. -/
def theorem_1_1_table_classical : Prop :=
  ∀ X A B C ε : ℝ, (X, A, B, C, ε) ∈ table1 →
    HasClassicalBound Eψ A B C 1 (Real.exp X)

/-- **Theorem 1.1, the numerical half of Table 1.** For each row `(X, A, B, C, ε₀)`,
`|ψ(x) − x| ≤ ε₀ x` for every `x` with `log x ≥ X`. -/
def theorem_1_1_table_numerical : Prop :=
  ∀ X A B C ε : ℝ, (X, A, B, C, ε) ∈ table1 →
    HasNumericalBound Eψ ε (Real.exp X)

/-- **Corollary 1.2.** For each row `(X, A, B, C, ε₀)` of Table 1,
`|θ(x) − x| ≤ (A + 0.01) x (log x)^B exp(−C √(log x))` for every `x` with `log x ≥ X`. -/
def corollary_1_2 : Prop :=
  ∀ X A B C ε : ℝ, (X, A, B, C, ε) ∈ table1 →
    HasClassicalBound Eθ (A + 0.01) B C 1 (Real.exp X)

/-- **Corollary 1.3.** `|π(x) − li(x)| ≤ 9.59 x (log x)^0.515 exp(−0.8274 √(log x))` for every
`x ≥ 2`. -/
def corollary_1_3 : Prop :=
  ∀ x : ℝ, 2 ≤ x →
    |primeCounting x - li x| ≤
      9.59 * x * Real.log x ^ (0.515 : ℝ) * Real.exp (-0.8274 * Real.sqrt (Real.log x))

/-- **Theorem 1.4, equation (1.7).**
`|ψ(x) − x| ≤ 0.026 x (log x)^1.801 exp(−0.1853 (log x)^{3/5} (log log x)^{−1/5})` for every
`x ≥ 23`. -/
def theorem_1_4_psi : Prop :=
  HasVinogradovBound Eψ 0.026 1.801 0.1853 23

/-- **Theorem 1.4, equation (1.8).**
`|θ(x) − x| ≤ 0.027 x (log x)^1.801 exp(−0.1853 (log x)^{3/5} (log log x)^{−1/5})` for every
`x ≥ 23`.

False as printed: at `x = 28`, `|θ(x) − x| = 8.777` and the right side is `4.574`. -/
def theorem_1_4_theta : Prop :=
  HasVinogradovBound Eθ 0.027 1.801 0.1853 23

/-- **Theorem 1.4, equation (1.9).**
`|π(x) − li(x)| ≤ 0.028 x (log x)^0.801 exp(−0.1853 (log x)^{3/5} (log log x)^{−1/5})` for every
`x ≥ 23`.

The paper prints the left side as `|π(x) − x|`. That is a typo for `li`: the abstract and §1
describe the results as bounds on `|π(x) − li(x)|`, and §5.3 proves (1.9) as equation (5.1), whose
left side is `|π(x) − li(x)|`. Read literally the line would be false for every large `x`, since
the right side is `o(x)`.

False as stated with `li` as well: at `x = 23`, `|π(x) − li(x)| = 1.884` and the right side is
`1.124`. -/
def theorem_1_4_pi : Prop :=
  ∀ x : ℝ, 23 ≤ x →
    |primeCounting x - li x| ≤
      0.028 * x * Real.log x ^ (0.801 : ℝ) *
        Real.exp (-0.1853 * Real.log x ^ ((3 : ℝ) / 5) / Real.log (Real.log x) ^ ((1 : ℝ) / 5))

/-- **Theorem 1.5.** Ramanujan's inequality `π(x)² < (e x / log x) · π(x / e)` holds for every
`x ≥ e^3361`.

Same inequality as `DudekPlatt.v5.ramanujan_inequality_3159`, at a higher threshold. The range is
closed, `e^3361 ≤ x`, as the paper writes it; `DudekPlatt.v5` has `e^3159 < x`. -/
def theorem_1_5 : Prop :=
  ∀ x : ℝ, Real.exp 3361 ≤ x →
    primeCounting x ^ (2 : ℕ) < Real.exp 1 * x / Real.log x * primeCounting (x / Real.exp 1)

end JohnstonYang.v1
