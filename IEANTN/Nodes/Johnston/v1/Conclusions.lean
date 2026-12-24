/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Vocabulary.Zeta
import IEANTN.Vocabulary.PrimeCounting
import IEANTN.Vocabulary.ErrorTerms
import IEANTN.Nodes.Johnston.v1.Tables

/-!
# Node `Johnston.v1`

Johnston, *Improving bounds on prime counting functions by partial verification of the Riemann
hypothesis*, Ramanujan J. **59** (2022); [arXiv:2109.02249](https://arxiv.org/abs/2109.02249).
Numbering and statements are those of arXiv v2.

Schoenfeld's bounds for `ψ`, `θ`, `π*` and `π` under `(9.06 / log log x) √(x / log x) ≤ T`, where
`T` is a height up to which the Riemann hypothesis is verified (Theorem 3.2); the same at
`T = 3·10¹²`, for `x ≤ 1.101·10²⁶` (Corollary 3.3); weaker bounds `a √x (log x)²` and `a √x log x`
for `a = 1, …, 10⁷` (Theorem 4.1); and Ramanujan's inequality up to `e^103` (Theorem 5.1).
`Buthe2016.v1` is the range condition `4.92 √(x / log x) ≤ T` this improves.

The `π*` lines of Theorem 3.2 and Corollary 3.3 are false on part of `(96, 97)`. Both are stated as
printed and carry `refuted` blocks in the node's `formalization.yaml`.

## Conventions

The paper's `π`, `π*`, `θ` and `ψ` are normalised: a jump is counted with weight `1/2` at the jump
itself. Section 2 says that Theorems 3.2 and 4.1 also hold for the standard functions, and those are
what is stated here, Mathlib's and the Vocabulary's, which are right-continuous. The two agree away
from the jumps. `li` is the logarithmic integral from `0`, not `Li`.
-/

namespace Johnston.v1

open IEANTN

/-- The range condition of Theorem 3.2: `(9.06 / log log x) √(x / log x) ≤ T`. -/
noncomputable def withinRange (T x : ℝ) : Prop :=
  9.06 / Real.log (Real.log x) * Real.sqrt (x / Real.log x) ≤ T

/-- The range condition of Theorem 4.1: `K √(x / log³ x) ≤ T`. -/
noncomputable def withinWeakRange (K T x : ℝ) : Prop :=
  K * Real.sqrt (x / (Real.log x) ^ (3 : ℕ)) ≤ T

/-- **Theorem 3.2, the `ψ` line.** If the Riemann hypothesis holds up to height `T`, then `|ψ(x) −
x| < √x (log x)² / (8π)` for every `x ≥ 59` with `(9.06 / log log x) √(x / log x) ≤ T`. -/
def theorem_3_2_psi : Prop :=
  ∀ T : ℝ, RiemannHypothesisUpTo T → ∀ x : ℝ, 59 ≤ x → withinRange T x →
    |Chebyshev.psi x - x| < Real.sqrt x * (Real.log x) ^ (2 : ℕ) / (8 * Real.pi)

/-- **Theorem 3.2, the `θ` line.** If the Riemann hypothesis holds up to height `T`, then `|θ(x) −
x| < √x (log x)² / (8π)` for every `x ≥ 599` with `(9.06 / log log x) √(x / log x) ≤ T`. -/
def theorem_3_2_theta : Prop :=
  ∀ T : ℝ, RiemannHypothesisUpTo T → ∀ x : ℝ, 599 ≤ x → withinRange T x →
    |Chebyshev.theta x - x| < Real.sqrt x * (Real.log x) ^ (2 : ℕ) / (8 * Real.pi)

/-- **Theorem 3.2, the `π*` line.** If the Riemann hypothesis holds up to height `T`, then `|π*(x) −
li(x)| < √x log x / (8π)` for every `x ≥ 59` with `(9.06 / log log x) √(x / log x) ≤ T`.

`π*` is the Riemann prime-counting function, the paper's `Π`.

False as printed: at `x = 96.9` the left side is `1.917` and the right side `1.791`. -/
def theorem_3_2_li_minus_riemann_pi : Prop :=
  ∀ T : ℝ, RiemannHypothesisUpTo T → ∀ x : ℝ, 59 ≤ x → withinRange T x →
    |riemannPrimeCounting x - li x| < Real.sqrt x * Real.log x / (8 * Real.pi)

/-- **Theorem 3.2, the `π` line.** If the Riemann hypothesis holds up to height `T`, then `|π(x) −
li(x)| < √x log x / (8π)` for every `x ≥ 2657` with `(9.06 / log log x) √(x / log x) ≤ T`.

The threshold `2657` is sharp: the bound fails on `(2653.55, 2657)`. -/
def theorem_3_2_li_minus_pi : Prop :=
  ∀ T : ℝ, RiemannHypothesisUpTo T → ∀ x : ℝ, 2657 ≤ x → withinRange T x →
    |primeCounting x - li x| < Real.sqrt x * Real.log x / (8 * Real.pi)

/-- **Corollary 3.3, the `ψ` line.** `|ψ(x) − x| < √x (log x)² / (8π)` for `59 ≤ x ≤ 1.101·10²⁶`. -/
def corollary_3_3_psi : Prop :=
  ∀ x : ℝ, 59 ≤ x → x ≤ 1.101e26 →
    |Chebyshev.psi x - x| < Real.sqrt x * (Real.log x) ^ (2 : ℕ) / (8 * Real.pi)

/-- **Corollary 3.3, the `θ` line.** `|θ(x) − x| < √x (log x)² / (8π)` for `599 ≤ x ≤ 1.101·10²⁶`.
-/
def corollary_3_3_theta : Prop :=
  ∀ x : ℝ, 599 ≤ x → x ≤ 1.101e26 →
    |Chebyshev.theta x - x| < Real.sqrt x * (Real.log x) ^ (2 : ℕ) / (8 * Real.pi)

/-- **Corollary 3.3, the `π*` line.** `|π*(x) − li(x)| < √x log x / (8π)` for `59 ≤ x ≤ 1.101·10²⁶`.

False as printed, at `x = 96.9`, like `theorem_3_2_li_minus_riemann_pi`. -/
def corollary_3_3_li_minus_riemann_pi : Prop :=
  ∀ x : ℝ, 59 ≤ x → x ≤ 1.101e26 →
    |riemannPrimeCounting x - li x| < Real.sqrt x * Real.log x / (8 * Real.pi)

/-- **Corollary 3.3, the `π` line.** `|π(x) − li(x)| < √x log x / (8π)` for `2657 ≤ x ≤ 1.101·10²⁶`.
-/
def corollary_3_3_li_minus_pi : Prop :=
  ∀ x : ℝ, 2657 ≤ x → x ≤ 1.101e26 →
    |primeCounting x - li x| < Real.sqrt x * Real.log x / (8 * Real.pi)

/-- **Theorem 4.1, the `ψ` line.** For each pair `(a, K)` of Table 2, if the Riemann hypothesis
holds up to height `T`, then `|ψ(x) − x| < a √x (log x)²` for every `x ≥ 3` with `K √(x / log³ x) ≤
T`. -/
def theorem_4_1_psi : Prop :=
  ∀ a K : ℝ, (a, K) ∈ table2 → ∀ T : ℝ, RiemannHypothesisUpTo T → ∀ x : ℝ, 3 ≤ x →
    withinWeakRange K T x →
      |Chebyshev.psi x - x| < a * Real.sqrt x * (Real.log x) ^ (2 : ℕ)

/-- **Theorem 4.1, the `θ` line.** For each pair `(a, K)` of Table 2, if the Riemann hypothesis
holds up to height `T`, then `|θ(x) − x| < a √x (log x)²` for every `x ≥ 3` with `K √(x / log³ x) ≤
T`. -/
def theorem_4_1_theta : Prop :=
  ∀ a K : ℝ, (a, K) ∈ table2 → ∀ T : ℝ, RiemannHypothesisUpTo T → ∀ x : ℝ, 3 ≤ x →
    withinWeakRange K T x →
      |Chebyshev.theta x - x| < a * Real.sqrt x * (Real.log x) ^ (2 : ℕ)

/-- **Theorem 4.1, the `π*` line.** For each pair `(a, K)` of Table 2, if the Riemann hypothesis
holds up to height `T`, then `|π*(x) − li(x)| < a √x log x` for every `x ≥ 2` with `K √(x / log³ x)
≤ T`. -/
def theorem_4_1_li_minus_riemann_pi : Prop :=
  ∀ a K : ℝ, (a, K) ∈ table2 → ∀ T : ℝ, RiemannHypothesisUpTo T → ∀ x : ℝ, 2 ≤ x →
    withinWeakRange K T x →
      |riemannPrimeCounting x - li x| < a * Real.sqrt x * Real.log x

/-- **Theorem 4.1, the `π` line.** For each pair `(a, K)` of Table 2, if the Riemann hypothesis
holds up to height `T`, then `|π(x) − li(x)| < a √x log x` for every `x ≥ 2` with `K √(x / log³ x) ≤
T`. -/
def theorem_4_1_li_minus_pi : Prop :=
  ∀ a K : ℝ, (a, K) ∈ table2 → ∀ T : ℝ, RiemannHypothesisUpTo T → ∀ x : ℝ, 2 ≤ x →
    withinWeakRange K T x →
      |primeCounting x - li x| < a * Real.sqrt x * Real.log x

/-- **Theorem 5.1.** Ramanujan's inequality `π(x)² < (e x / log x) · π(x / e)` holds for `38 358 837
683 ≤ x ≤ e^103`.

The same inequality as `DudekPlatt.v5.ramanujan_inequality_3159` and `JohnstonYang.v1.theorem_1_5`,
on a range far below theirs. -/
def theorem_5_1 : Prop :=
  ∀ x : ℝ, 38358837683 ≤ x → x ≤ Real.exp 103 →
    primeCounting x ^ (2 : ℕ) < Real.exp 1 * x / Real.log x * primeCounting (x / Real.exp 1)

end Johnston.v1
