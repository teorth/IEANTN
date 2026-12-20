/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Node `FKSAsymptotic.v1`

The coefficient `A` of Fiori, Kadiri and Swidinsky, arXiv:2204.02588v3, (5.2), with the
parameters of §5 and Table 6 except for the mesh size `K`. The independent variable is
`L = log t₀ = √(log x / R)`, not `log x`. This is the finite sum, not a bound on `Eψ`.

The distinction matters for `FKSNumerics.v1.psi_classical_above_e200000`. At that row the
printed mesh gives `121.0360705…`, not an upper bound of `121.0360`. Doubling `K` gives
`121.0326551…`. See the numerical audit in `formalization.yaml`. Independently of that audit,
the solution proves that doubling the mesh size cannot increase `A`, that `A` decreases
weakly with `L`, and that `121.0360` fails on the original mesh at the endpoint but holds
on the refined mesh on the whole ray.
-/

noncomputable section

namespace FKSAsymptotic.v1

open Real

/-- `wₖ = log tₖ / log t₀`, with `T = t₀⁴` as in (5.1). -/
def grid (K k : ℕ) : ℝ := 1 + 3 * k / (K : ℝ)

/-- `Ñ(σ₂, tₖ) / L³` as a function of `L` and `w = wₖ`, by (2.17), (3.26) and (5.1).
Here `σ₂ = 1 − 2/(RL)`. In particular the exponent of `w` depends on `L`. -/
def density (L w : ℝ) : ℝ :=
  17.4194 * L ^ (4 / (5.5666305 * L)) *
    (exp (16 * w / (3 * 5.5666305)) * w ^ (3 + 4 / (5.5666305 * L))) + 2.9089 * w ^ 2 / L

/-- The weight `t₀^(−(w−1)²/w)` in (3.27), after removing the common `2/t₀²`. -/
def weight (L w : ℝ) : ℝ := exp (-(w - 1) ^ 2 / w * L)

/-- (5.2) via (3.27). At `k = 0` take the full mass at `t₁`, not its increment over `t₀`.
The three smaller terms in (5.2) are included even when the first term alone overshoots. -/
def coefficient (K : ℕ) (L : ℝ) : ℝ :=
  2 * (∑ k ∈ Finset.range K, weight L (grid K k) *
    (density L (grid K (k + 1)) - (if k = 0 then 0 else density L (grid K k)))) +
    1.92998e-9 + 1e-10 + 6.8979e-6

/-- **Proposition 3.14, normalized monotonicity**, specialized to §5. Adding the three
constant terms in (5.2) preserves the inequality. We include the endpoint `L = e`. -/
def coefficient_antitone : Prop :=
  ∀ K : ℕ, 2 ≤ K → AntitoneOn (coefficient K) (Set.Ici (exp 1))

/-- **Refinement of Table 6's mesh.** Bisecting every interval in `log t` can only improve
(5.2). This holds also at the first interval, whose left endpoint has no mass subtracted. -/
def coefficient_doubling : Prop :=
  ∀ K : ℕ, 2 ≤ K → ∀ L : ℝ, 0 < L → coefficient (2 * K) L ≤ coefficient K L

/-- **Table 6, `log x₀ = 200000`, with doubled `K`.** The bound on (5.2) needed for the
large-`x` range in Corollary 1.4, including the lower endpoint. -/
def coefficient_ray : Prop :=
  ∀ L : ℝ, √(200000 / 5.5666305) ≤ L → coefficient 200000 L ≤ 121.036

/-- **Table 6, `log x₀ = 200000`, as printed.** The claimed numerical upper bound does
not hold for (5.2) with this mesh. This says nothing adverse about the bound for `Eψ`. -/
def coefficient_failure : Prop :=
  121.036 < coefficient 100000 √(200000 / 5.5666305)

end FKSAsymptotic.v1
