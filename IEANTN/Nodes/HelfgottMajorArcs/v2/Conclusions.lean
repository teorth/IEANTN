/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Node `HelfgottMajorArcs.v2`: primes twisted by a character, with the Gaussian weight

H. A. Helfgott, *Major arcs for Goldbach's problem*, arXiv:1305.2897v4, Theorem 1.1 on page 3.

The book *The ternary Goldbach problem* supersedes this paper. Theorem 1.1 is recorded because it is
a self-contained explicit estimate; the proof of the ternary Goldbach conjecture uses other weights,
which vanish at `0`.

The definitions and the statement are copied unchanged from `HelfgottMajorArcs.v1`, which records
the theorem on citation. This version is for a Lean proof from the same two imports.

## The weight is one-sided

The paper's weights are functions on the positive reals, so `η_♥(t) = e^{-t²/2}` for `t > 0` only.
The remark printed after the theorem, that `η̂_♥(-δ)` is `√(2π) e^{-2π²δ²}`, is the transform of the
two-sided Gaussian. The main term below is the one-sided transform, `∫₀^∞ e(δt) e^{-t²/2} dt`.
-/

namespace HelfgottMajorArcs.v2

open Real
open scoped ArithmeticFunction.vonMangoldt

/-- `e(t) = exp(2πit)`. -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * t)

/-- The sum `∑ₙ Λ(n) χ(n) e(δn/x) e^{-(n/x)²/2}` over `n ≥ 1`. It converges absolutely for `x > 0`.
The index runs over `ℕ`; the term `n = 0` vanishes because `Λ(0) = 0`. -/
noncomputable def twistedSum {q : ℕ} (χ : DirichletCharacter ℂ q) (δ x : ℝ) : ℂ :=
  ∑' n : ℕ, (Λ n : ℂ) * χ (n : ZMod q) * e (δ * n / x) * (exp (-(n / x) ^ 2 / 2) : ℂ)

/-- `η̂_♥(-δ) = ∫₀^∞ e(δt) e^{-t²/2} dt`, the transform of the one-sided Gaussian at `-δ`. -/
noncomputable def gaussianTransform (δ : ℝ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), e (δ * t) * (exp (-t ^ 2 / 2) : ℂ)

/-- **Theorem 1.1**, page 3. Let `x ≥ 10⁸`, let `χ` be a primitive character modulo `q` with
`1 ≤ q ≤ 300 000`, and let `|δ| ≤ 4·300 000/q`. Then
`∑ₙ Λ(n) χ(n) e(δn/x) e^{-(n/x)²/2} = I_{q=1} · η̂_♥(-δ) · x + E · x` with
`|E| ≤ 5.281·10⁻²² + x^{-1/2} (650400/√q + 112)`. -/
def theorem_1_1 : Prop :=
  ∀ x : ℝ, 10 ^ 8 ≤ x → ∀ (q : ℕ) [NeZero q], q ≤ 300000 →
    ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ δ : ℝ, |δ| ≤ 4 * 300000 / q →
      ‖twistedSum χ δ x - (if q = 1 then gaussianTransform δ * x else 0)‖ ≤
        (5.281e-22 + 1 / √x * (650400 / √q + 112)) * x

end HelfgottMajorArcs.v2
