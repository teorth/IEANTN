/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
import IEANTN.Vocabulary.Zeta
import IEANTN.Vocabulary.Numerics
import IEANTN.Nodes.Buthe2016.v3.Tables

/-!
# Node `Buthe2016.v3` — Theorem 1 in its Logan-kernel form

Büthe, *Estimating `π(x)` and related functions under partial RH assumptions*,
Math. Comp. **85** (2016), 2483–2498, transcribed from `arXiv:1410.7015v4` (Section 6, "Bounds of
Chebyshov type", Theorem 1 and Tables 1–2, pp. 10–12).

**A variant of `Buthe2016.v1`, not a successor; both stay.** `Buthe2016.v1` states the paper's
Theorem 2 and records Theorem 1 only through the `(b, T, δ₀)` columns of Tables 1 and 2, saying
"The Logan-kernel display of Theorem 1 is not stated." This node states it (issue #56), and records
the full five-column tables together with the caption's claim that each `δ₀` is the output of
Theorem 1 at the row's `c`, `T` and `α`.

Chaining the two here gives exactly `Buthe2016.v1.theorem_1_table1`/`table2`: `theorem_1`,
applied at `ε = c/T` and `x₀ = e^{b - αε}`, with `table1_theorem_1_output` supplying the
hypotheses and the bound by `δ₀`. That bridge is not written; this node is a transcription.

## The kernel

All of it is node-local, because nothing else in the network uses Logan's kernel.

* `ℓ_{c,ε}(ξ) = (c / sinh c) · sin(√((ξε)² − c²)) / √((ξε)² − c²)` — `loganEll`. Below the
  cut-off, `(ξε)² < c²`, the square root is imaginary and the quotient is
  `sinh(√(c² − (ξε)²)) / √(c² − (ξε)²)`; at `(ξε)² = c²` it is `1`. The definition spells out the
  three real cases, so it is the paper's entire function evaluated on the real line, with no junk
  value.
* `η_{c,ε}(t) = χ*_{[−ε,ε]}(t) · c / (2ε sinh c) · I₀(c √(1 − (t/ε)²))`, its Fourier transform,
  with `I₀(t) = ∑ (t/2)^{2n} / (n!)²` — `loganEta`, `besselI0`. The paper's `χ*` takes the value
  `1/2` at the endpoints; `loganEta` takes the full value there. Only integrals of `η` enter
  Theorem 1, so the two endpoints do not matter.
* `μ_{c,ε}` and `ν_{c,ε}` exactly as displayed at the head of the paper's Section 5 — `loganMu`,
  `loganNu`. Theorem 1 uses `μ_c := μ_{c,1}` and `ν_c := ν_{c,1}`, which the paper writes without
  defining; that reading is the one its Lemma 8 (`μ_c' = −η_{c,1}` on `(0, 1)`) makes.
* `(μ_c)_+(α)` — `loganMuPlus` — is the **right limit** `lim_{h ↘ 0} μ_c(α + h)`. The 2016 paper
  does not define the subscript; this is the notation of the same author's 2018 paper (`Buthe.v1`),
  which defines `f_±(t) := lim_{h↘0} f(t ± h)` and uses `(μ_c)_+(0) = 1/2`. `μ_c` is continuous on
  `(0, ∞)`, so for `α > 0` this is just `μ_c(α)`. It matters only at `α = 0`, where `μ_c(0) = 0`
  would make `B₀` infinite. The limit exists, so `limUnder` returns no junk here.

## Conventions

The paper's `ψ` is normalised, half-weighting a prime power at the jump. Mathlib's `Chebyshev.psi`
is right-continuous. The bound is continuous in `x` and the hypothesis is the closed half-line
`x ≥ e^{αε}x₀`, so the two readings are equivalent. `Buthe2016.v1` makes the same choice.

The hypothesis "`β = 1/2` for `0 < γ ≤ c/ε`" is `RiemannHypothesisUpTo (c / ε)`: no zero with
`Re ρ ∈ (1/2, 1)` and `Im ρ ∈ [0, c/ε]`. Zeros left of the line are excluded by the functional
equation, and `ζ` has no zero in `(0, 1)` on the real axis, so the two are equivalent.
-/

namespace Buthe2016.v3

open IEANTN

/-- `I₀(t) = ∑_{n ≥ 0} (t/2)^{2n} / (n!)²`, the modified Bessel function of the first kind of order
`0`, as the paper defines it (Section 2, after the display of `η_{c,ε}`). The series converges for
every real `t`, so the `tsum` carries no junk value. Neither Mathlib nor the Vocabulary has it. -/
noncomputable def besselI0 (t : ℝ) : ℝ :=
  ∑' n : ℕ, (t / 2) ^ (2 * n) / ((n.factorial : ℝ) ^ 2)

/-- Logan's kernel `ℓ_{c,ε}(ξ) = (c / sinh c) · sin(√((ξε)² − c²)) / √((ξε)² − c²)`, written out on
the real line in its three cases (sine, hyperbolic sine, and the removable value `1`). -/
noncomputable def loganEll (c ε ξ : ℝ) : ℝ :=
  c / Real.sinh c *
    if c ^ 2 < (ξ * ε) ^ 2 then
      Real.sin (Real.sqrt ((ξ * ε) ^ 2 - c ^ 2)) / Real.sqrt ((ξ * ε) ^ 2 - c ^ 2)
    else if (ξ * ε) ^ 2 < c ^ 2 then
      Real.sinh (Real.sqrt (c ^ 2 - (ξ * ε) ^ 2)) / Real.sqrt (c ^ 2 - (ξ * ε) ^ 2)
    else 1

/-- `η_{c,ε}(t) = χ*_{[−ε,ε]}(t) · c / (2ε sinh c) · I₀(c √(1 − (t/ε)²))`, the Fourier transform of
`ℓ_{c,ε}`, supported on `[−ε, ε]`. -/
noncomputable def loganEta (c ε t : ℝ) : ℝ :=
  if |t| ≤ ε then c / (2 * ε * Real.sinh c) * besselI0 (c * Real.sqrt (1 - (t / ε) ^ 2)) else 0

/-- `μ_{c,ε}(t)`: `−∫_{−∞}^t η_{c,ε}` for `t < 0`, `−μ_{c,ε}(−t)` for `t > 0`, and `0` at `t = 0`.

For `t > 0` the case `−μ_{c,ε}(−t)` unfolds to `∫_{−∞}^{−t} η_{c,ε}`, which is what is written. -/
noncomputable def loganMu (c ε t : ℝ) : ℝ :=
  if t < 0 then -∫ τ in Set.Iic t, loganEta c ε τ
  else if 0 < t then ∫ τ in Set.Iic (-t), loganEta c ε τ
  else 0

/-- `ν_{c,ε}(t) = ∫_{−∞}^t μ_{c,ε}(τ) dτ`. -/
noncomputable def loganNu (c ε t : ℝ) : ℝ :=
  ∫ τ in Set.Iic t, loganMu c ε τ

/-- `(μ_c)_+(α) = lim_{h ↘ 0} μ_{c,1}(α + h)`, the right limit. See the module docstring for why
the subscript is read this way; for `α > 0` it equals `μ_c(α)`, and `(μ_c)_+(0) = 1/2`. -/
noncomputable def loganMuPlus (c α : ℝ) : ℝ :=
  Filter.limUnder (nhdsWithin α (Set.Ioi α)) (loganMu c 1)

/-- `B₀ = ε e^{−ε} x₀ |ν_c(α)| / (2 (μ_c)_+(α))`. -/
noncomputable def theorem1B0 (c ε x₀ α : ℝ) : ℝ :=
  ε * Real.exp (-ε) * x₀ * |loganNu c 1 α| / (2 * loganMuPlus c α)

/-- `ℰ₁ = e^{2ε} log(e^ε x₀) [2ε|ν_c(α)| / log B₀ + 2.01ε / √x₀ + log log(2x₀²) / (2x₀)]
+ (e^{αε} − 1)`. -/
noncomputable def theorem1E1 (c ε x₀ α : ℝ) : ℝ :=
  Real.exp (2 * ε) * Real.log (Real.exp ε * x₀) *
      (2 * ε * |loganNu c 1 α| / Real.log (theorem1B0 c ε x₀ α) + 2.01 * ε / Real.sqrt x₀ +
        Real.log (Real.log (2 * x₀ ^ 2)) / (2 * x₀)) +
    (Real.exp (α * ε) - 1)

/-- `ℰ₂ = 0.16 (1 + x₀⁻¹) / sinh(c) · e^{0.71 √(cε)} · log(c/ε)`. -/
noncomputable def theorem1E2 (c ε x₀ : ℝ) : ℝ :=
  0.16 * (1 + x₀⁻¹) / Real.sinh c * Real.exp (0.71 * Real.sqrt (c * ε)) * Real.log (c / ε)

/-- `ℰ₃ = (2 / √x₀) ∑_{0 < γ ≤ c/ε} ℓ_{c,ε}(γ) / γ + 2 / x₀`, display (6.1).

The sum runs over the nontrivial zeros `ρ = β + iγ` with `0 < γ ≤ c/ε`, counted with multiplicity.
There are finitely many, so `zetaZeroesSum` is a finite sum here and its junk value cannot arise. -/
noncomputable def theorem1E3 (c ε x₀ : ℝ) : ℝ :=
  2 / Real.sqrt x₀ *
      zetaZeroesSum (Set.Ioo 0 1) (Set.Ioc 0 (c / ε)) (fun ρ : ℂ ↦ loganEll c ε ρ.im / ρ.im) +
    2 / x₀

/-- The numerical hypotheses of Theorem 1: `0 < ε < 10⁻³`, `c ≥ 3`, `x₀ ≥ 100`, `α ∈ [0, 1)` and
`B₀ > 1`. -/
def theorem1Hypotheses (c ε x₀ α : ℝ) : Prop :=
  0 < ε ∧ ε < 1e-3 ∧ 3 ≤ c ∧ 100 ≤ x₀ ∧ 0 ≤ α ∧ α < 1 ∧ 1 < theorem1B0 c ε x₀ α

/-- **Theorem 1** (Section 6, p. 10). Let `0 < ε < 10⁻³`, `c ≥ 3`, `x₀ ≥ 100` and `α ∈ [0, 1)` with
`B₀ > 1`. If `β = 1/2` for every zero `ρ = β + iγ` with `0 < γ ≤ c/ε`, then
`|ψ(x) − x| ≤ x · e^{αε}(ℰ₁ + ℰ₂ + ℰ₃)` for all `x ≥ e^{αε}x₀`.

Stated as the paper states it: universally quantified in the parameters, with the verification
height `c/ε` as a hypothesis. -/
def theorem_1 : Prop :=
  ∀ c ε x₀ α : ℝ, theorem1Hypotheses c ε x₀ α → RiemannHypothesisUpTo (c / ε) →
    ∀ x : ℝ, Real.exp (α * ε) * x₀ ≤ x →
      |Chebyshev.psi x - x| ≤
        x * (Real.exp (α * ε) *
          (theorem1E1 c ε x₀ α + theorem1E2 c ε x₀ + theorem1E3 c ε x₀))

/-- **Table 1, the caption's claim** (p. 11). For each row `(b, c, T, α, δ₀)`, Theorem 1 applies
with `ε = c/T` and `x₀ = e^{b − αε}` (so that `e^{αε}x₀ = e^b`, the printed first column), and
`e^{αε}(ℰ₁ + ℰ₂ + ℰ₃) ≤ δ₀`.

A numerical claim, and about the zeros as well: `ℰ₃` sums over every zero up to height `T`. `δ₀`
carries the `margin 0` site because it is a computed upper bound. -/
def table1_theorem_1_output : Prop :=
  ∀ b : ℕ, ∀ c T α δ₀ : ℝ, (b, c, T, α, δ₀) ∈ table1 →
    theorem1Hypotheses c (c / T) (Real.exp ((b : ℝ) - α * (c / T))) α ∧
      Real.exp (α * (c / T)) *
          (theorem1E1 c (c / T) (Real.exp ((b : ℝ) - α * (c / T))) α +
            theorem1E2 c (c / T) (Real.exp ((b : ℝ) - α * (c / T))) +
            theorem1E3 c (c / T) (Real.exp ((b : ℝ) - α * (c / T)))) ≤
        margin 0 * δ₀

/-- **Table 2, the caption's claim** (p. 12). As `table1_theorem_1_output`, for the rows of Table 2,
at heights up to `2.445 × 10¹²`. -/
def table2_theorem_1_output : Prop :=
  ∀ b : ℕ, ∀ c T α δ₀ : ℝ, (b, c, T, α, δ₀) ∈ table2 →
    theorem1Hypotheses c (c / T) (Real.exp ((b : ℝ) - α * (c / T))) α ∧
      Real.exp (α * (c / T)) *
          (theorem1E1 c (c / T) (Real.exp ((b : ℝ) - α * (c / T))) α +
            theorem1E2 c (c / T) (Real.exp ((b : ℝ) - α * (c / T))) +
            theorem1E3 c (c / T) (Real.exp ((b : ℝ) - α * (c / T)))) ≤
        margin 0 * δ₀

end Buthe2016.v3
