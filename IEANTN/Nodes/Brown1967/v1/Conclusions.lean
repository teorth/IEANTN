/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao, mrmario2202
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Node `Brown1967.v1`

J. L. Brown, Jr., *On the error in reconstructing a non-bandlimited function by means of the
bandpass sampling theorem*, J. Math. Anal. Appl. **18** (1967), 75–84; Erratum, J. Math. Anal.
Appl. **21** (1968), 699.

The aliasing bound `Platt2017` uses as its Theorem 4.4, to control the error from sampling the
completed zeta function on a lattice rather than reconstructing it exactly.

## Who proved what, which took some untangling

`Platt2017`'s Theorem 4.4 is attributed to "Weiss" and proved by "See for example [7]", [7] being
this paper. That phrasing is exact, and the situation behind it is worth recording.

* **Brown's §2 is titled "Weiss's theorem"**, and on p. 76 he writes "Weiss in [4] has shown that"
  followed by his equation (5): `|f(t) − Σ f(n/2W) g(t − n/2W)| ≤ (2/π) ∫_{2πW}^{∞} |F(ω)| dω`,
  under four hypotheses — absolute integrability, `F(ω) = F*(−ω)`, bounded variation, and the
  jump-discontinuity midpoint convention. **That is precisely `Platt2017`'s Theorem 4.4.** The
  hypotheses correspond one for one — Brown's `F(ω) = F*(−ω)` is exactly "`f` is real-valued" — and
  the constants agree once the Fourier convention is converted: Brown works in angular frequency
  with `f(t) = (1/2π) ∫ F(ω) e^{iωt} dω`, so `(2/π) ∫_{2πW}^{∞}` becomes Platt's `4 ∫_B^{∞}`.
* **Brown's [4] is an abstract.** P. Weiss, *An estimate of the error arising from misapplication
  of the sampling theorem*, Amer. Math. Soc. Notices **10** (1963), 351, Abstract No. 601-54. One
  page in the Notices, with no proof. So there is no published Weiss proof to cite, which is why
  Platt says "see for example" rather than naming an origin.
* **Brown's own Theorem 1 is strictly stronger**, and is proved in the paper: assuming only
  `∫ |F(ω)| dω < ∞` — dropping bounded variation, the jump convention and realness — he obtains
  `|f(t) − Σ f(n/2W) g(t − n/2W)| ≤ (1/π) ∫_{|ω| > 2πW} |F(ω)| dω`, and shows in the Note on
  p. 81 that the constant `1/π` cannot be reduced. For real `f` the two bounds coincide, since `|F|`
  is then even; Brown says so in the bracket closing the proof on p. 80.

So this is not folklore: the result a consumer should want is Brown's Theorem 1, which is refereed,
proved, and stronger than the form `Platt2017` uses. It is the conclusion stated below.

## How the series is read

Brown writes the reconstruction as `Σ_{−∞}^{∞}`, but nothing in the paper gives unconditional
summability over `ℤ`, and none is needed. **The series is the limit of the symmetric partial sums
`Σ_{−N}^{N}`**: that is how Lemma 2 (p. 77) evaluates it, proving by dominated convergence (p. 78)
that for every real `t` these partial sums converge to `(1/2π) ∫ (e^{itω})_p F(ω) dω`, where
`(e^{itω})_p` is the `4πW`-periodic extension of `e^{itω}` from `(−2πW, 2πW]`. Theorem 1 then bounds
the distance from `f(t)` to that limit.

Writing `∑' n : ℤ` would therefore assert something Brown does not prove, and — because `tsum` of a
non-summable family is `0` — would silently become a *different and probably false* claim rather
than a vacuous one. The conclusion instead asserts that the symmetric partial sums converge, to
some `L`, and bounds `‖f t − L‖`. Convergence is Lemma 2's, and is part of what Theorem 1's
statement presupposes.

## The erratum

The erratum (J. Math. Anal. Appl. **21** (1968), 699) concerns **Lemma 3**, not Theorem 1. The
last sentence on p. 78 claimed that absolute integrability of `F` on `[−2πW, 2πW]` implies square
integrability there, which is false; the erratum deletes it and adds square integrability on
`[−2πW, 2πW]` to Lemma 3's hypotheses. Theorem 1's proof used Lemma 3 for the band-limited part
`f_b`, and the corrected Lemma 3 needs square integrability that Theorem 1 does not assume; the
erratum instead offers that "the proof of Theorem 1 may be simplified somewhat by employing Lemma 2
directly", giving the error as `(1/2π)|∫_{|ω|>2πW} F(ω) e^{itω} dω −
∫_{|ω|>2πW} F(ω) (e^{itω})_p dω|`, after which the printed proof continues unaltered. **Theorem 1's
statement and its single hypothesis `∫ |F| < ∞` stand as printed**, and that is what is stated.

## Junk values

* `Real.sinc 0 = 1`, which is the value Brown's `g(t) = sin 2πWt / 2πWt` takes at `t = 0` by
  continuity; the paper leaves it implicit.
* The integrals are Bochner integrals, and `F` is assumed integrable, so `f` is the honest inverse
  transform and the right-hand side is the honest tail integral; neither can collapse to `0` by
  convention. Brown also assumes `F` measurable; `Integrable` includes a.e.-strong measurability,
  and functions equal a.e. have the same `f`, so nothing is lost.
* `W > 0` is assumed, as it is throughout the paper, so the sample points `n / 2W` are honest.
* The tail region is `2πW < |ω|`, as printed; whether the boundary is included does not matter,
  being a null set.

The Note on p. 81 shows the conclusion is sharp, not vacuous: `f(t) = sin 4πW(t − 1/4W) /
π(t − 1/4W)` has every sample `f(n/2W)` equal to `0` and attains the bound `4W` at `t = 1/4W`.

## Not stated

Theorem 2, the bandpass form (eq. (11)), needs a Hilbert transform that nothing else here uses and
that nothing consumes. The Note on sharpness is an example, not a claim of record.
-/

namespace Brown1967.v1

open Filter Topology

/-- Brown's inverse transform, `f(t) = (1/2π) ∫ F(ω) e^{itω} dω` (eq. (7) and the statement of
Theorem 1): angular frequency, with the `1/2π` on this side. -/
noncomputable def inverseTransform (F : ℝ → ℂ) (t : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ ω : ℝ, F ω * Complex.exp (Complex.I * ((t * ω : ℝ) : ℂ))

/-- Brown's interpolating function, eq. (2): `g(t) = sin 2πWt / 2πWt`, with value `1` at `t = 0`. -/
noncomputable def interpolant (W t : ℝ) : ℝ :=
  Real.sinc (2 * Real.pi * W * t)

/-- The symmetric partial sum `Σ_{n=−N}^{N} f(n/2W) g(t − n/2W)` of the sampling series: the
partial sums whose limit Lemma 2 evaluates. -/
noncomputable def samplingPartialSum (F : ℝ → ℂ) (W t : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
    inverseTransform F ((n : ℝ) / (2 * W)) * (interpolant W (t - (n : ℝ) / (2 * W)) : ℂ)

/-- **Theorem 1** (p. 79). Let `F(ω)` be complex-valued and measurable on `(−∞, ∞)` with
`∫ |F(ω)| dω < ∞`, and set `f(t) = (1/2π) ∫ F(ω) e^{itω} dω`. Then for `W > 0` and every real `t`,
```
|f(t) − Σ_{−∞}^{∞} f(n/2W) g(t − n/2W)| ≤ (1/π) ∫_{|ω|>2πW} |F(ω)| dω,      (10)
```
with `g(t) = sin 2πWt / 2πWt`.

The series is the limit of the symmetric partial sums `Σ_{−N}^{N}`, whose existence for every `t`
is Brown's Lemma 2; so the conclusion asserts that those partial sums converge to some `L` and that
`‖f(t) − L‖` obeys (10). No summability over `ℤ` is claimed. See the module docstring, which also
records why the erratum to Lemma 3 leaves this statement untouched.

For real `f` (`F(ω) = F*(−ω)`) the right-hand side equals Weiss's `(2/π) ∫_{2πW}^{∞} |F(ω)| dω`,
Brown's equation (5) and `Platt2017`'s Theorem 4.4. -/
def theorem_1 : Prop :=
  ∀ (F : ℝ → ℂ) (W : ℝ), MeasureTheory.Integrable F → 0 < W → ∀ t : ℝ,
    ∃ L : ℂ, Tendsto (samplingPartialSum F W t) atTop (𝓝 L) ∧
      ‖inverseTransform F t - L‖ ≤
        (1 / Real.pi) * ∫ ω in {ω : ℝ | 2 * Real.pi * W < |ω|}, ‖F ω‖

end Brown1967.v1
