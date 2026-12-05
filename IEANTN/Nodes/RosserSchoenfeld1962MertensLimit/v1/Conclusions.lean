/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import IEANTN.Nodes.RosserSchoenfeld1962MertensConstant.v1.Conclusions

/-!
# Identification of the Meissel–Mertens constant

The Euler-constant/prime-series representation in Rosser–Schoenfeld (1962), (2.7),
is identified with the inclusive prime-reciprocal limit used in (4.20).
The solution reuses an existing Mathlib-only proof of Mertens' second theorem in
von Mangoldt form, then sums the absolutely convergent higher-prime-power correction.
No theta-error integrability, prime number theorem, numerical certificate or RH
hypothesis is needed. The quantitative inputs to Theorem 5 remain separate.
-/

open Filter
open scoped Topology
open RosserSchoenfeld1962Theorem5.v1 (primeReciprocalSum)
open RosserSchoenfeld1962MertensConstant.v1 (seriesConstant)

namespace RosserSchoenfeld1962MertensLimit.v1

/-- The inclusive von Mangoldt reciprocal sum. The zero term is omitted. -/
noncomputable def mangoldtReciprocalSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
    ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log n)

/-- Mertens' second theorem in von Mangoldt form, with Euler's constant. -/
def von_mangoldt_limit : Prop :=
  Tendsto (fun x : ℝ => mangoldtReciprocalSum x - Real.log (Real.log x)) atTop
    (𝓝 Real.eulerMascheroniConstant)

/-- The prime-reciprocal limit equals the convergent series constant in (2.7). -/
def reciprocal_limit : Prop :=
  Tendsto (fun x : ℝ => primeReciprocalSum x - Real.log (Real.log x)) atTop
    (𝓝 seriesConstant)

/-- Any B chosen by the prime-reciprocal limit is the very same series constant.
This supplies the identity premise of the existing certified lower bound. -/
def constant_identification : Prop :=
  ∀ B : ℝ,
    Tendsto (fun x : ℝ => primeReciprocalSum x - Real.log (Real.log x)) atTop (𝓝 B) →
    B = seriesConstant

/-- Theorem 5's small upper range for the limit-defined B. The node declares imports
of the already constructed series lower bound and finite-range comparison; the solution
supplies the constant identification proved here. Strictness and both endpoints are retained. -/
def finite_upper_for_limit_constant : Prop :=
  ∀ B : ℝ,
    Tendsto (fun x : ℝ => primeReciprocalSum x - Real.log (Real.log x)) atTop (𝓝 B) →
    ∀ x : ℝ, 286 ≤ x → x < 681 →
      primeReciprocalSum x < Real.log (Real.log x) + B + 1 / (2 * Real.log x ^ 2)

end RosserSchoenfeld1962MertensLimit.v1
