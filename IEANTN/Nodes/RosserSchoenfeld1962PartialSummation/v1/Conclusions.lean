/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import Mathlib.NumberTheory.Chebyshev
import IEANTN.Nodes.RosserSchoenfeld1962Theorem5.v1.Conclusions

/-!
# Prime-reciprocal partial summation and the theta-error identity

Rosser–Schoenfeld (1962), equations (4.18) and (4.20), p. 74.
The finite identity (4.18) is unconditional. The other two conclusions explicitly require
integrability of the theta-error kernel on `(2, ∞)`; this node does not establish that input.
The boundary term tends to zero by Mathlib's elementary Chebyshev bound, without an additional
prime number theorem hypothesis. The identity (4.20) uses a single parameter `B` identified
by the prime-reciprocal limit, not an unproved identification of separately defined constants.

Only the inclusive sum definition is reused from the Theorem 5 reduction node. None of that
node's conclusions, Theorem 20, or Lemma 13 is assumed here. The conclusions cover `1 < x`,
including the interval below 2, with oriented interval integrals.
-/

open MeasureTheory Filter
open scoped Topology
open RosserSchoenfeld1962Theorem5.v1 (primeReciprocalSum)

namespace RosserSchoenfeld1962PartialSummation.v1

/-- The positive weight in prime-reciprocal partial summation, for `1 < t`. -/
noncomputable def reciprocalKernel (t : ℝ) : ℝ :=
  (1 + Real.log t) / (t ^ 2 * Real.log t ^ 2)

/-- The signed theta-error integrand in (4.20). Its integrability is an explicit premise. -/
noncomputable def thetaErrorKernel (t : ℝ) : ℝ :=
  (Chebyshev.theta t - t) * reciprocalKernel t

/-- Equation (4.18), with the inclusive prime sum and the original domain `1 < x`. -/
def equation_4_18 : Prop :=
  ∀ x : ℝ, 1 < x →
    primeReciprocalSum x = Chebyshev.theta x / (x * Real.log x) +
      ∫ t in 2..x, Chebyshev.theta t * (1 + Real.log t) / (t ^ 2 * Real.log t ^ 2)

/-- Integrability of the theta-error tail gives the prime-reciprocal limit and its integral
formula. No existence or convergence assertion is made without that premise. -/
def mertens_limit_from_integrable_error : Prop :=
  IntegrableOn thetaErrorKernel (Set.Ioi 2) →
    Tendsto (fun x : ℝ => primeReciprocalSum x - Real.log (Real.log x)) atTop
      (𝓝 ((Real.log 2)⁻¹ - Real.log (Real.log 2) + ∫ t in Set.Ioi 2, thetaErrorKernel t))

/-- Equation (4.20), conditional on tail integrability and identification of `B` by the
prime-reciprocal limit. The tail has a minus sign. The same `B` may be supplied to the
Theorem 20, Lemma 13 and Theorem 5 reductions. -/
def equation_4_20_from_mertens_limit : Prop :=
  ∀ B : ℝ, IntegrableOn thetaErrorKernel (Set.Ioi 2) →
    Tendsto (fun x : ℝ => primeReciprocalSum x - Real.log (Real.log x)) atTop (𝓝 B) →
    ∀ x : ℝ, 1 < x →
      primeReciprocalSum x = Real.log (Real.log x) + B +
        (Chebyshev.theta x - x) / (x * Real.log x) - ∫ t in Set.Ioi x, thetaErrorKernel t

end RosserSchoenfeld1962PartialSummation.v1
