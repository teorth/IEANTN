/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import IEANTN.Nodes.RosserSchoenfeld1962PartialSummation.v1.Conclusions

/-!
# Rosser–Schoenfeld (1962), Lemma 9

The scalar integral bound on p. 85 is non-strict. Its domain `x > 1` is made explicit,
and `0 <= a < n` is retained. The proof works for real n, including the paper's uses
at n = 1 and n = 2. Integrability is a separate conclusion, so the totalized integral
does not hide a convergence assumption.

Two further conclusions specialize n = 1, a = 1/2 and explicitly import the already
represented (3.36), `psi-theta < 1.42620*sqrt(x)`. They bound its contribution to the
prime-reciprocal tail by `2.85240/(sqrt(x)*log(x))`. No zero estimate or numerical
certificate is introduced. These are ingredients for a modified Lemma 13 proof,
not assertions of Lemma 13 or Theorem 5.
-/

open MeasureTheory
open RosserSchoenfeld1962PartialSummation.v1 (reciprocalKernel)

namespace RosserSchoenfeld1962Lemma9.v1

/-- The integrand in Lemma 9; the power is a real power. -/
noncomputable def powerLogKernel (n a t : ℝ) : ℝ :=
  t ^ (a - n - 1) * (1 + n * Real.log t) / Real.log t ^ 2

/-- Convergence of the Lemma 9 integral on its full domain. -/
def lemma9_integrable : Prop :=
  ∀ n a x : ℝ, 0 ≤ a → a < n → 1 < x →
    IntegrableOn (powerLogKernel n a) (Set.Ioi x)

/-- **Lemma 9, p. 85.** The relation is `<=`, including a = 0. -/
def lemma9 : Prop :=
  ∀ n a x : ℝ, 0 ≤ a → a < n → 1 < x →
    (∫ t in Set.Ioi x, powerLogKernel n a t) ≤
      n / (n - a) * (x ^ (a - n) / Real.log x)

/-- The nonnegative psi-theta part of the prime-reciprocal tail is integrable,
conditional on the declared (3.36) input. -/
def psi_theta_tail_integrable : Prop :=
  ∀ x : ℝ, 1 < x →
    IntegrableOn (fun t => (Chebyshev.psi t - Chebyshev.theta t) * reciprocalKernel t)
      (Set.Ioi x)

/-- Lemma 9 and (3.36) give a reusable replacement for the two power terms arising
from (3.39) in the original Lemma 13 proof. `2.85240 = 7131/2500` is exact. -/
def psi_theta_tail_bound : Prop :=
  ∀ x : ℝ, 1 < x →
    (∫ t in Set.Ioi x, (Chebyshev.psi t - Chebyshev.theta t) * reciprocalKernel t) ≤
      2.85240 / (Real.sqrt x * Real.log x)

end RosserSchoenfeld1962Lemma9.v1
