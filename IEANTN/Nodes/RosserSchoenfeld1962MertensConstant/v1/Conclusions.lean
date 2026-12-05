/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import IEANTN.Nodes.RosserSchoenfeld1962Theorem5.v1.Conclusions

/-!
# A lower bound for the series definition of the Meissel–Mertens constant

Rosser–Schoenfeld (1962), equation (2.7), p. 65, gives the Euler-constant/prime-series
representation. This node defines that series explicitly and proves its summability and a
strict lower bound. It does not identify the series with the prime-reciprocal limit used
in (4.20). When starting with a separately chosen `B`, that identification remains the
explicit equality premise of `lower_bound_from_series_identity`.

The earlier Theorem 20, Lemma 13 and Theorem 5 reductions may all use this very same real
constant. No existential constant or numerical approximation axiom is introduced.
-/

open RosserSchoenfeld1962Theorem5.v1 (primeReciprocalSum)

namespace RosserSchoenfeld1962MertensConstant.v1

/-- The prime correction in (2.7), extended by zero at nonprimes. -/
noncomputable def primeCorrection (n : ℕ) : ℝ :=
  if n.Prime then Real.log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) else 0

/-- The finite Euler product over the inclusive prime set. -/
noncomputable def primeProduct (n : ℕ) : ℝ :=
  ∏ p ∈ Finset.filter Nat.Prime (Finset.Iic n), (1 - 1 / (p : ℝ))

/-- The series representation in (2.7). The summability conclusion below rules out the
junk value of a divergent `tsum`; equality with the reciprocal-sum limit is separate. -/
noncomputable def seriesConstant : ℝ :=
  Real.eulerMascheroniConstant + ∑' n : ℕ, primeCorrection n

/-- Absolute convergence of the prime correction series, with no analytic number theory input. -/
def correction_summable : Prop := Summable primeCorrection

/-- A sharper elementary lower approximation to Euler's constant than `H_n-log(n+1)`. -/
def euler_lower_bound : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (harmonic n : ℝ) - Real.log n - 1 / (2 * (n : ℝ)) ≤ Real.eulerMascheroniConstant

/-- An elementary truncation bound for (2.7). The tail uses that all primes above 2 are odd,
giving `1/(4*(2*M-1))` at the even cutoff `2*M`. -/
def series_truncation_lower : Prop :=
  ∀ M : ℕ, 2 ≤ M →
    Real.eulerMascheroniConstant + Real.log (primeProduct (2 * M)) +
      primeReciprocalSum (2 * M) - 1 / (4 * (2 * (M : ℝ) - 1)) ≤ seriesConstant

/-- A strict numerical bound on the explicitly defined, convergent series constant. -/
def series_constant_gt : Prop := (653 : ℝ) / 2500 < seriesConstant

/-- The needed bound for an already chosen B, with the series identity (2.7) an explicit
premise. The same B can then be supplied unchanged to every Theorem 5 reduction. -/
def lower_bound_from_series_identity : Prop :=
  ∀ B : ℝ, B = seriesConstant → 653 / 2500 < B

end RosserSchoenfeld1962MertensConstant.v1
