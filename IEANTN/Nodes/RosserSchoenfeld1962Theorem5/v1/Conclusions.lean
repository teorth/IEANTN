/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Elementary reductions for Rosser–Schoenfeld (1962), Theorem 5

These are conditional deductions, not proofs of Theorem 20, Lemma 13, or Theorem 5.
Each conclusion quantifies over a single real `B`, shared by every premise and output.
Thus no identification of differently defined constants, or existence of the Meissel–Mertens
limit, is assumed silently. A consumer must instantiate `B` with that constant and prove the
stated premises. The predicates `theorem20` and `lemma13` below describe those premises; they
are not independently justified conclusions of this node.

The paper proves Theorem 5 on p. 87. The reduction of its finite upper range to `x < 681`
uses the elementary inequality `4 * log x < sqrt x` for `681 ≤ x`.
-/

namespace RosserSchoenfeld1962Theorem5.v1

/-- The inclusive prime reciprocal sum, in the same convention as `RosserSchoenfeld1962.v8`. -/
noncomputable def primeReciprocalSum (x : ℝ) : ℝ :=
  ∑ p ∈ Finset.filter Nat.Prime (Finset.Iic ⌊x⌋₊), (1 / (p : ℝ))

/-- Consumer-supplied Theorem 20, (4.7), p. 72, with both original strict inequalities. -/
def theorem20 (B : ℝ) : Prop :=
  ∀ x : ℝ, 1 < x → x ≤ 10 ^ (8 : ℕ) →
    Real.log (Real.log x) + B < primeReciprocalSum x ∧
      primeReciprocalSum x < Real.log (Real.log x) + B +
        2 / (Real.sqrt x * Real.log x)

/-- Consumer-supplied Lemma 13, (8.9), p. 86. The negative correction is retained. -/
def lemma13 (B : ℝ) : Prop :=
  ∀ x : ℝ, 10 ^ (8 : ℕ) ≤ x →
    |primeReciprocalSum x - Real.log (Real.log x) - B| <
      Real.log (1 + 1 / (2 * Real.log x ^ 2)) - 1.02 / ((x - 1) * Real.log x)

/-- Theorem 20 implies (3.17) throughout `1 < x ≤ 10^8`, without any numerical input. -/
def lower_bound_from_theorem20 : Prop :=
  ∀ B : ℝ, theorem20 B → ∀ x : ℝ, 1 < x → x ≤ 10 ^ (8 : ℕ) →
    Real.log (Real.log x) + B - 1 / (2 * Real.log x ^ 2) < primeReciprocalSum x

/-- Theorem 20 implies (3.18) throughout `681 ≤ x ≤ 10^8`. -/
def upper_bound_from_theorem20 : Prop :=
  ∀ B : ℝ, theorem20 B → ∀ x : ℝ, 681 ≤ x → x ≤ 10 ^ (8 : ℕ) →
    primeReciprocalSum x < Real.log (Real.log x) + B + 1 / (2 * Real.log x ^ 2)

/-- Lemma 13 implies both strict inequalities of Theorem 5 for `10^8 ≤ x`. -/
def bounds_from_lemma13 : Prop :=
  ∀ B : ℝ, lemma13 B → ∀ x : ℝ, 10 ^ (8 : ℕ) ≤ x →
    Real.log (Real.log x) + B - 1 / (2 * Real.log x ^ 2) < primeReciprocalSum x ∧
      primeReciprocalSum x < Real.log (Real.log x) + B + 1 / (2 * Real.log x ^ 2)

/-- Assembly of (3.17) for `1 < x` and (3.18) for `286 ≤ x`, conditional on Theorem 20,
Lemma 13, and the remaining finite upper range. All three premises use the very same `B`. -/
def theorem5_from_inputs : Prop :=
  ∀ B : ℝ, theorem20 B → lemma13 B →
    (∀ x : ℝ, 286 ≤ x → x < 681 →
      primeReciprocalSum x < Real.log (Real.log x) + B + 1 / (2 * Real.log x ^ 2)) →
    (∀ x : ℝ, 1 < x →
      Real.log (Real.log x) + B - 1 / (2 * Real.log x ^ 2) < primeReciprocalSum x) ∧
    (∀ x : ℝ, 286 ≤ x →
      primeReciprocalSum x < Real.log (Real.log x) + B + 1 / (2 * Real.log x ^ 2))

end RosserSchoenfeld1962Theorem5.v1
