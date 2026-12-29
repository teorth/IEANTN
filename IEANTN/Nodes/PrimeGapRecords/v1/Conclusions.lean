/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.OliveiraESilva2014.v1.Tables
import Mathlib.NumberTheory.PrimeCounting

/-!
# The individual gaps of Table 8

Oliveira e Silva, Herzog and Pardi (2014), p. 2050. Checking a row takes only the two
endpoints and the integers between them. This does not say that a gap is a record or that
all records are listed.
-/

namespace PrimeGapRecords.v1

/-- Both ends of each listed gap are prime, and no integer in its interior is prime. -/
def consecutive : Prop :=
  ∀ p g : ℕ, (p, g) ∈ OliveiraESilva2014.v1.table8 →
    p.Prime ∧ (p + g).Prime ∧ ∀ n : ℕ, p < n → n < p + g → ¬ n.Prime

end PrimeGapRecords.v1
