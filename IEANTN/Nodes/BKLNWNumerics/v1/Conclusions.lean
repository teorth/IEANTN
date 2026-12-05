/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Vocabulary.ErrorTerms
import IEANTN.Nodes.BKLNW.v1.Tables

/-!
# Node `BKLNWNumerics`

Table-driven claims from Broadbent–Kadiri–Lumley–Ng–Wilk, split off `BKLNW.v1` so the
paper node is not also a computation node.  Statements match `BKLNW.v1`; this node is
the importable numerical source.  Analytic Corollary 5.1 stays on the paper family.

**The data itself stays on `BKLNW.v1`.** This node imports `BKLNW.v1.Tables`, which the
architecture allows from any node, rather than carrying its own copy of Table 8: two
copies of 58 rows can diverge, and one of them would then be silently wrong. What is split
off here is the *claim about* the table, not the table.
-/

namespace BKLNWNumerics.v1

open IEANTN

/-- **Table 8**: for consecutive entries `(b, ε)` and `(b', ε')` of the table,
`|ψ(x) − x| ≤ ε · x` for all `e^b ≤ x ≤ e^b'`.

Same reading as `BKLNW.v1.table8_psi_bound` / Corollary 8.1, over the same rows —
`BKLNW.v1.table8` is the one copy of the data. `zip` with `tail` covers the 57 consecutive
intervals up to `e^25000`; the last row's interval `[e^25000, e^26000]` is stated
separately as `table8_last_row`. -/
def table8_psi_bound : Prop :=
  ∀ p ∈ BKLNW.v1.table8.zip BKLNW.v1.table8.tail, ∀ x : ℝ,
    Real.exp (p.1.1 : ℝ) ≤ x → x ≤ Real.exp (p.2.1 : ℝ) → |Chebyshev.psi x - x| ≤ p.1.2 * x

/-- **Table 8, last row (`b = 25000`)**: `|ψ(x) − x| ≤ 7.57240 × 10⁻⁵⁰ · x` for all
`e^25000 ≤ x ≤ e^26000`.

In Broadbent–Kadiri–Lumley–Ng–Wilk Appendix B.1 (p. 26 of `arXiv:2002.11068v2`), the text
above Table 8 specifies: *"Here `b'` is the entry following `b` in the table below. The result
in the last row is valid in the interval `[e^25000, e^26000]`."* Since `table8_psi_bound` zips
`BKLNW.v1.table8` with its tail, this final interval is stated separately so existing
fingerprints remain unchanged. As in `table8_psi_bound` and `BKLNW.v1.thm_1b_table`,
the paper's strict inequality `<` is transcribed as non-strict `≤` (the weaker, safe
direction). -/
def table8_last_row : Prop :=
  ∀ x : ℝ, Real.exp 25000 ≤ x → x ≤ Real.exp 26000 →
    |Chebyshev.psi x - x| ≤ 7.57240e-50 * x

/-- **Tables 13 and 14**, as `FKS2` uses them: `Eθ(x) ≤ 1` for every `2 ≤ x ≤ e³⁰`.

Same as `BKLNW.v1.theta_error_le_one`. -/
def theta_error_le_one : Prop :=
  ∀ x : ℝ, 2 ≤ x → x ≤ Real.exp 30 → Eθ x ≤ 1

end BKLNWNumerics.v1
