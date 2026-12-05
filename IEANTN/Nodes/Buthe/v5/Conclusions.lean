/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Buthe.v2.Conclusions

/-!
# Node `Buthe.v5`: Büthe's Lemma 3 with an integral bound that holds

This is `Buthe.v3.lemma_3_bounds` with `1 + 8 / log x` in place of `1 + 5 / log x`, and nothing
else changed. Like `Buthe.v3`, it takes the sign of the `A` term from the paper's (6.17).

The paper gets its `5` from (6.14),

`∫ₐˣ dt/(√t log² t) ≤ (2√x/log² x)(1 + 5/log x)` for `a ≥ 12` and `x ≥ 10⁷`,

which is false as printed: at `a = 12`, `x = 10⁷` the left side is `35.4002` and the right side
`31.8965`. At that point the constant has to be at least `7.32`. With `8` the bound holds on the
whole range, and the lemma follows by the paper's own argument. The slip in that proof, the
display printing `Θ(16/α²)` where the sentence that gets (6.14) from it uses `16/α ≤ 1`, is
recorded on `Buthe.v3`.

`8` weakens both bounds, so this is weaker than `Buthe.v3.lemma_3_bounds`. That statement is not
known to be false, but the paper's argument does not prove it.

## Conventions

As `Buthe.v2` and `Buthe.v3`: `li` is the **un-offset** logarithmic integral and `π` the ordinary
prime-counting function. `lemma3A` is imported from `Buthe.v2`.
-/

namespace Buthe.v5

open IEANTN

/-- **Lemma 3, the two-sided estimate, with the sign of `A` from (6.17) and `8` in place of `5`.**

If `c ≤ (x − θ(x))/√x ≤ C` for every `x ∈ [a, b]`, with `b > 10⁷`, `12 < a < b`, `c ≤ 0 ≤ C`, then
for every `x ∈ [max(a, 10⁷), b]`,

`(li(x) − π(x)) / (√x / log x) ≤ (x − θ(x))/√x + (2C / log x)(1 + 8 / log x) − A(a) log x / √x`

and the matching lower bound with `c` in place of `C`. It imports nothing, since every input
arrives as a hypothesis. -/
noncomputable def lemma_3_bounds : Prop :=
  ∀ a b c C : ℝ, (10 : ℝ) ^ (7 : ℕ) < b → 12 < a → a < b → c ≤ 0 → 0 ≤ C →
    (∀ x ∈ Set.Icc a b,
      c ≤ (x - Chebyshev.theta x) / Real.sqrt x ∧
        (x - Chebyshev.theta x) / Real.sqrt x ≤ C) →
    ∀ x ∈ Set.Icc (max a ((10 : ℝ) ^ (7 : ℕ))) b,
      (li x - primeCounting x) / (Real.sqrt x / Real.log x) ≤
          (x - Chebyshev.theta x) / Real.sqrt x
            + 2 * C / Real.log x * (1 + 8 / Real.log x)
            - Buthe.v2.lemma3A a * Real.log x / Real.sqrt x ∧
        (x - Chebyshev.theta x) / Real.sqrt x
            + 2 * c / Real.log x * (1 + 8 / Real.log x)
            - Buthe.v2.lemma3A a * Real.log x / Real.sqrt x
          ≤ (li x - primeCounting x) / (Real.sqrt x / Real.log x)

end Buthe.v5
