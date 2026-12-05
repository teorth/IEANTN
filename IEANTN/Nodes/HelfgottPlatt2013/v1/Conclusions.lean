/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import IEANTN.Vocabulary.Goldbach

/-!
# Node `HelfgottPlatt2013.v1` — the odd Goldbach conjecture checked up to `8.875·10³⁰`

H. A. Helfgott and D. J. Platt, *Numerical verification of the ternary Goldbach conjecture up to
`8.875·10³⁰`*, Experimental Mathematics **22** (2013). arXiv:1305.3062; page numbers below
are the arXiv version's.

## The argument, in one line

Saouter's argument, run at scale. Split `[0, T]` into `492 700` ranges of width `2⁵⁴·10⁹`, and in
each build a ladder of Proth primes with no gap above `4·10¹⁸`, starting within `2·10¹⁸` of the
range's left end and ending within `2·10¹⁸` of its right end. An odd `n` in range lies just above
some rung `p`, and `n − p` is even and at most `4·10¹⁸`, so the even verification of Oliveira e
Silva, Herzog and Pardi writes it as a sum of two primes.

## What is stated

Two conclusions. `proth_ladders` is the paper's computation: the `492 700` ladders of §4, page 3.
`odd_up_to_8_875e30` is the paper's result, Theorem 4.1 on page 4, imported against the ladders
and `OliveiraESilva2014.v1.even_up_to_4e18`, which is the even input the paper uses.

The ladders are stated as lists of primes. That their rungs are Proth numbers, certified by the
paper's Theorem 2.3, is how they were found and checked, not part of what the reduction needs, so it
is left out of the statement and recorded in the justification.
-/

namespace HelfgottPlatt2013.v1

open IEANTN

/-- **The prime ladders of §4.** For each of the `492 700` ranges `[i·W, (i+1)·W]`, `W = 2⁵⁴·10⁹`,
there is an increasing list of primes, the first at least `3`, with no step above `4·10¹⁸ − 2`,
whose first rung is at most `2·10¹⁸` above `i·W` and whose last rung is less than `2·10¹⁸`
below `(i+1)·W`.

Page 3: "We used intervals of width `2⁵⁴·10⁹` ... In total, we checked `492,700` ranges", each
holding a ladder "starting within `2·10¹⁸` of the left end point" and "ending within `2·10¹⁸` of the
right end point", "where no gap between primes exceeded `4·10¹⁸`".

Two readings are fixed here. The paper's gap bound is on primes, all odd, so a gap of at most
`4·10¹⁸` is at most `4·10¹⁸ − 2`, which is written out. "Within `2·10¹⁸`" is read as at most at the
left end and strictly less at the right end, the form the reduction uses; nothing requires the
rungs to lie inside their range. -/
def proth_ladders : Prop :=
  ∃ L : ℕ → List ℕ, ∀ i < 492700, ∃ h t, L i = h :: t ∧ 3 ≤ h ∧
    (∀ p ∈ h :: t, Nat.Prime p) ∧
    (h :: t).IsChain (fun a b => a < b ∧ b ≤ a + (4 * 10 ^ 18 - 2)) ∧
    h ≤ i * (2 ^ 54 * 10 ^ 9) + 2 * 10 ^ 18 ∧
    (i + 1) * (2 ^ 54 * 10 ^ 9) < t.getLastD h + 2 * 10 ^ 18

/-- **Theorem 4.1, the odd Goldbach conjecture up to `8.875·10³⁰`.** Every odd `n` with
`7 ≤ n ≤ T`, `T = 8 875 694 145 621 773 516 800 000 000 000`, is a sum of three primes.

Page 4: "Every odd number between 7 and `T`, where `T = 8 875 694 145 621 773 516 800 000 000 000`,
can be written as the sum of three primes." `T` is `492 700 · 2⁵⁴ · 10⁹`, the right end of the last
range of `proth_ladders`. -/
def odd_up_to_8_875e30 : Prop :=
  GoldbachOddUpTo 8875694145621773516800000000000

end HelfgottPlatt2013.v1
