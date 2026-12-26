/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
-/
import IEANTN.Nodes.OliveiraESilva2014.v1.Tables
import IEANTN.Vocabulary.Goldbach
import Mathlib.NumberTheory.PrimeCounting

/-!
# Node `OliveiraESilva2014.v1` — the even Goldbach conjecture verified to `4·10¹⁸`

Two conclusions, both computations by Oliveira e Silva, Herzog and Pardi. The first is the even
Goldbach verification, which is the current record and the base case of every finite odd-Goldbach
range the network knows. The second is the paper's Table 8, the maximal prime gaps up to `4·10¹⁸`.

**On the third author.** PrimeNumberTheoremAnd names this computation after
"e Silva–Herzog–Piranian", in its theorem name and in its blueprint text. That is wrong: the third
author is Silvio Pardi. PNT+'s own bibliography has it right, and so does Crossref. George
Piranian was a complex analyst at Michigan with no part in this. The error is transcription, not
attribution — but it is in the name a reader sees.
-/

namespace OliveiraESilva2014.v1

open IEANTN

/-- **Even Goldbach up to `4·10¹⁸`.** Every even `n` with `4 ≤ n ≤ 4·10¹⁸` is a sum of two primes.

The computation also produced the prime gaps below `4·10¹⁸`, which is what the paper's title
advertises alongside the Goldbach verification and what much of its length is about. Its table of
maximal gaps is `maximal_prime_gaps` below.

The paper reports the verification as exhaustive over the range, performed twice with independent
implementations. -/
def even_up_to_4e18 : Prop :=
  GoldbachEvenUpTo (4 * 10 ^ 18)

/-- **Table 8, the maximal prime gaps up to `4·10¹⁸`.** A pair `(p, g)` is a row of the table
exactly when `p ≤ 4·10¹⁸` is a prime, `g` is the distance from `p` to the next prime, and every
smaller prime is followed by a gap less than `g`.

Page 2050: "Table 8 presents the record-breaking values of `g_k`, i.e., values of `g_k` larger than
those for all smaller values of `k` (called maximal prime gaps)", "that were found up to `4·10¹⁸`",
with `g_k = p_{k+1} - p_k`. The bound is on `p_k`, as in the caption. The paper numbers the primes
from `p_1 = 2`, and `Nat.nth Nat.Prime` numbers them from `0`.

The two directions say that the table has no wrong row and no missing row. -/
def maximal_prime_gaps : Prop :=
  ∀ p g : ℕ, (p, g) ∈ table8 ↔
    p ≤ 4 * 10 ^ 18 ∧ ∃ k : ℕ, Nat.nth Nat.Prime k = p ∧ Nat.nth Nat.Prime (k + 1) - p = g ∧
      ∀ j < k, Nat.nth Nat.Prime (j + 1) - Nat.nth Nat.Prime j < g

end OliveiraESilva2014.v1
