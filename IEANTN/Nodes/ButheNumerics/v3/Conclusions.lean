/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XBTDMT
-/
import Mathlib.NumberTheory.Chebyshev
import IEANTN.Vocabulary.PrimeCounting

/-!
# Node `ButheNumerics.v3`

The corrected form of `ButheNumerics.v1.lemma_3_constant_gt_at_10`, which is refuted (#260).

Büthe's proof of Lemma 3's positivity clause (arXiv:1511.02032v2, Math. Comp. **87** (2018)) takes
`a = 10` in (6.17) and asserts `π(10) − li(10) + (10 − θ(10)) / log 10 > 0.1`. That quantity is
`A(10) = −0.1448739805`, so the printed inequality is false. (6.17) itself is correct as printed and
rearranges to `li(x) − π(x) = (x − θ(x)) / log x + I − A`: the constant enters negated, and what the
positivity argument needs is `−A(10) > 0.1`. That is the statement here, and it is true.

`ButheNumerics.v1` keeps the printed statement, refuted, because the network records what the
literature claims. This node carries the version the proof can use, so `Buthe.v1.theorem_2_li_gt_pi`
can import a true statement instead of a false one.
-/

namespace ButheNumerics.v3

open IEANTN

/-- **The corrected constant at `a = 10`.** `li(10) − π(10) − (10 − θ(10)) / log 10 > 0.1`, that is
`−A(10) > 0.1` with Büthe's `A(a) = π(a) − li(a) + (a − θ(a)) / log a`.

Numerically `−A(10) = 0.1448739805`: `π(10) = 4`, `li(10) = 6.165599505` (the principal value) and
`θ(10) = log 210 = 5.347107531`. The margin over `0.1` is `0.0449`, so a proof needs `li(10)` to
better than one percent; dropping `li 2 ≈ 1.045`, as a bound through `Li` would, does not suffice.

No `margin` site: this is a strict lower bound on a quantity, and a multiplicative margin loosens
an upper bound, so a site here would point the wrong way (as on `ButheNumerics.v1`). -/
noncomputable def neg_lemma_3_constant_gt_at_10 : Prop :=
  0.1 < li 10 - primeCounting 10 - (10 - Chebyshev.theta 10) / Real.log 10

end ButheNumerics.v3
