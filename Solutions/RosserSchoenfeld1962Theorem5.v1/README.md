# Elementary deductions for Rosser–Schoenfeld Theorem 5

This small Mathlib-only solution proves four **conditional** conclusions:

1. Theorem 20 implies the lower estimate on `1 < x <= 10^8`.
2. Theorem 20 implies the upper estimate on `681 <= x <= 10^8`.
3. Lemma 13 implies both estimates on `x >= 10^8`.
4. These inputs and the finite upper estimate on `286 <= x < 681` imply the two
   original Theorem 5 inequalities on their full domains.

Every input and output uses one shared real parameter B. This proves neither the input
estimates nor their validity for the Meissel–Mertens constant. No mathematical constant
identification is hidden in an axiom. The assumptions appear inside the quantified pipeline
propositions, which is why there are no node imports in the metadata.

`Elementary.lean` proves the real inequalities; `Solution.lean` supplies the Comparator-facing
adapters. The only numerical base check uses existing Mathlib bounds for `log 3` and `log 5`
to prove `4 log 681 < sqrt 681`. There are no generated numerical certificates, external
solution dependencies, or uses of `native_decide`.

From the repository root, using the existing pinned package cache:

```bash
lake build IEANTN.Nodes.RosserSchoenfeld1962Theorem5.v1.Challenge
lake --dir Solutions/RosserSchoenfeld1962Theorem5.v1 build
python3 Solutions/RosserSchoenfeld1962Theorem5.v1/audit.py
```

The audit compares the complete `pp.all` theorem types in separate Lean invocations, then
checks the axioms of all four compared theorems. Local results: types match, and every theorem
uses only `propext`, `Classical.choice`, `Quot.sound`. Warm-cache solution builds took
6.22 seconds initially and 7.38 seconds after the final source-header edit; the latter had
peak RSS 2,722,864 KiB (about 2.60 GiB). The proof source has 114 lines across two files.

These checks do not run Comparator's sandbox or NanoDa and do not produce an official receipt.
The node remains `awaiting-verification`, with `none-yet` designated. Official Comparator
verification is pending.

The [partial-summation solution](../RosserSchoenfeld1962PartialSummation.v1/README.md)
reuses this node's inclusive prime-sum definition without assuming these conditional
conclusions. Theorem 20, Lemma 13, and the finite upper interval remain explicit inputs here.

Developed with Codex under user direction. No mathematical novelty is claimed.
