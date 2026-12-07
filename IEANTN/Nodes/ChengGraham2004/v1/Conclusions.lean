/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
-/
import IEANTN.Vocabulary

/-!
# Node `ChengGraham2004.v1`

Cheng and Graham, *Explicit estimates for the Riemann zeta function*,
Rocky Mountain J. Math. **34** (2004), no. 4, 1261-1280.

The exponential-sum machinery underneath `Hiary2016`, and so underneath `KLN` and the whole `FKS`
chain. `Hiary`'s proof of his van der Corput lemma applies three results from here: `[Lemma 5]`,
the Weyl-van der Corput lemma "in the more precise form presented at the bottom of page 1273";
`[Lemma 3]`, the van der Corput second-derivative test, at the step `Hiary`'s source labels
`corput second der`; and the summation estimates following `[Lemma 7]`.

**This node states nothing yet, and that is deliberate rather than merely pending.**

Its Lemma 3 is the erroneous one. `FKS` records that Hiary's constant "relies on an erroneous
explicit version of van der Corput second derivative test due to Cheng-Graham", and that correcting
it moves `a_1` from `0.63` to `0.77` -- which is why `Hiary2016.v1` and `KLN.v1` both state `0.77`.
Transcribing Lemma 3 as printed would put a knowably wrong statement into the network, which is
precisely what the network exists not to do.

## What to add first

Nothing, as things stand: the **corrected** second-derivative test now has a home of its own.
It is argued in D. Patel, *An Explicit Upper Bound for `|zeta(1 + it)|`*, Indag. Math. (N.S.)
**33** (2022), no. 5, 1012-1032, Section 2 -- Lemma 2.1 corrects Cheng-Graham's Lemma 2 and
Lemma 2.3 corrects their Lemma 3 (the "Footnote 3" this note once cited is about typos in a
different proof). The paper is on arXiv as 2009.00769 and both corrections are stated, with
receipts, as `Patel2020.v1.cheng_graham_lemma_2` and `Patel2020.v1.cheng_graham_lemma_3`. Transcribing
the printed Lemma 3 here would still put a knowably wrong statement into the network.

Lemmas 5 and 7 are not implicated and could be stated on their own. Nothing consumes them
directly, so there is no reason to yet.
-/
