# Proposed RH node

This draft proposal records one conclusion from the compact Alpöge/Claude
research artifact: the existing global Mathlib `RiemannHypothesis`, with no
node premises. `Conclusions.lean` imports only
`Mathlib.NumberTheory.LSeries.RiemannZeta`. The 794-module proof lives in a
separate dependency of `Solutions/Alpoge2026RH.v1/`, outside the fast core build.

Source: [compact edition at the immutable reference revision](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact),
`src/Main.lean`, `riemannHypothesis := New.zeta_zeros_on_line New.grh`.
The source attributes the proof to Levent Alpöge with Claude, its Lean text to
Claude, and acknowledges Anthropic's direction and suggestions for the compact
rewriting. The external package retains Apache-2.0 LICENSE, NOTICE and
ATTRIBUTION.md, including attribution for adapted Mathlib material.

Machine checks have been reported independently upstream and run locally on
the port. No completed line-by-line human mathematical review is claimed.
Whether this research artifact satisfies IEANTN's accepted-result/preprint
criterion remains a maintainer decision; see [scope and runner inquiry #579](https://github.com/teorth/IEANTN/issues/579).
The plausible network connection is to finite-height RH and Schoenfeld error
bounds. Those consequences belong in follow-ups, not in this first node.

The local root has exact type `riemannHypothesis : RiemannHypothesis`, with
recursive axioms only `propext`, `Classical.choice`, `Quot.sound`. Local audit
status is not an official Comparator receipt. Accordingly the designated
justification remains `none-yet` pending the ordinary verification workflow.
The [proof package](https://github.com/hakonlonmo/compact-rh-ieantn) is public;
the solution manifest pins its exact revision. No official receipt, completed
human review, source-scope acceptance or merge is claimed here.
