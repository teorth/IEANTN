# Attribution and source scope

The inequality is Rosser and Schoenfeld's original Lemma 13, (8.9), page 86
of *Approximate formulas for some functions of prime numbers* (1962).
The conclusion reuses the existing IEANTN predicate and series constant.
This pipeline gives an RH-conditional proof; it does not claim that the
original paper needed RH.

The RH-to-psi implication comes from Andrew V. Sutherland's
`schoenfeld-rh-lean` at `0e52d7b1a83fb548f6395546828a923a2e3d9627`.
Its README credits Claude Code Fable 5.2 and GPT 6.2 Astra, working at
Sutherland's request, and states that the Lean code has not been reviewed
line by line by a human. Its Apache-2.0 license and attribution are retained
in `upstream/`; the original PrimeNumberTheoremAnd notices are also retained.
The reverse implication is not copied.

The compatibility port targets Lean `v4.34.0-rc2` and Mathlib
`71a80585ee495fc24472fd0eaffc89d94e4fd8d6`. It narrows or renames imports and
repairs five proofs for the older library. `PROVENANCE.json` records each
source's original and port hashes and the proof repairs. A compatibility
notice is the only addition to each otherwise unchanged audited port file.
The existing small-range Schoenfeld certificate is reused unchanged; this
contribution generates no new numerical interval or certificate.

The RS1962 analytic helper proofs were developed by Håkon Xue-Lønmo with
Codex and audited locally before this extraction. Three helper modules are
copied byte for byte. `TailAnalysis` retains its declaration bodies and uses
ordinary imports to match IEANTN's statement modules. Two more helpers are
trimmed to the needed Lemma 13 argument, with the Mertens limit and
partial-summation identity exposed as node premises; their headers also use
ordinary imports. The reversible header transformations are recorded in
`PROVENANCE.json` and checked by `check_sources.py`.

The extracted solution has now passed its own local compilation, exact
challenge-type comparison and transitive axiom audit. These checks are
separate from the earlier input audits and from independent Comparator
verification, which remains outstanding.

The RH node's Alpöge–Claude/Anthropic attribution belongs to PR #580 and its
proof package. Here only the RH proposition is imported as a hypothesis.
No compact RH source or proof object is part of this solution.
