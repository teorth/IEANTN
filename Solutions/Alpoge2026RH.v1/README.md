# RH proof-only solution — draft submission

`Solution.lean` closes the single generated challenge with the unconditional
`riemannHypothesis : RiemannHypothesis` exported by `CompactRH`. It never
imports Challenge. The recorded local exact-type and recursive axiom checks
permit only `propext`, `Classical.choice`, and `Quot.sound`.

The [public proof package](https://github.com/hakonlonmo/compact-rh-ieantn)
is pinned in `lakefile.toml` and the Lake-generated manifest at
`38189a436476520aa61a927ca093b993360cdc03`. An anonymous HTTPS checkout passes
its source/package integrity check. Production proof sources, dependency pins,
audit provenance, LICENSE, NOTICE and attribution are byte-identical to the
audited port `fa7b8ae9e066665a48004c76390244c98691d5df`; later commits improve
package-checking scripts and documentation. The proof's original contribution
belongs to Alpöge/Claude, with the compact rewriting's Anthropic attribution
retained. This contribution supplies compatibility-port and packaging work.

Core and solution use Lean `v4.34.0-rc2` and Mathlib
`71a80585ee495fc24472fd0eaffc89d94e4fd8d6`; all nine shared pins match.
The 794-module proof is outside the fast core build. The core statement uses
Mathlib alone and has zero node premises. Finite-height RH, Schoenfeld and
RS1962 consequences are separate follow-ups.

`LOCAL_VALIDATION.json` and the historical files in `evidence/` record the
prior root/solution audits, identical challenge/solution `pp.all` types,
cached reproduction using 795 individually hash-checked matching-pin objects,
and repository checks at their stated revisions. They are preserved records,
not claims of a new full build at this submission commit. The conclusion,
challenge, solution and audit source remain unchanged. Current publication
and structural checks are recorded separately in `evidence/publication-checks.json`.

The original verifier command stopped at missing Cargo. Task-local Go 1.24.0
and Rust/Cargo 1.90.0 now exist, and pinned NanoDa/Landrun builds pass. NanoDa
checked 38 declarations in the preserved `Nat.add_zero` export both directly
and with the pinned Comparator sandbox arguments. This checks tool compatibility,
not RH. Both historical RH export attempts stopped at the unchanged pressure
guard with zero output; their internal stopping phase is unknown.

Complete clean source reproduction, the Lake-managed RH library build,
full Comparator/NanoDa replay, maintainer scope approval and an official
receipt remain pending. No completed line-by-line human mathematical review
or community acceptance is claimed. The node remains `none-yet` and
`awaiting-verification`. See [the reproduction plan](REPRODUCIBILITY.md) and
[scope/resource issue #579](https://github.com/teorth/IEANTN/issues/579).
