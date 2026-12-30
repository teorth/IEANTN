# Local readiness — 2026-12-28

**LEMMA13_PR_READY** means the exact RH-conditional implication is locally
verified and this unpublished branch is ready for review/publication authorization.
It does not mean unconditional Lemma 13, Comparator certification, or acceptance.
The branch is stacked on RH PR #580 at
`e893b705eea8545f85cdc12c2904b49c8f99b029`; #580 and existing receipts are unchanged.

| Gate | Status | Evidence |
|---|---|---|
| Exact original conclusion | PASS | Existing Lemma 13 predicate at `seriesConstant`; kernel `rfl` probe in `Audit.lean`. |
| Explicit mathematical inputs | PASS | RH, verified Mertens reciprocal limit and verified partial-summation identity; exact generated challenge type. |
| Source integrity and pins | PASS | Source inventory, reversible header transformations, nine exact shared Git pins and preserved historical audits. |
| Local compilation | PASS | 98 local/core modules compiled individually; no complete RH proof imported. |
| Exact elaborated type comparison | PASS | Nonempty `pp.all` output from separate challenge/solution probes matches byte for byte. |
| Transitive axioms | PASS | 91 proof modules, 1,154 theorem constants; only the three permitted foundational axioms. |
| Targeted statement fingerprints | PASS | Canonical repository algorithm; all three input fingerprints reproduced exactly. |
| Dependency closure | PASS | 6,335 imported modules inspected; no challenge or compact RH module. |
| Repository structural checks | PASS | Pins, closure, graph, generated challenges, Palomar metadata and aggregate offline checks; see `LOCAL_VALIDATION.json`. |
| Entire repository rebuild/fingerprint sweep | PENDING | Run core CI on the proposed branch; the local fingerprint check is explicitly targeted. |
| Clean dependency source rebuild | PENDING | Local run reused matching pinned caches. |
| Independent Comparator verification | PENDING | No dispatch or receipt. |
| Publication | PENDING | Explicit user authorization required; no new PR has been published. |

The former 9 GiB startup requirement was a conservative administrative reserve
(8 GiB runtime floor plus headroom), not an observed proof requirement. A separate
versioned guard implements the user's reduced-Lemma-13-only authorization. All
old guards and audit artifacts remain intact. See `README.md` for the measured
resource envelope and the distinction between per-check limits and cumulative
system-wide swap activity.

The first build exposed a module-format mismatch at `TailAnalysis`: an explicit
Lean `module` cannot import IEANTN's ordinary statement module. Three adapter
headers were normalized to ordinary imports without changing declaration bodies.
The failure log and old sources were retained; the successful prefix was reused.
The repaired complete solution and all proof checks then passed.

Next: review the three node inputs and vendored source closure, authorize the
separate stacked draft PR, and request upstream independent verification through
the normal approval process. No original RS1962 completion marker is changed.
