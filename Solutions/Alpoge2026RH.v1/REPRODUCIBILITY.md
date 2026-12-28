# Reproduction and verifier plan

This is a draft submission with a public proof dependency. Full clean source
reproduction and Comparator replay remain pending. This plan is not a receipt.

## Revisions and current evidence

The public package is `hakonlonmo/compact-rh-ieantn` at
`38189a436476520aa61a927ca093b993360cdc03`. Its proof sources and pins are
byte-identical to the audited port `fa7b8ae9e066665a48004c76390244c98691d5df`;
later commits change package-checking scripts and documentation. It exports
`CompactRH` → `Main` → `New.Main` → the actual unconditional theorem
`riemannHypothesis : RiemannHypothesis`. Its reference source is
`lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`, `grh-compact/`.
Both port and core use Lean `v4.34.0-rc2` and Mathlib
`71a80585ee495fc24472fd0eaffc89d94e4fd8d6`; all nine shared pins match.
Only `propext`, `Classical.choice`, `Quot.sound` occur in the recursive root
and solution axiom checks. No cross-version object is admitted.

The exact theorem, generated challenge and Mathlib predicate were checked
locally. A fresh source checkout passed the root audit using 795 individually
hash-checked matching-pin objects. This is cached reproduction, not a full
fresh source build. The package carries the source manifest, reference diff,
LICENSE, NOTICE and ATTRIBUTION.md; historical production logs remain preserved.

The local, self-contained `compact-rh-ieantn-fa7b8ae9.bundle` contains the
package revision and its Git history, without personal-cache dependencies.
It is 4,141,537 bytes, SHA256
`f160e3af6631764d3a5bca0b9b3063d8ab97b20abc1223cc5267cf53f46d518f`.
`git bundle verify` passes. A fresh clone from the bundle, detached at the
exact package revision, passes `scripts/check_package.py` with no Git
alternates and no `.lake` directory. This is a source-portability check;
no additional root compilation or clean source build is claimed.

Historical repository checks were run at proposal revision
`38bd1b29f0730c3b9e668cb73bce3b75a1e544e4`. At that checkpoint the full core
built and the full fingerprint CLI matched all 228 conclusions. All 110 nodes
passed the then-current Palomar schema
at `e6254aed82dfc3bace3b4a7109c2c29a1cca56e8`. Aggregate offline checking passes
in a fresh independent clone with the intended upstream origin, and checks
only receipt URL shape. The original fork-origin failure is retained.
See `evidence/repository-checks.json` for commands, hashes and resource records.

## Clean reproduction procedure

1. Fetch the public package over credential-free HTTPS at the exact revision
   above. This anonymous source-check step and the solution's Lake manifest
   resolution have passed; all nine shared pins remain equal to core.
   `evidence/publication-checks.json` distinguishes these checks from proof
   compilation. The temporary local manifest-resolution checkout reused Git
   source objects via alternates, but the independent anonymous package clone
   did not; neither operation claims a clean proof rebuild.
2. In a fresh checkout of the package revision, run
   `python3 scripts/check_package.py`, then `lake exe cache get` to obtain
   matching pinned dependencies. Record the resolved compiler version, all
   dependency revisions and source hashes. No RH output objects should exist
   before a clean source test.
3. Run `python3 scripts/build_serial.py` on an admitted, otherwise idle Linux
   runner. It processes the 794 production modules, entry and root audit in
   order, launching one Lean process at a time. The limits are a 6500-MiB Lean
   heap, 6608-MiB process-group RSS, 8-GiB available-memory reserve and at most
   240 seconds per module. Preserve failures and logs; investigate the cause
   before any retry. This script produces oleans and an exact root audit.
4. Separately measure the Lake-managed library build required by the official
   script. The configured RH and solution libraries use the default `leanArts`
   facet: `.olean`, `.ilean`, generated C and Lake's build records. The cached
   795-module RH copy has oleans but lacks the corresponding `.ilean`, C and
   trace files; direct olean compilation does not establish a no-op Lake build.
   Static/shared library and native `.o` facets are separate. Transitive
   precompiled dependencies and the verifier executable targets can still
   require native compilation. Do not budget native `.o` files for every RH
   module solely because the official script invokes bare `lake build`.
   The package's `-j1` is a Lean compiler argument, not demonstrated serial
   scheduling of all Lake jobs. Measure the whole process tree on an isolated,
   admitted runner. Preserve accepted oleans: Lake rebuild code can clear old
   outputs, so do not run this experiment in the accepted cached checkout.
5. In a fresh IEANTN proposal checkout with the final public dependency,
   rerun generation, pins, closure, full fingerprints and current metadata
   checks. Compile the actual solution and its `Audit.lean`; compare the full
   elaborated type against the generated challenge. The solution must never
   import Challenge. A cache-assisted alternative must check both pins and
   every reused source/object hash, and disclose exactly what was reused.
6. Run the unchanged `scripts/verify-comparator.sh Alpoge2026RH.v1` locally
   with its required tools, under a whole-process resource monitor. Preserve
   wall time, peak RAM, disk use, export size, exit status and source hashes.
   The script enforces NanoDa and the three allowed axioms. Only an actual
   successful run can change `COMPARATOR_PREFLIGHT_PASS` to PASS.

Official dispatch and the upstream environment approval are separate gates.
No local command creates an official receipt. Publication was separately
authorized; official verification dispatch has not been requested.

## Verifier pins and host requirements

The checked IEANTN `scripts/verify-comparator.sh` has SHA256
`d8dcf892383617e7f45905b14d2563f54f2c30c983e9edc1946231cbf1cc6b0b`.
It fixes these revisions:

| Tool | Revision |
|---|---|
| Comparator | `10dd2b33dc43751af3257f4d684535375306f162` |
| lean4export | `cacf989bd75f608700820f6afc595f32e7a99a4d` |
| landrun | `811cfff51ceaf3d9843708aa6d22e9b84ccac8b4` |
| NanoDa | `68d5ca9db226849b41a6fff59d796ff19d0a8840` |

Linux with Landlock, Cargo, Git, Go, Lake and Python is required. The current
workflow selects Go 1.24.0 and `ubuntu-latest`; its timeout defaults to 180
minutes and cannot exceed 360. Check the actual assigned runner's resources
before dispatch; the runner label alone is not a resource measurement.

Historical local evidence (with later tooling progress below):

| Measurement | Result |
|---|---|
| Host RAM | 16,440,328,192 bytes; Landlock ABI 4 |
| Free disk after core checks | 10,333,552,640 bytes at the recorded sample |
| Existing matching Mathlib build | 7,252,992,000 allocated bytes |
| 795 admitted RH olean files | 2,741,862,904 logical bytes |
| Fresh cached root audit | 3.39 s, 6,303,264 KiB peak RSS |
| Actual node solution compile | 3.62 s, 6,437,832 KiB peak RSS |
| Production maximum recorded RSS | 6,623,392 KiB |
| Full fingerprint command | 7.66 s, 4,329,304 KiB process-group RSS |
| Actual local verifier script | Exit 1: `cargo is required`; no Comparator replay started |
| Independently built pinned exporter | PASS in 6.08 s, 1,760,488 KiB process-group RSS |
| Exporter smoke test | `Nat.add_zero` present in a complete 36,387-byte export |
| RH export, first attempt | Memory-pressure guard stop: 6.37 s, 1,773,936 KiB sampled peak RSS, zero output bytes |
| RH export, warm-input retry | Memory-pressure guard stop: 4.02 s, 5,245,096 KiB sampled peak RSS, zero output bytes |

The export attempts use the unmodified pinned exporter and the exact node
solution. The single retry followed fresh source/object hash checks for all
795 RH objects, a read-only source-import inventory, 100% RH object page
residency and a quiet pressure sample. Both attempts exceeded the unchanged
one-second cumulative system memory-pressure guard. The completed logs and
export files were empty, so the internal stopping phase is unknown. The
`resource_interpretation` field in the preserved `evidence/export-validation.json`
contains a historical import-phase attribution; the observations do not
establish that attribution. The recorded measurements and failures are unchanged.
Memory availability stayed above 12 GiB, RSS remained below its cap and no swap-out
occurred. Input warming did not resolve the stop. No complete RH export or
minimum RAM requirement follows from these attempts. The retry admission is
consumed; preserve both logs and use an admitted isolated runner for the next
measurement. Do not weaken the guard or repeat the same local attempt.

On 2026-12-28, task-local Go 1.24.0 and Rust/Cargo 1.90.0 passed version
checks; the exact pinned NanoDa and Landrun builds passed in 52.48 s and
36.43 s, with sampled peaks of 348,904 and 266,672 KiB respectively.
NanoDa checked the 38-declaration smoke export both directly and with the
pinned Comparator's sandbox arguments. Strict Landrun defaults require a
newer ABI than this host; Comparator already selects `--best-effort`, and
its configured small checker command passed. The unchanged RH export and
full Comparator gates remain pending. Disk has recovered to roughly 61 GiB
free; RAM admission and whole-pipeline resource measurements remain unresolved.
The full fingerprint command's historical 4,329,304-KiB peak and the RH root's
6,303,264-KiB peak do not fit the current available memory while retaining
the existing 8-GiB reserve, so those workloads were not repeated for publication.
Source/pin identities and preserved audit/fingerprint evidence are checked instead.
Full Lake-managed RH library build and completed export/replay time, RAM and
disk requirements remain unmeasured. The upstream README's
64-GB Comparator estimate refers to a different build and is only a planning
input, not a measured minimum for this port.

The next practical verifier step is to agree a sufficiently provisioned runner
and cache policy, then measure the exact pinned pipeline before requesting
official dispatch. Do not infer a sub-six-hour clean run from module counts
or historical timings affected by host suspension.
