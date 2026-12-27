# Provenance: `Solutions/Rosser1941.v1`

This solution proves `Rosser1941.v1.theorem_19` unconditionally on the core IEANTN pin
(`leanprover/lean4:v4.34.0-rc2`, Mathlib `71a80585ee495fc24472fd0eaffc89d94e4fd8d6`).

It vendors the exact minimal local transitive import closure of `RSBounds.Rosser1941`
from `Solutions/RosserSchoenfeld.v2/` in this repository (commit
`098177b7dadeb929d6d8454b5960ef4cf7d2d45c`), with no cross-solution path dependencies
so that Comparator verification remains self-contained.

## Vendored closure

219 Lean modules copied verbatim (preserving original headers and notices):

- `RSBoundsCompat`: 3 modules
- `Proof/RSBounds`: 82 modules
- `Proof/TernaryGoldbach`: 35 modules
- `Proof/Zeta23`: 38 modules
- `Proof/ZetaLean`: 4 modules
- `Proof/RHHeight`: 11 modules
- `Proof/RHHeight100`: 28 modules
- `Proof/HardyFirstZero`: 6 modules
- `Proof/HardyTenZeros`: 12 modules

Original copyright and license files are copied verbatim under `licenses/` from
`Solutions/RosserSchoenfeld.v2/licenses/`.

## Upstream lineage

As recorded in `Solutions/RosserSchoenfeld.v2/README.md` and
`Solutions/RosserSchoenfeld.v2/source-provenance.json`:

- `RSBounds` and the height-100 zero-certificate development:
  `Garald1/PrimeNumberTheoremAnd` at `087f4418a84516a34cddaa8883062abfd0fc7e4e`
  (`Projects/RSBounds`), with compatibility adaptations for Lean `v4.34.0-rc2` / Mathlib
  `71a80585ee495fc24472fd0eaffc89d94e4fd8d6` already carried in `Solutions/RosserSchoenfeld.v2/`.
- `TernaryGoldbach`:
  `calr3/ternary-goldbach` at `ce82a5b2a4ed5039c4750c0d62f0b0f2b833be0`.
- `Solution.lean`: newly written bridge in this contribution equating
  `IEANTN.zetaZeroesSum Set.univ (Set.Ioc 0 T) (fun _ ↦ (1 : ℝ))` with
  `TernaryGoldbach.RSBounds.Rosser1941.positiveZeroCount T`.

## Import-narrowing adaptations

No proof term or theorem statement in the vendored closure was altered. To avoid pulling in the
entire `Mathlib` umbrella module (which both speeds up builds and avoids unrelated Mathlib files
evicted by iCloud locally), six umbrella `import Mathlib` lines were replaced with targeted
Mathlib imports, and five transitive Mathlib imports were added explicitly:

- `Proof/TernaryGoldbach/Explicit/LogNumerics.lean`
- `Proof/TernaryGoldbach/Prelim/RamareHarm.lean`
- `Proof/TernaryGoldbach/Statement.lean`
- `Proof/ZetaLean/Rigor.lean`
- `Proof/ZetaLean/IntervalExp.lean`
- `Proof/ZetaLean/IntervalCExp.lean`
- `Proof/TernaryGoldbach/MinorArcs/Montgomery.lean` (`import Mathlib.Algebra.Order.Chebyshev`)
- `Proof/TernaryGoldbach/Explicit/ZeroCount.lean` (`import Mathlib.Analysis.Complex.ExponentialBounds`)
- `Proof/TernaryGoldbach/Explicit/LGrowthPoly.lean` (`import Mathlib.Analysis.Complex.ExponentialBounds`)
- `Proof/TernaryGoldbach/Explicit/ExplicitFormula.lean` (`import Mathlib.NumberTheory.LSeries.Nonvanishing`)
- `Proof/TernaryGoldbach/Explicit/MellinPlancherel.lean` (`import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp`)
