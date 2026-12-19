/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import IEANTN.Vocabulary.Zeta

/-!
# Node `Rosser1941.v1`

J. B. Rosser, *Explicit bounds for some functions of prime numbers*, Amer. J. Math. **63**
(1941), 211-232. Theorem 19 is the explicit Riemann-von Mangoldt bound

`|N(T) - F(T)| < 0.137 log T + 0.443 log log T + 1.588` for `T ≥ 2`,

with `F(T) = (T/2π) log(T/2π) - T/2π + 7/8`.

Kadiri and Lumley quote it as display (2.32) on page 6 of arXiv:1407.7902v1, with the constants
`a₁ = 0.137`, `a₂ = 0.443`, `a₃ = 1.588` of their Theorem 3.2 (d) on page 11, "Rosser
[17, Theorem 19]".

## The count

`N(T)` counts zeroes with `0 < Im ρ ≤ T`, with multiplicity, the convention `ZeroCount.v1`
records for Rosser. It is written out here from `zetaZeroesSum` with `Set.Ioc`, as `ZeroCount.v1`
does, rather than through `IEANTN.HasRvMBound`, whose `zetaN` counts `Set.Ioo`. The
`ZeroCount.v1` module docstring explains why the two conventions give equivalent bounds.

The sum has finite support, since the zeroes of `ζ` in a bounded rectangle are finitely many, so
the `tsum` junk value does not arise.
-/

namespace Rosser1941.v1

open Real IEANTN

/-- **Theorem 19.** For every `T ≥ 2`,

`|N(T) - ((T/2π) log(T/2π) - T/2π + 7/8)| < 0.137 log T + 0.443 log log T + 1.588`,

where `N(T)` is the number of zeroes of `ζ` with `0 < Im ρ ≤ T`, counted with multiplicity.

Rosser 1941, Theorem 19, page 223. Kadiri and Lumley, arXiv:1407.7902v1, page 6 display (2.32)
with page 11 Theorem 3.2 (d), print the same constants with `≤`; the strict form is Rosser's. -/
def theorem_19 : Prop :=
  ∀ T : ℝ, 2 ≤ T →
    |zetaZeroesSum Set.univ (Set.Ioc 0 T) (fun _ ↦ (1 : ℝ)) -
        (T / (2 * π) * log (T / (2 * π)) - T / (2 * π) + 7 / 8)| <
      0.137 * log T + 0.443 * log (log T) + 1.588

end Rosser1941.v1
