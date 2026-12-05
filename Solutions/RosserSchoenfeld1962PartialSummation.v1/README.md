# Rosser–Schoenfeld (1962), prime-reciprocal partial summation

This small solution proves three conclusions:

* `equation_4_18`: the finite partial-summation identity, unconditionally for every real
  `x > 1`, including the empty-prime interval below 2.
* `mertens_limit_from_integrable_error`: if
  `K(t) = (theta(t)-t)(1+log t)/(t^2 log^2 t)` is integrable on `(2, infinity)`,
  then `S(x)-log log x` tends to `1/log 2-log log 2 + integral_2^infinity K(t) dt`.
* `equation_4_20_from_mertens_limit`: for the same integrability assumption and a real
  `B` identified by that limit, equation (4.20) holds for every `x > 1`, with a **minus**
  sign before the tail integral.

The latter two are conditional deductions. They do not prove tail integrability, the
Euler-constant/prime-series representation (2.7), a numerical bound on B, Theorem 20,
Lemma 13, or Theorem 5. `IntegrableOn` requires absolute integrability. No theorem is
inferred from the junk value of an integral of a nonintegrable function.

`PartialSummation.lean` specializes Mathlib's Abel summation with
`a(n) = if n.Prime then log n else 0` and `f(t)=1/(t log t)`. The main-term primitive
is `log log t - 1/log t`. Mathlib's elementary `theta(x) <= x log 4` proves that
`(theta(x)-x)/(x log x)` tends to zero. Improper-integral convergence, uniqueness of
limits, and splitting at x then give (4.20). No numerical certificates are used.

The inclusive prime sum is the exact definition already used in
`RosserSchoenfeld1962Theorem5.v1`. That module supplies a definition only: none of its
conclusions is assumed. The four previously completed elementary reductions are unchanged.
The parameter B can be supplied unchanged to Theorem 20, Lemma 13 and Theorem 5.

From the repository root, build the generated challenge:

```bash
lake build IEANTN.Nodes.RosserSchoenfeld1962PartialSummation.v1.Challenge
```

Then from this solution directory:

```bash
lake build
python3 audit.py
```

At the repository's existing Lean `v4.34.0-rc2` / Mathlib
`71a80585ee495fc24472fd0eaffc89d94e4fd8d6` pin, the packaged solution build passed in
**6.45 s**, with peak RSS **3,136,272 KiB (2.99 GiB)**, reusing the existing Mathlib cache.
The helper and adapter modules were compiled in that measurement. All three exact
`pp.all` challenge/solution types matched; each theorem's axiom list was exactly
`propext`, `Classical.choice`, `Quot.sound`. There are no `sorry`, new axioms or
`native_decide` in the solution.

These are local compilation, type and axiom checks, **not Comparator/Landlock/NanoDa
verification**. No official workflow was dispatched, no receipt was written, and metadata
remains `none-yet` / `awaiting-verification`. The generated challenge intentionally has
`sorry`; it is never imported by this solution.

The [Lemma 9 solution](../RosserSchoenfeld1962Lemma9.v1/README.md) reuses the reciprocal
kernel and bounds the psi-theta contribution to this tail. The quantitative signed
psi-error estimate, theta boundary bounds, and Theorem 20 remain separate obligations.
