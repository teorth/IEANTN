# The certified θ checks below 599, done by the kernel

A proof of both `LeanCertTheta.v1` conclusions. The node exists because
`PrimeNumberTheoremAnd` establishes these two facts with `native_decide`, which
introduces `Lean.ofReduceBool` and so cannot carry a Comparator receipt. This
solution changes the evaluator and nothing else: the checker is LeanCert's,
unmodified and pinned at the revision `Solutions/FKS2PiFloor.v1` already uses,
invoked at the same two tolerances and the same Taylor depth. The statements are
the committed ones, unchanged.

## Argument

1. `Checks.lean` proves the two Bool equations with `decide +kernel` —
   `checkAllThetaRelErrorReal 3 599 (768/1000) 20 = true` and
   `checkThetaRelErrorReal 599 (65/1000) 20 = true`. These are PNT+'s
   `allThetaChecks_3_599` and `thetaCheck599`
   (`IEANTN/Ramanujan/Ramanujan.lean`, lines 500 and 505), with `native_decide`
   replaced. They are the whole cost of the build: about 34 s and 33 s against a
   few seconds for everything else.
2. `Theta.lean` carries each checked integer to the reals of its cell with
   LeanCert's `abs_theta_sub_le_mul_of_checkThetaRelErrorReal` — sound because
   `θ` is constant on `[n, n+1)` while `x` grows, which is what the checker's
   margin accounts for — and divides through by `x` to reach `Eθ`. The real
   hypotheses `3 ≤ x` and `x < 599` give `3 ≤ ⌊x⌋₊` and `⌊x⌋₊ < 599`; the second
   conclusion is the single point `599`, where `⌊x⌋₊ = x`.
3. `Solution.lean` is the two-line bridge to the compared names.

The half-open range and the isolated endpoint are PNT+'s split, not a
convenience: `599` is checked at `0.065` rather than `0.768` because the next
piece of PNT+'s bound on `Eθ` needs
`Eθ(599) ≤ (log 599)²/(8π√599) = 0.06649…` there. `Audit.lean` checks the two
conclusions leave no gap between them.

## Validation

From the repository root:

```sh
lake -d Solutions/LeanCertTheta.v1 build
python3 scripts/ieantn.py progress LeanCertTheta.v1
```

The default build includes `Audit.lean`: two tolerances the checker must
*reject* (`0.6` on `[3, 20)`, below the true supremum `0.64165…` as `x → 5⁻`,
and `0.001` at `599`), the closed-interval composition of the two conclusions,
and an exact axiom guard permitting only `propext`, `Classical.choice` and
`Quot.sound`. Every computation here is kernel-verified; `native_decide` appears
nowhere, which is the entire point of the node.

Comparator and NanoDa verification requires the maintainer-approved Linux
workflow and has not run locally — Comparator needs Landlock and `systemd-run`.
What was checked locally is both of Comparator's own guarantees: the compared
declarations have the challenge's types, and both depend on exactly the three
permitted axioms. The node's designated justification remains the `numerical`
one and no receipt is supplied; that is the verification workflow's to write.

## What this retires

`DudekPlattNumerics.v2`'s two π bounds import these two conclusions, and they
were the only places in PNT+'s route from `θ` to Ramanujan's inequality where no
kernel checks anything. If this verifies, that chain has no computational
component at all: its remaining unproved inputs are three literature claims and
`FKS2.v1.corollary_14`, which already holds a receipt.
