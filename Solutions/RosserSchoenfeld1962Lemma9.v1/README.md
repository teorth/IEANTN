# Rosser–Schoenfeld (1962): Lemma 9 and the psi–theta tail

This solution proves Lemma 9, p. 85, including convergence of its improper integral:

```
integral_x^infinity t^(a-n-1)*(1+n*log t)/log(t)^2 dt
  <= n/(n-a) * x^(a-n)/log x,
```

for `0 <= a < n` and `x > 1`. Both parameters a and n may be real. This includes the
paper's instances at n = 1 and n = 2. The relation is **non-strict**, as confirmed in the
scan; the endpoint a = 0 is retained. The integration domain avoids the singularity at 1.

It also proves the useful specialization

```
integral_x^infinity (psi(t)-theta(t))*(1+log t)/(t^2*log(t)^2) dt
  <= 2.85240/(sqrt(x)*log x)                         (x > 1),
```

together with integrability. These two corollaries **explicitly import**
`RosserSchoenfeld1962.v4.equation_3_36`, the already verified strict bound
`psi(t)-theta(t) < 1.42620*sqrt(t)` for positive t. The decimal constants denote exact
rationals. The existing numerical proof is neither copied nor rebuilt.

The four public conclusions are:

| Conclusion | Scope |
|---|---|
| `lemma9_integrable` | Unconditional convergence under the stated scalar domains. |
| `lemma9` | Unconditional proof of the original non-strict inequality. |
| `psi_theta_tail_integrable` | Implication from the declared (3.36) node import. |
| `psi_theta_tail_bound` | Implication from that same import, with coefficient 2.85240. |

The (3.36) import already has a canonical Comparator receipt; its own import of (3.35)
also has one. The new corollaries are locally verified edges from that evidence, and do
not yet have official receipts themselves. No unproved zero estimate, finite-RH assertion,
or numerical certificate is introduced here.

The proof uses the primitive

```
F(t) = -n/(n-a) * t^(a-n)/log t.
```

It tends to zero. Its derivative is nonnegative and equals

```
t^(a-n-1)*(n*log t + n/(n-a))/log(t)^2.
```

Since `n/(n-a) >= 1`, that derivative majorizes the Lemma 9 integrand. Mathlib's improper
fundamental theorem proves the majorant's integrability and integral; comparison then
proves both required conclusions. This gives the paper's inequality without a separate
integration-by-parts development.

For the psi–theta corollaries, use n = 1 and a = 1/2, the nonnegativity `theta <= psi`,
and the declared (3.36) bound. The existing reciprocal kernel is reused unchanged.
Multiplication by `1.42620` produces `2*1.42620 = 2.85240`.

This verifies the integral component of the proposed replacement of
`2.04/sqrt(x)+4.5*x^(-2/3)` by `2.85240/sqrt(x)` in the modified Lemma 13 majorant,
after multiplication by `log x`. It **does not prove Lemma 13**: the signed psi-error
tail, zero estimates, theta boundary bounds and endpoint comparisons still need proofs.
Theorem 20 and the full Theorem 5 remain incomplete.

From the repository root:

```bash
lake build IEANTN.Nodes.RosserSchoenfeld1962Lemma9.v1.Challenge
```

Then from this solution directory:

```bash
lake build
python3 audit.py
```

Local evidence at the existing Lean `v4.34.0-rc2` / Mathlib
`71a80585ee495fc24472fd0eaffc89d94e4fd8d6` pin:

* Both modules build successfully (about 2.5 s each with the existing dependencies cached).
  Separate measured Lean checks took **3.28 s / 3,605,804 KiB (3.44 GiB)** for the analytic
  module and **3.33 s / 3,599,500 KiB (3.43 GiB)** for the corollaries and adapters.
  These are separate phases, not an uncached aggregate build time.
* All four exact `pp.all` types match their generated challenges. Every axiom list is
  exactly `propext`, `Classical.choice`, `Quot.sound`.
* Full core build passes: 4002 jobs. The solution contains 203 Lean source lines and about
  4.8 MiB of build artifacts. No numerical certificates or fresh Mathlib build were needed.
* Package pins are unchanged and the shared cache is reused. No dependency update was run.

Metadata remains `none-yet` / `awaiting-verification`. Comparator/Landlock/NanoDa and official
verification were not run; no receipt is claimed. Official Comparator verification is pending.

The [partial-summation solution](../RosserSchoenfeld1962PartialSummation.v1/README.md)
provides equation (4.18) unconditionally and the theta-error identity under explicit
absolute-integrability and constant-identification premises.
