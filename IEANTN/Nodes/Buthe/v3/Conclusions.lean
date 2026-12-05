/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
-/
import IEANTN.Nodes.Buthe.v2.Conclusions

/-!
# Node `Buthe.v3` — Büthe's Lemma 3 with the sign of `A` corrected

**The corrected form of `Buthe.v2.lemma_3_bounds`, which is refuted.** See issue #268: the paper
prints `+ A log x / √x` in both displayed bounds, and the identity its own proof rests on gives
`− A log x / √x`. Since `A < 0` wherever Büthe evaluates it, `+A` makes the upper bound *stronger*
than the identity permits, by `2|A| log x / √x`, and that is reachable because `a` is universally
quantified here while the slack in the paper's integral bound (6.14) is not.

This node states the lemma the proof gives. Nothing else changes: the hypotheses, the ranges, the
middle term and the lower endpoint `max(a, 10⁷)` are all as in `Buthe.v2`, and `lemma3A` is
imported from there rather than restated, since the definition was never in question.

`Buthe.v2` stays, as refuted statements always do — the network's claim is about the literature,
and a published lemma that is false as printed is a fact about the literature. What it does not
stay as is an open piece of work: a solution for it cannot exist.

## Where the corrected sign comes from

The paper's (6.17) reads

`π(x) − π(a) = li(x) − li(a) − (x − θ(x))/log x + (a − θ(a))/log a − ∫ₐˣ (t − θ(t))/(t log²t) dt`,

which was checked to zero residual at five `(a, x)` pairs, so it is correct as printed. Rearranged,

`li(x) − π(x) = (x − θ(x))/log x + I − A`,  where `A = π(a) − li(a) + (a − θ(a))/log a`

and `I` is the integral. Dividing by `√x / log x` sends `−A` to `−A log x / √x`. The term is
`+A` in the paper and `−A` here; everything else in the display is unaffected.

## The integral bound (6.14) is false as printed

The paper bounds `I` with its (6.14),

`∫ₐˣ dt/(√t log² t) ≤ (2√x/log² x)(1 + 5/log x)` for `a ≥ 12`, `x ≥ 10⁷`.

At `a = 12`, `x = 10⁷` the left side is `35.4002` and the right side `31.8965`. With `a = 12` it
fails for every `x` from `10⁷` to about `1.924 · 10¹⁴`.

The display and the sentence that gets (6.14) from it contradict each other. The display prints

`∫_α^{α+i∞} e^{u/2}/u² du = -2 e^{α/2}/α² (1 + 4/α + Θ(16/α²))`,

and that sentence uses `16/α ≤ 1` for `α ≥ log(10⁷)`. The estimate gives `Θ(16/α)`, not
`Θ(16/α²)`: the remainder after (6.15) is at most `32/α³`, which is `16/α` relative to `2/α²`.

The printed `5` is the wrong power evaluated at the bottom of the range. With `Θ(16/α²)`,
`1 + 4/α + 16/α² = 1 + (4 + 16/α)/α`, and `4 + 16/α = 4.9927` at `α = log(10⁷) = 16.1181`, so `5`
is that quantity rounded up. With the correct `16/α` the same step gives `4 + 16 = 20`. Checked
with the closed form, `1 + 20/log x` stays above the integral for `a = 12` out to `10¹⁹` (the
ratio is `0.7597` there, and it rose on a log-spaced grid from `10⁷`); a larger `a` only shrinks
the integral.

So the paper's route does not prove the lemma below. This is not a counterexample to it either;
see the note in `formalization.yaml`. The repair is `Buthe.v5`: `1 + 8/log x` in place of
`1 + 5/log x`, nothing else changed, with a `lean-comparator` receipt since #338.

## What this costs the paper's own use of it

Büthe applies Lemma 3 at `a = 1500` with `C = 1.95` to get (1.9) on `[10⁷, 10¹⁹]`, checking
`x ≤ 10⁷` directly. With the sign corrected the derivation acquires `+|A(1500)| log x / √x`, and
`A(1500) = −3.635606`, so (1.9) as printed no longer follows at the bottom of that range:
`|A| log x/√x` exceeds the room the constants leave until about `x = 2.96 · 10⁷`. The printed (1.9)
still looks comfortably true — `1.7299` actual against `2.2671` claimed at `x = 10⁷` — but the
route to it has a gap on `(10⁷, 2.96 · 10⁷)` that the paper's direct check does not cover, and
bounding the integral by its true value instead of by (6.14) widens the gap to about
`(10⁷, 5.40 · 10⁸)`. Two
consequences for the network, both recorded on `Buthe.v1.theorem_2_li_minus_pi` rather than here:
the fact (1.9) needs from `ButheNumerics` is now a *lower* bound on `A(1500)`, not
`lemma_3_constant_nonpos`'s `A(1500) ≤ 0`; and the direct-check threshold has to move.

## Conventions

As `Buthe.v2`: `li` is the **un-offset** logarithmic integral and `π` the ordinary prime-counting
function. `li 2 ≈ 1.045`, so a consumer working with `Li` must convert.
-/

namespace Buthe.v3

open IEANTN

/-- **Lemma 3, the two-sided estimate, with the sign of `A` as the paper's own proof gives it.**

If `c ≤ (x − θ(x))/√x ≤ C` for every `x ∈ [a, b]`, with `b > 10⁷`, `12 < a < b`, `c ≤ 0 ≤ C`, then
for every `x ∈ [max(a, 10⁷), b]`,

`(li(x) − π(x)) / (√x / log x) ≤ (x − θ(x))/√x + (2C / log x)(1 + 5 / log x) − A(a) log x / √x`

and the matching lower bound with `c` in place of `C`.

Identical to `Buthe.v2.lemma_3_bounds` except for the two signs, which is the point. Note that the
correction *weakens* the upper bound and *strengthens* the lower one, so the lower conjunct here is
the one that needs proving — `Buthe.v2`'s lower conjunct was true as stated, giving away
`2|A| log x / √x`, and only its upper conjunct was false.

It imports nothing, since every input arrives as a hypothesis, so a Lean proof is its whole
justification. The paper derives it from (6.17) and its integral bound (6.14). (6.17) is correct,
but (6.14) is false as printed, so that derivation does not go through; see the module docstring. -/
noncomputable def lemma_3_bounds : Prop :=
  ∀ a b c C : ℝ, (10 : ℝ) ^ (7 : ℕ) < b → 12 < a → a < b → c ≤ 0 → 0 ≤ C →
    (∀ x ∈ Set.Icc a b,
      c ≤ (x - Chebyshev.theta x) / Real.sqrt x ∧
        (x - Chebyshev.theta x) / Real.sqrt x ≤ C) →
    ∀ x ∈ Set.Icc (max a ((10 : ℝ) ^ (7 : ℕ))) b,
      (li x - primeCounting x) / (Real.sqrt x / Real.log x) ≤
          (x - Chebyshev.theta x) / Real.sqrt x
            + 2 * C / Real.log x * (1 + 5 / Real.log x)
            - Buthe.v2.lemma3A a * Real.log x / Real.sqrt x ∧
        (x - Chebyshev.theta x) / Real.sqrt x
            + 2 * c / Real.log x * (1 + 5 / Real.log x)
            - Buthe.v2.lemma3A a * Real.log x / Real.sqrt x
          ≤ (li x - primeCounting x) / (Real.sqrt x / Real.log x)

end Buthe.v3
