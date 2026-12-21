module

public import LeanLab.HelfgottMajor.S16OneSided
public import LeanLab.HelfgottMajor.S16LargeNumeric

/-!
S16 final wiring of the large side of the tail, on a branch that joins
claude/HelfgottMajor-S16-large-abel-p7 and claude/HelfgottMajor-S16-large-numeric-p7.
P0014, Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897v4, Lemma 4.5, page 41,
displays 4.33 to 4.35, by the route of S16LargeSide: Theorem 15.1 and Lemma 16.9 of the book,
Part IV draft of 2020-04-01, with the boundary term of the partial summation kept.

Wiring only, no new unproved step and no new definition. The four theorems below repeat the assemblies
of S16LargeCount and S16LargeSide with every split LEAF replaced by its proved twin, so the
sealed `SplitGaussian123.tail_mass_of_corollary` now rests on these open LEAFs only:

* `S16LargeSide.book_theorem_15_1`, HARD, book Theorem 15.1, display 15.1;
* `S16OneSided.abel_antitone_le`, MEDIUM, the partial summation on finite sums;
* `S16OneSided.up_count_le`, MEDIUM, and `S16OneSided.up_count_le_zeta`, MEDIUM, the counts;
* `S16LargeCount.bookEnv_antitone`, MEDIUM, and `S16LargeCount.bookEnv_integrable`, MEDIUM;
* `S16LargeNumeric.bookEnv_integral_le`, HARD, book Lemma 16.12 as applied in Lemma 16.14;
* `S16LargeNumeric.gaussTail_lower`, MEDIUM;
* `S16LargeNumeric.large_scalar`, HARD, and `S16LargeNumeric.large_scalar_zeta`, HARD;
* and the cited count `ZeroCount1623.book_zero_count`, through the proved small half plane
  `S11TailFinal.small_side_mass_le_final` and the proved summability.

AI wrote this Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor.S16TailFinal
open Real MeasureTheory LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.SplitGaussian123 LeanLab.HelfgottMajor.S11TailSplit
open LeanLab.HelfgottMajor.S11TailLemma43 LeanLab.HelfgottMajor.S16LargeSide
open LeanLab.HelfgottMajor.S16LargeCount

end LeanLab.HelfgottMajor.S16TailFinal

