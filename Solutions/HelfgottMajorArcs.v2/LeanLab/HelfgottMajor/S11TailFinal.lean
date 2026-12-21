module

public import LeanLab.HelfgottMajor.S11TailWire
public import LeanLab.HelfgottMajor.S11TailSmallProofs

/-!
S11 final wiring of the tail unit, on a branch that joins claude/HelfgottMajor-S11-tail-split-p3
and claude/HelfgottMajor-S11-tail-layer-p3. P0014 Lemma 4.5, page 41, displays 4.33 to 4.35.
The small half plane of the tail uses `S11TailWire.small_side_pointwise_high`, display 3.3 at
height at least 100, PROVED, and `S11TailSmallProofs.lemma_4_3_small_env_proved`, Lemma 4.3 for
the majorant of display 3.3, PROVED from ZeroCount1623.book_zero_count. So the sealed
`SplitGaussian123.tail_mass_of_corollary` follows from the single HARD LEAF
`S11TailSplit.large_side_mass_le` and the cited count. No new unproved step.

AI wrote this Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor.S11TailFinal
open Real LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.SplitGaussian123 LeanLab.HelfgottMajor.S11TailSplit

end LeanLab.HelfgottMajor.S11TailFinal

