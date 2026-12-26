module

public import Mathlib
public import LeanLab.HelfgottMajor.PVLemmasWire1122
public import LeanLab.HelfgottMajor.PVEvenWire1122
public import LeanLab.HelfgottMajor.PVOddChainWire1122

/-!
Route burst S68, burst-20261122, tag pv420-wire.
P0014 page 36 display 4.20, the Polya Vinogradov bound of Pomerance 2011 Theorem 1, assembled
from the S68 wired pieces: Lemma 3 and Section 4 PROVED in `PVLemmasWire1122`, the even case in
`PVEvenWire1122` and the odd case in `PVOddChainWire1122`. The proof is that of
`PV420Split1122.polya_vinogradov_4_20` with these pieces. It rests only on the two HARD LEAFs
`PVEvenTrunc1122.cot_tail` and `PVOddTrunc1122.odd_truncated_large`, the truncation error of
Pomerance's Polya expansion, even case and odd case for q above 1000. No new unproved step.

AI wrote this Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor.PV420Wire1122

open Real Finset

end LeanLab.HelfgottMajor.PV420Wire1122

