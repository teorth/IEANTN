/-
P0059, Kadiri and Lumley 2014, arXiv 1407.7902v1, page 9 Theorem 2.7 display 2.64 and
page 13 Table 2. SPLIT of Task92.table_endpoint_budget from Decomp92.lean,
ROUTE BURST S98 burst-20261122.
The split follows the falsifier note notes/burst-20261115/KadiriLumley2014-falsifier-table2.md.
The paper envelope of Lemma 2.6 with the corrected S5 of display 2.44 does not close any
row, so the leaves follow the route that evaluates the zero sum itself below the verified
height H = 3.061e10 by input d of Theorem 3.2, and bounds the zeros above H by the
corrected B3, B41 and B42. That route is numerically positive on the sixteen rows
log 4e18 and 43 to 57, at least 0.0107 at this endpoint, and negative on rows 58, 59, 60
and 150, which hold only under RH above H, with margins 0.018 to 0.045.
So the rows are split in two leaves of different strength.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.Decomp92

namespace LeanLab.KadiriLumley2014.Task92
open Real Set MeasureTheory
open Task64

end LeanLab.KadiriLumley2014.Task92
