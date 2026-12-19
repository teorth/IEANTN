/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import Sieve

/-!
# Kernel-checked small-range shard 6: `[62500, 75000]`
-/

namespace ButheNumericsPiSol

def shard6Knots : List ℕ :=
  [62728, 62950, 63161, 63360, 63538, 63760, 64037, 64315, 64549, 64716, 64905, 65072, 65239,
   65428, 65617, 65828, 66051, 66285, 66464, 66642, 66820, 66988, 67177, 67367, 67557, 67791,
   68048, 68304, 68528, 68729, 68919, 69132, 69300, 69468, 69647, 69759, 69849, 69960, 70061,
   70162, 70274, 70419, 70543, 70688, 70845, 70957, 71114, 71260, 71417, 71630, 71832, 72023,
   72258, 72516, 72752, 73000, 73258, 73461, 73663, 73877, 74090, 74271, 74473, 74698, 74890,
   75000]

theorem shard6_check :
    checkSteps 62500 6275 622195024256 63100560 shard6Knots =
      some (75000, 7393, 746706656738, 74324848) := by
  decide +kernel

end ButheNumericsPiSol
