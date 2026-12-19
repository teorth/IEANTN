/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import Sieve

/-!
# Kernel-checked small-range shard 4: `[37500, 50000]`
-/

namespace ButheNumericsPiSol

def shard4Knots : List ℕ :=
  [37680, 37912, 38114, 38273, 38432, 38581, 38698, 38825, 38974, 39133, 39292, 39452, 39643,
   39803, 39963, 40133, 40314, 40474, 40591, 40730, 40826, 40933, 41061, 41189, 41327, 41466,
   41595, 41723, 41883, 42033, 42236, 42450, 42685, 42931, 43210, 43478, 43682, 43897, 44080,
   44284, 44542, 44746, 44961, 45187, 45392, 45597, 45780, 45963, 46125, 46266, 46406, 46536,
   46676, 46816, 46967, 47108, 47205, 47314, 47432, 47562, 47681, 47822, 47984, 48157, 48287,
   48407, 48515, 48634, 48764, 48883, 49046, 49198, 49350, 49502, 49675, 49849, 50000]

theorem shard4_check :
    checkSteps 37500 3968 372869647959 39967689 shard4Knots =
      some (50000, 5133, 497320219608, 51669461) := by
  decide +kernel

end ButheNumericsPiSol
