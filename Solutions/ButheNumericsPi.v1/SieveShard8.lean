/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import Sieve

/-!
# Kernel-checked small-range shard 8: `[87500, 100000]`
-/

namespace ButheNumericsPiSol

def shard8Knots : List ℕ :=
  [87695, 87969, 88243, 88461, 88610, 88747, 88873, 89044, 89204, 89375, 89536, 89741, 89936,
   90153, 90416, 90702, 90966, 91195, 91447, 91699, 91917, 92112, 92319, 92537, 92789, 93098,
   93420, 93764, 94074, 94385, 94684, 94994, 95304, 95672, 96052, 96455, 96823, 97215, 97583,
   97952, 98275, 98541, 98829, 99094, 99417, 99752, 100000]

theorem shard8_check :
    checkSteps 87500 8492 870934140915 85382788 shard8Knots =
      some (100000, 9592, 996853960917, 96302216) := by
  decide +kernel

end ButheNumericsPiSol
