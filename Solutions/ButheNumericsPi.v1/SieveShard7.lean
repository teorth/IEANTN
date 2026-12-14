/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import Sieve

/-!
# Kernel-checked small-range shard 7: `[75000, 87500]`
-/

namespace ButheNumericsPiSol

def shard7Knots : List ℕ :=
  [75228, 75464, 75690, 75949, 76186, 76423, 76648, 76852, 77066, 77258, 77439, 77642, 77902,
   78184, 78445, 78671, 78897, 79135, 79305, 79497, 79701, 79939, 80165, 80369, 80618, 80811,
   81072, 81367, 81662, 81934, 82218, 82536, 82865, 83195, 83457, 83775, 84059, 84310, 84560,
   84867, 85129, 85391, 85642, 85904, 86155, 86360, 86622, 86885, 87113, 87319, 87500]

theorem shard7_check :
    checkSteps 75000 7393 746706656738 74324848 shard7Knots =
      some (87500, 8492, 870934140915, 85382788) := by
  decide +kernel

end ButheNumericsPiSol
