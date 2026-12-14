/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import Sieve

/-!
# Kernel-checked small-range shard 5: `[50000, 62500]`
-/

namespace ButheNumericsPiSol

def shard5Knots : List ℕ :=
  [50186, 50403, 50610, 50817, 50958, 51111, 51242, 51394, 51525, 51721, 51938, 52146, 52331,
   52538, 52692, 52855, 53008, 53194, 53390, 53576, 53730, 53915, 54101, 54287, 54430, 54605,
   54813, 55010, 55197, 55350, 55526, 55658, 55789, 55932, 56140, 56338, 56514, 56722, 56942,
   57206, 57503, 57789, 58075, 58383, 58692, 58990, 59255, 59596, 59939, 60259, 60591, 60845,
   61133, 61409, 61653, 61930, 62163, 62428, 62500]

theorem shard5_check :
    checkSteps 50000 5133 497320219608 51669461 shard5Knots =
      some (62500, 6275, 622195024256, 63100560) := by
  decide +kernel

end ButheNumericsPiSol
