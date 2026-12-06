/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import HeadBound
import IEANTN.Nodes.ZetaLowReciprocal.v1.Conclusions

theorem ZetaLowReciprocal.v1.challenge_reciprocal_sum_lt
    (zetazerolocations_v1_located_0_1000 : ZetaZeroLocations.v1.located_0_1000)
    (zetazerolocations_v1_unique_0_1000 : ZetaZeroLocations.v1.unique_0_1000) :
    ZetaLowReciprocal.v1.reciprocal_sum_lt :=
  LowZeroReciprocal.weighted_sum zetazerolocations_v1_located_0_1000
    zetazerolocations_v1_unique_0_1000
