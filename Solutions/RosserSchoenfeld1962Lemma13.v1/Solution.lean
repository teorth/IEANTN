/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import IEANTN.Nodes.RosserSchoenfeld1962Lemma13.v1.Conclusions
import IEANTN.Nodes.Alpoge2026RH.v1.Conclusions
import IEANTN.Nodes.RosserSchoenfeld1962MertensLimit.v1.Conclusions
import IEANTN.Nodes.RosserSchoenfeld1962PartialSummation.v1.Conclusions
import SchoenfeldForward
import SchoenfeldConsequences

namespace RosserSchoenfeld1962Lemma13.v1

theorem challenge_lemma13
    (alpoge2026rh_v1_riemann_hypothesis : Alpoge2026RH.v1.riemann_hypothesis)
    (rosserschoenfeld1962mertenslimit_v1_reciprocal_limit :
      RosserSchoenfeld1962MertensLimit.v1.reciprocal_limit)
    (rosserschoenfeld1962partialsummation_v1_equation_4_20_from_mertens_limit :
      RosserSchoenfeld1962PartialSummation.v1.equation_4_20_from_mertens_limit) :
    RosserSchoenfeld1962Lemma13.v1.lemma13 := by
  exact RS1962SchoenfeldConsequences.original_lemma13_of_psi
    rosserschoenfeld1962partialsummation_v1_equation_4_20_from_mertens_limit
    rosserschoenfeld1962mertenslimit_v1_reciprocal_limit
    (RS1962SchoenfeldPort.strictBound_of_RH alpoge2026rh_v1_riemann_hypothesis)

end RosserSchoenfeld1962Lemma13.v1
