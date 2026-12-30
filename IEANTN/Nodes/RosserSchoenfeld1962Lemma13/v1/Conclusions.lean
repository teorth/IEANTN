/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import IEANTN.Nodes.RosserSchoenfeld1962Theorem5.v1.Conclusions
import IEANTN.Nodes.RosserSchoenfeld1962MertensConstant.v1.Conclusions

/-!
# Rosser–Schoenfeld (1962), Lemma 13

This node states the original inequality (8.9), p. 86, at the series constant
defined in (2.7). Its pipeline solution assumes RH through a node import; RH
is not part of this conclusion. The inclusive sum, domain `x ≥ 10^8`, strict
inequality and negative correction term are inherited without alteration.
-/

namespace RosserSchoenfeld1962Lemma13.v1

/-- Original Lemma 13 at the established Meissel–Mertens series constant. -/
def lemma13 : Prop :=
  RosserSchoenfeld1962Theorem5.v1.lemma13
    RosserSchoenfeld1962MertensConstant.v1.seriesConstant

end RosserSchoenfeld1962Lemma13.v1
