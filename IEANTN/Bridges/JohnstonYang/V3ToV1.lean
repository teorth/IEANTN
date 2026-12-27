/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.JohnstonYang.v1.Conclusions
import IEANTN.Nodes.JohnstonYang.v3.Conclusions

/-!
# Bridge: `JohnstonYang.v3.corollary_1_2` → `JohnstonYang.v1.corollary_1_2`

The two are the same proposition; `JohnstonYang.v3` copies the statement and differs only in its
imports. Not designated on `JohnstonYang.v1` until `JohnstonYang.v3` has a receipt: designating it
sooner would replace a literature citation with an unverified proof.
-/

namespace IEANTN.Bridges.JohnstonYang

/-- `JohnstonYang.v3.corollary_1_2` is `JohnstonYang.v1.corollary_1_2`. -/
theorem corollary_1_2_v3_to_v1 (h : JohnstonYang.v3.corollary_1_2) :
    JohnstonYang.v1.corollary_1_2 :=
  h

end IEANTN.Bridges.JohnstonYang
