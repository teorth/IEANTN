/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Johnston.v3.Conclusions

/-!
# Theorem 4.1, from Johnston.v3 to Johnston.v1

Only the hypotheses of the challenges differ. All four bridges are spare.
-/

namespace IEANTN.Bridges.Johnston

theorem theorem_4_1_psi_v3_to_v1 (h : Johnston.v3.theorem_4_1_psi) :
    Johnston.v1.theorem_4_1_psi := h

theorem theorem_4_1_theta_v3_to_v1 (h : Johnston.v3.theorem_4_1_theta) :
    Johnston.v1.theorem_4_1_theta := h

theorem theorem_4_1_li_minus_riemann_pi_v3_to_v1 (h : Johnston.v3.theorem_4_1_li_minus_riemann_pi) :
    Johnston.v1.theorem_4_1_li_minus_riemann_pi := h

theorem theorem_4_1_li_minus_pi_v3_to_v1 (h : Johnston.v3.theorem_4_1_li_minus_pi) :
    Johnston.v1.theorem_4_1_li_minus_pi := h

end IEANTN.Bridges.Johnston
