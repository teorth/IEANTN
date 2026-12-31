/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Johnston.v4.Conclusions

/-! # Spare bridges from the Chirre and Helfgott proof of Theorem 3.2 -/

namespace IEANTN.Bridges.Johnston

theorem theorem_3_2_psi_v4_to_v1 (h : Johnston.v4.theorem_3_2_psi) :
    Johnston.v1.theorem_3_2_psi := h

theorem theorem_3_2_theta_v4_to_v1 (h : Johnston.v4.theorem_3_2_theta) :
    Johnston.v1.theorem_3_2_theta := h

theorem theorem_3_2_li_minus_pi_v4_to_v1 (h : Johnston.v4.theorem_3_2_li_minus_pi) :
    Johnston.v1.theorem_3_2_li_minus_pi := h

end IEANTN.Bridges.Johnston
