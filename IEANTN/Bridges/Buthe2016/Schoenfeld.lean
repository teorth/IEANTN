/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Buthe2016.v4.Conclusions

/-! # The ψ and θ bounds in Theorem 2, with v1's `withinRange` -/

namespace IEANTN.Bridges.Buthe2016

/-- Both versions use the same height condition and lower endpoint. -/
theorem theorem_2_psi_of_v4 (h : Buthe2016.v4.theorem_2_psi) :
    Buthe2016.v1.theorem_2_psi := h

/-- Both versions use the same height condition and lower endpoint. -/
theorem theorem_2_theta_of_v4 (h : Buthe2016.v4.theorem_2_theta) :
    Buthe2016.v1.theorem_2_theta := h

end IEANTN.Bridges.Buthe2016
