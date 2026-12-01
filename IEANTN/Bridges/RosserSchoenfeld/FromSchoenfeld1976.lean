/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Sneiderman
-/
import IEANTN.Nodes.RosserSchoenfeld.v2.Conclusions
import IEANTN.Nodes.Schoenfeld1976Numerics.v1.Conclusions

/-!
# Schoenfeld's 1976 bound implies the 1975 bound at `b = 23`
-/

namespace IEANTN.Bridges.RosserSchoenfeld

/-- At the same finite RH height and threshold, Schoenfeld lowers the coefficient
from `0.00020211` to `0.00020171`. -/
theorem psi_error_b23_of_schoenfeld1976 (h : Schoenfeld1976Numerics.v1.psi_error_b23) :
    RosserSchoenfeld.v2.psi_error_b23 := by
  intro hRH x hx
  have hx_nonneg : 0 ≤ x := (Real.exp_pos 23).le.trans hx
  exact (h hRH x hx).trans_le (mul_le_mul_of_nonneg_right (by norm_num) hx_nonneg)

end IEANTN.Bridges.RosserSchoenfeld
