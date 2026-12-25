/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Shultsev
-/
import IEANTN.Nodes.Schoenfeld1976.v1.Conclusions
import IEANTN.Nodes.Schoenfeld1976.v2.Conclusions
import IEANTN.Nodes.Schoenfeld1976PsiLog.v1.Conclusions
import IEANTN.Nodes.Schoenfeld1976Theorem11.v1.Conclusions

/-!
# Bridges: verified `Schoenfeld1976` pipeline nodes to `Schoenfeld1976.v1`

Seven of the eight conclusions of `Schoenfeld1976.v1` — Theorem 11 displays `(7.2)`, `(7.3)` and
the corrigendum-corrected `(7.4)`, together with Theorem 7* displays `(5.5a*)`, `(5.5b*)`,
`(5.6a*)` and `(5.6b*)` — have verbatim counterparts with `lean-comparator` receipts (run
`50516293746`) across `Schoenfeld1976Theorem11.v1`, `Schoenfeld1976PsiLog.v1`, and
`Schoenfeld1976.v2`. In each case the canonical statement coincides definitionally with
`Schoenfeld1976.v1`, so the bridge is the identity.
-/

namespace IEANTN.Bridges.Schoenfeld1976

/-- `Schoenfeld1976Theorem11.v1.psi_theorem_11` implies `Schoenfeld1976.v1.psi_theorem_11`. -/
theorem psi_theorem_11_of_pipeline (h : Schoenfeld1976Theorem11.v1.psi_theorem_11) :
    Schoenfeld1976.v1.psi_theorem_11 :=
  h

/-- `Schoenfeld1976Theorem11.v1.theta_theorem_11` implies `Schoenfeld1976.v1.theta_theorem_11`. -/
theorem theta_theorem_11_of_pipeline (h : Schoenfeld1976Theorem11.v1.theta_theorem_11) :
    Schoenfeld1976.v1.theta_theorem_11 :=
  h

/-- `Schoenfeld1976Theorem11.v1.psi_upper_theorem_11` implies
`Schoenfeld1976.v1.psi_upper_theorem_11`. -/
theorem psi_upper_theorem_11_of_pipeline (h : Schoenfeld1976Theorem11.v1.psi_upper_theorem_11) :
    Schoenfeld1976.v1.psi_upper_theorem_11 :=
  h

/-- `Schoenfeld1976PsiLog.v1.psi_log_5_5a` implies `Schoenfeld1976.v1.psi_log_5_5a`. -/
theorem psi_log_5_5a_of_pipeline (h : Schoenfeld1976PsiLog.v1.psi_log_5_5a) :
    Schoenfeld1976.v1.psi_log_5_5a :=
  h

/-- `Schoenfeld1976PsiLog.v1.psi_log_lower_5_5b` implies `Schoenfeld1976.v1.psi_log_lower_5_5b`. -/
theorem psi_log_lower_5_5b_of_pipeline (h : Schoenfeld1976PsiLog.v1.psi_log_lower_5_5b) :
    Schoenfeld1976.v1.psi_log_lower_5_5b :=
  h

/-- `Schoenfeld1976.v2.theta_log_upper_5_6a` implies `Schoenfeld1976.v1.theta_log_upper_5_6a`. -/
theorem theta_log_upper_5_6a_of_v2 (h : Schoenfeld1976.v2.theta_log_upper_5_6a) :
    Schoenfeld1976.v1.theta_log_upper_5_6a :=
  h

/-- `Schoenfeld1976.v2.psi_theta_log_5_6b` implies `Schoenfeld1976.v1.psi_theta_log_5_6b`. -/
theorem psi_theta_log_5_6b_of_v2 (h : Schoenfeld1976.v2.psi_theta_log_5_6b) :
    Schoenfeld1976.v1.psi_theta_log_5_6b :=
  h

end IEANTN.Bridges.Schoenfeld1976
