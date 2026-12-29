/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Schoenfeld1976.v1.Conclusions
import IEANTN.Nodes.Schoenfeld1976.v3.Conclusions

/-! # The logarithmic theta bound in Theorem 7*, from the v3 pipeline -/

namespace IEANTN.Bridges.Schoenfeld1976

/-- Equation (5.6*) has the same RH premise and range in both versions. -/
theorem theta_log_5_6_of_v3 (h : Schoenfeld1976.v3.theta_log_5_6) :
    Schoenfeld1976.v1.theta_log_5_6 :=
  h

end IEANTN.Bridges.Schoenfeld1976
