/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Buthe2016Repair.v1.Conclusions

/-! The repair changes the evidence for v2, not its statement. -/

theorem IEANTN.Bridges.Buthe2016.threshold (h : Buthe2016Repair.v1.repaired) :
    Buthe2016.v2.theorem_2_li_minus_riemann_pi := h
