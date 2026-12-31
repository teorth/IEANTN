/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.JohnstonYang.v1.Conclusions
import IEANTN.Nodes.JohnstonYangNumerics.v1.Conclusions

/-!
# Bridge: Johnston and Yang's Table 1, numerical column

`JohnstonYangNumerics.v1` derives this column from `theorem_1_1_table_classical` alone.
The statements share the table and agree definitionally.
-/

namespace IEANTN.Bridges.JohnstonYang

/-- Transfer all fifteen numerical bounds without changing their thresholds. -/
theorem table_numerical_from_classical
    (h : JohnstonYangNumerics.v1.theorem_1_1_table_numerical) :
    JohnstonYang.v1.theorem_1_1_table_numerical := h

end IEANTN.Bridges.JohnstonYang
