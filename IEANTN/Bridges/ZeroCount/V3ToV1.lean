/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.ZeroCount.v1.Conclusions
import IEANTN.Nodes.ZeroCount.v3.Conclusions

/-! # Bridge from the global bound in `ZeroCount.v3` to `ZeroCount.v1` -/

namespace IEANTN.Bridges.ZeroCount

/-- Both versions use the count on `(0, t]`, including a zero at `t`. -/
theorem rvm_error_bound_of_v3 (h : ZeroCount.v3.rvm_error_bound) :
    ZeroCount.v1.rvm_error_bound :=
  h

end IEANTN.Bridges.ZeroCount
