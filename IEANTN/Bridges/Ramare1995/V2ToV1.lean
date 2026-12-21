/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import IEANTN.Nodes.Ramare1995.v1.Conclusions
import IEANTN.Nodes.Ramare1995.v2.Conclusions

/-!
# Bridge: `Ramare1995.v2` gives `theorem_1` and `corollary` of v1

The v1 and v2 statements are definitionally equal.
-/

namespace Ramare1995

theorem theorem_1_v2_to_v1 (h : Ramare1995.v2.theorem_1) : Ramare1995.v1.theorem_1 :=
  h

theorem corollary_v2_to_v1 (h : Ramare1995.v2.corollary) : Ramare1995.v1.corollary :=
  h

end Ramare1995
