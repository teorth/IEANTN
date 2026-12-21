/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import IEANTN.Nodes.RamareSaouter2003.v1.Conclusions
import IEANTN.Nodes.RamareSaouter2003.v2.Conclusions

/-!
# Bridge: `RamareSaouter2003.v2.prime_in_short_interval` gives the v1 conclusion

The two conclusions are definitionally equal.
-/

namespace RamareSaouter2003

theorem prime_in_short_interval_v2_to_v1 (h : RamareSaouter2003.v2.prime_in_short_interval) :
    RamareSaouter2003.v1.prime_in_short_interval :=
  h

end RamareSaouter2003
