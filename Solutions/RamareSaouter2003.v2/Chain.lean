/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import Ladder

/-!
# The sixteen runs of `Ladder.lean`, joined
-/

namespace RamareSaouter2003Sol

/-- Every number from `10726905041` to `10821009889` has a prime at or below it by less than
`378`. -/
theorem good_ladder : Good 10726905041 10821009889 := by
  have h0 : Good 10726905041 10732784527 := climb_0.good prime_start (by decide)
  have h1 : Good 10726905041 10738662719 := h0.trans (climb_1.good h0.1 (by decide))
  have h2 : Good 10726905041 10744547459 := h1.trans (climb_2.good h1.1 (by decide))
  have h3 : Good 10726905041 10750429397 := h2.trans (climb_3.good h2.1 (by decide))
  have h4 : Good 10726905041 10756311661 := h3.trans (climb_4.good h3.1 (by decide))
  have h5 : Good 10726905041 10762190513 := h4.trans (climb_5.good h4.1 (by decide))
  have h6 : Good 10726905041 10768072283 := h5.trans (climb_6.good h5.1 (by decide))
  have h7 : Good 10726905041 10773957109 := h6.trans (climb_7.good h6.1 (by decide))
  have h8 : Good 10726905041 10779837611 := h7.trans (climb_8.good h7.1 (by decide))
  have h9 : Good 10726905041 10785719647 := h8.trans (climb_9.good h8.1 (by decide))
  have h10 : Good 10726905041 10791602779 := h9.trans (climb_10.good h9.1 (by decide))
  have h11 : Good 10726905041 10797484979 := h10.trans (climb_11.good h10.1 (by decide))
  have h12 : Good 10726905041 10803364447 := h11.trans (climb_12.good h11.1 (by decide))
  have h13 : Good 10726905041 10809244781 := h12.trans (climb_13.good h12.1 (by decide))
  have h14 : Good 10726905041 10815127051 := h13.trans (climb_14.good h13.1 (by decide))
  have h15 : Good 10726905041 10821009889 := h14.trans (climb_15.good h14.1 (by decide))
  exact h15

end RamareSaouter2003Sol
