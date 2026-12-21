/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import Cert

/-!
# The chain from `10 726 905 041` to `10 821 009 889`

Sixteen runs of `2 ^ 14` steps, `262 144` primes in all. No step is longer than `378`. Each run is
one kernel evaluation of about ten seconds. `Chain.lean` joins them.
-/

namespace RamareSaouter2003Sol

theorem climb_0 : Step 10726905041 10732784527 := ⟨by decide +kernel⟩

theorem climb_1 : Step 10732784527 10738662719 := ⟨by decide +kernel⟩

theorem climb_2 : Step 10738662719 10744547459 := ⟨by decide +kernel⟩

theorem climb_3 : Step 10744547459 10750429397 := ⟨by decide +kernel⟩

theorem climb_4 : Step 10750429397 10756311661 := ⟨by decide +kernel⟩

theorem climb_5 : Step 10756311661 10762190513 := ⟨by decide +kernel⟩

theorem climb_6 : Step 10762190513 10768072283 := ⟨by decide +kernel⟩

theorem climb_7 : Step 10768072283 10773957109 := ⟨by decide +kernel⟩

theorem climb_8 : Step 10773957109 10779837611 := ⟨by decide +kernel⟩

theorem climb_9 : Step 10779837611 10785719647 := ⟨by decide +kernel⟩

theorem climb_10 : Step 10785719647 10791602779 := ⟨by decide +kernel⟩

theorem climb_11 : Step 10791602779 10797484979 := ⟨by decide +kernel⟩

theorem climb_12 : Step 10797484979 10803364447 := ⟨by decide +kernel⟩

theorem climb_13 : Step 10803364447 10809244781 := ⟨by decide +kernel⟩

theorem climb_14 : Step 10809244781 10815127051 := ⟨by decide +kernel⟩

theorem climb_15 : Step 10815127051 10821009889 := ⟨by decide +kernel⟩

end RamareSaouter2003Sol
