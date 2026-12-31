/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import IEANTN.Nodes.Dusart2010Numerics.v1.Conclusions
import Certificates

/-!
# Solution: `Dusart2010Numerics.v1`

Sieve every odd number from 3 to 201182292 in the kernel, carrying a lower bound for `θ`, and
check the inequality window by window above 122568683. `Sieve` is the sieve with its interval
logarithms, `Window` the window sums and the check, `Certificates` the segments.
-/

theorem Dusart2010Numerics.v1.challenge_endpoints : Dusart2010Numerics.v1.endpoints := by
  intro p hp h1 h2
  have h3 : p ≠ 122568684 := by
    rintro rfl
    exact absurd (hp.eq_one_or_self_of_dvd 2 (by norm_num)) (by norm_num)
  exact ThetaEndpoints.ends p hp (by omega) (by omega)
