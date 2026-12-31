/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import Window

/-! # Sieve segments, written by generate.py -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace ThetaEndpoints.Certificates

open ThetaSieve

private theorem c192 : segB true 200294381 443956 3694508124432013170269255088
    [(32, 128, 108), (16, 64, 1), (16, 32, 1), (8, 4, 1), (8, 2, 1), (4, 1, 1)]
    201182293 3710860428396321903418737694 = true := by
  decide +kernel

theorem s192 (h0 : At 200294381 3694508124432013170269255088) :
    At 201182293 3710860428396321903418737694 ∧ Ends 200294381 201182293 :=
  have h := segB_sound c192 h0
  ⟨h.1, h.2 rfl⟩

end ThetaEndpoints.Certificates
