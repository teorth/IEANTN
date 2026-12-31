/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import BrownBound
import BrownSine
import BrownFourier
import BrownIdentity
import BrownIntegral

/-! # Brown's aliasing theorem

The sampling kernel is a symmetric Fourier sum. In the open band it converges to the original
exponential by Riemann-Lebesgue. Periodicity determines the limit off the band except on a null set.
Pairing opposite frequencies gives a uniform majorant, so `F ∈ L¹` suffices for the limit passage.
-/

open Brown1967.Sampling

theorem Brown1967.v1.challenge_theorem_1 : Brown1967.v1.theorem_1 :=
  brown_of_kernel (kernel_bound sine_bound) (kernel_ae (kernel_interior kernel_identity))
