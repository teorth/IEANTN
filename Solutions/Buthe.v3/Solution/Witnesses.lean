/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Solution.Weighted
import Solution.Witness302830
import Solution.Witness36917098
import Solution.Identity
import Solution.Ilog
import Solution.Rounding

/-! Each witness lower-bounds any admissible C as soon as the corresponding
point is in the interval. Both certificates use the same log approximation. -/

theorem Buthe.Weighted.witnesses : Buthe.Weighted.Witnesses where
  small := by
    have h := Witness302830.cert.theta_bound Witness302830.cert.theta_le Arithmetic.ilog_bound
    simp only [Witness302830.N, Nat.cast_ofNat] at h
    exact h
  large := by
    have h := Witness36917098.cert.theta_bound Witness36917098.cert.theta_le Arithmetic.ilog_bound
    simp only [Witness36917098.N, Nat.cast_ofNat] at h
    exact h
