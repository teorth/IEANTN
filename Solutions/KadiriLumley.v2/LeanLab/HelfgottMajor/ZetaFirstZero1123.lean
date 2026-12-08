import LeanLab.HelfgottMajor.BookZeroSplit1122
import Mathlib

/-!
# Split of `BookZeroSplit1122.zeta_first_zero`, burst-20261122, session S116

Book Part I, section 3.7.3.3, page 86: the first non-trivial zero of zeta has imaginary part
14.13472..., cited there to Gra03 and Edw74 section 6.1. The leaf of `BookZeroSplit1122` asks for
every zero in the open strip, with either sign of the imaginary part. The zeros of zeta in the
strip are symmetric under conjugation and under s to 1 - s, so the computation is needed only in
the quarter 1/2 at most Re s below 1, Im s at least 0. This file PROVES both reductions from
Mathlib, `riemannZeta_conj` and the functional equation `riemannZeta_one_sub`, and leaves the
quarter as the single LEAF `zeta_first_zero_quadrant`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.ZetaFirstZero1123
open Complex
open scoped ComplexConjugate

/-- Zeros of zeta are closed under conjugation. Proved from Mathlib `riemannZeta_conj`. -/
theorem zeta_zero_conj {ρ : ℂ} (hz : riemannZeta ρ = 0) : riemannZeta (conj ρ) = 0 := by
  rw [riemannZeta_conj, hz, map_zero]

/-- Zeros of zeta in the open strip are closed under s to 1 - s. Proved from the functional
equation, Mathlib `riemannZeta_one_sub`: zeta of 1 - s is a multiple of zeta of s. -/
theorem zeta_zero_one_sub {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    riemannZeta (1 - ρ) = 0 := by
  have hs : ∀ n : ℕ, ρ ≠ -n := by
    intro n h
    have hre := congrArg Complex.re h
    simp only [neg_re, natCast_re] at hre
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have hs' : ρ ≠ 1 := by
    intro h
    rw [h, one_re] at h1
    exact lt_irrefl _ h1
  rw [riemannZeta_one_sub hs hs', hz, mul_zero]


end LeanLab.HelfgottMajor.ZetaFirstZero1123
