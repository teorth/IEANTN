/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcos Adriano, Terence Tao, Teddy Tennant
-/
import IEANTN.Vocabulary.ErrorTerms

/-!
# FKS without BKLNW's Table 8

The two statements of `FKS.v3`, with a different proof up to `exp 2100`.
The `b = 75` row of Büthe (2016), Table 2, suffices from `exp 75` onwards
on this interval. For `2 ≤ x ≤ exp 75` the classical bound is at least `2`.

This matters for the bridges to Platt and Trudgian (2021): the Table 8
claim imports their numerical conclusion. The two individual
rows used in `FKS.v3` are therefore enough to pull it into the dependency graph.
-/

namespace FKS.v4

open IEANTN

/-- Corollary 1.4 of Fiori, Kadiri and Swidinsky (2023). -/
def psi_bound_all_x : Prop :=
  ∀ x > (2 : ℝ), Eψ x < 9.22022 * (Real.log x) ^ ((3 : ℝ) / 2) *
    Real.exp (-0.8476836 * Real.sqrt (Real.log x))

/-- Classical form with the coefficient from the proof of Lemma 5.3 (arXiv v3). -/
def psi_classical_bound : Prop :=
  HasClassicalBound Eψ 121.096 (3 / 2) 2 5.5666305 2

end FKS.v4
