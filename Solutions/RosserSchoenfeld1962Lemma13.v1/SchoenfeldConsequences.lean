/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
module

public import RS1962Assembly.SevenEnvelope
public import RS1962Assembly.ThetaTailSolution

@[expose] public section

/-! Original Lemma 13 from the exact Schoenfeld bound and explicit node inputs.
The audited analytic argument is retained; local Mertens and partial-summation
proofs and the unrelated Theorem 5 assembly have been removed. -/
namespace RS1962SchoenfeldConsequences
open Real
open RosserSchoenfeld1962Theorem5.v1 (primeReciprocalSum)
open RosserSchoenfeld1962MertensConstant.v1 (seriesConstant)
open RosserSchoenfeld1962PartialSummation.v1
open RS1962ThetaTail

def SchoenfeldPsiBound : Prop :=
  ∀ x : ℝ, 73.2 ≤ x →
    |Chebyshev.psi x - x| < Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi)

theorem theta_bound_of_psi (hpsi : SchoenfeldPsiBound) :
    thetaLogSqBound (6 / 7) (exp 18) := by
  intro x hx
  have he := quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 18 by norm_num)
  have hp := hpsi x
    (by norm_num at he; linarith)
  exact (RS1962SevenEnvelope.theta_envelope_of_psi hx hp).le

theorem lemma13_tail_of_psi
    (hidentity : equation_4_20_from_mertens_limit)
    (hlimit : RosserSchoenfeld1962MertensLimit.v1.reciprocal_limit)
    (hpsi : SchoenfeldPsiBound)
    {x : ℝ} (hx : exp 18 ≤ x) :
    |primeReciprocalSum x - log (log x) - seriesConstant| <
      log (1 + 1 / (2 * log x ^ 2)) - 1.02 / ((x - 1) * log x) := by
  have hA : 1 < exp (18 : ℝ) := one_lt_exp_iff.mpr (by norm_num)
  exact (RS1962ThetaTail.reciprocal_error hidentity
    hlimit hA (theta_bound_of_psi hpsi) hx).trans_lt
      (RS1962SevenEnvelope.tail_lt_original_radius hx)

/-- Complete original domain; the exact Schoenfeld psi bound remains a premise. -/
theorem lemma13_of_psi
    (hidentity : equation_4_20_from_mertens_limit)
    (hlimit : RosserSchoenfeld1962MertensLimit.v1.reciprocal_limit)
    (hpsi : SchoenfeldPsiBound)
    {x : ℝ} (hx : (10 : ℝ) ^ 8 ≤ x) :
    |primeReciprocalSum x - log (log x) - seriesConstant| <
      log (1 + 1 / (2 * log x ^ 2)) - 1.02 / ((x - 1) * log x) :=
  lemma13_tail_of_psi hidentity hlimit hpsi
    (RS1962SevenEnvelope.exp_eighteen_lt_hundred_million.le.trans hx)

theorem original_lemma13_of_psi
    (hidentity : equation_4_20_from_mertens_limit)
    (hlimit : RosserSchoenfeld1962MertensLimit.v1.reciprocal_limit)
    (hpsi : SchoenfeldPsiBound) :
    RosserSchoenfeld1962Theorem5.v1.lemma13 seriesConstant :=
  fun _ hx => lemma13_of_psi hidentity hlimit hpsi hx

end RS1962SchoenfeldConsequences
