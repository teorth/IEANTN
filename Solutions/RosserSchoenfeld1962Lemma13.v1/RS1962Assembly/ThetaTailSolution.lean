/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
module

public import RS1962Assembly.TailAnalysis
public import IEANTN.Nodes.RosserSchoenfeld1962MertensLimit.v1.Conclusions

@[expose] public section

open Real MeasureTheory Filter
open scoped Topology
open RosserSchoenfeld1962Theorem5.v1 (primeReciprocalSum)
open RosserSchoenfeld1962MertensConstant.v1 (seriesConstant)
open RosserSchoenfeld1962PartialSummation.v1

namespace RS1962ThetaTail

/-- The elementary theta envelope used only inside this solution. -/
def thetaLogSqBound (a A : ℝ) : Prop :=
  ∀ t : ℝ, A ≤ t → |Chebyshev.theta t - t| ≤ a * t / Real.log t ^ 2

lemma reciprocal_error (hidentity : equation_4_20_from_mertens_limit)
    (hlimit : RosserSchoenfeld1962MertensLimit.v1.reciprocal_limit)
    {A a x : ℝ} (hA : 1 < A) (hb : thetaLogSqBound a A) (hx : A ≤ x) :
    |primeReciprocalSum x - log (log x) - seriesConstant| ≤
      a / (2 * log x ^ 2) + 4 * a / (3 * log x ^ 3) := by
  have hx1 : 1 < x := hA.trans_le hx
  have hx0 : 0 < x := by linarith
  have hl : 0 < log x := log_pos hx1
  have heq := hidentity seriesConstant (errorKernel_integrable hA hb) hlimit x hx1
  have hboundary : |(Chebyshev.theta x - x) / (x * log x)| ≤ a / log x ^ 3 := by
    rw [abs_div, abs_of_pos (mul_pos hx0 hl)]
    calc
      _ ≤ (a * x / log x ^ 2) / (x * log x) :=
        div_le_div_of_nonneg_right (hb x hx) (mul_pos hx0 hl).le
      _ = a / log x ^ 3 := by field_simp
  calc
    _ = |(Chebyshev.theta x - x) / (x * log x) -
        ∫ t in Set.Ioi x, thetaErrorKernel t| := by rw [heq]; congr 1; ring
    _ ≤ |(Chebyshev.theta x - x) / (x * log x)| +
        |∫ t in Set.Ioi x, thetaErrorKernel t| := abs_sub _ _
    _ ≤ a / log x ^ 3 + (a / (2 * log x ^ 2) + a / (3 * log x ^ 3)) :=
      add_le_add hboundary (errorKernel_integral_bound hA hx hb)
    _ = _ := by ring

end RS1962ThetaTail
