/-
P0059 Kadiri and Lumley 2014, arXiv 1407.7902v1, page 9 Theorem 2.7 display 2.64 and
page 13 Table 2, the row with log x0 = 59, m = 61, delta = 4.589e-9, T1 = 20 499 925 573,
sigma0 = 0.93, a = 0.4522 and Delta = 1 946 282 821.
Display 2.64 at this row with the paper's printed a interval and the TRUE zero sum, that is the
hE hypothesis of PalomarEntry.row_of_inputs at row 59, and the row conclusion KLRow from it.
The analytic work is EndpointPhase772.table_endpoint_budget_of_rosser_height and
table_endpoint_budget_of_published_verifications, CODEX task772, 2026-12-02, which prove the
endpoint budget on every Table 2 row from a verified height of 3e12 and the Rosser count.
This file specializes them to row 59 and wires the result into row_of_inputs.
No unproved step, no new axiom.
Numerics, lean 20261205T1625Z unit c, mpmath, not a proof: at row 59 the true margin of
display 2.64 divided by its right side factor is about 0.0421 at a = 0.4523 under RH to 3e12.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KadiriLumley2014.EndpointPhase772
import LeanLab.KadiriLumley2014.PalomarEntry

namespace LeanLab.KadiriLumley2014.Row59Budget

open Real Set MeasureTheory
open LeanLab.KadiriLumley2014.Task64 LeanLab.KadiriLumley2014.Task92
open LeanLab.KadiriLumley2014.Task259 LeanLab.KadiriLumley2014.Task399

/-- Page 13 Table 2, the printed row with log x0 = 59, in the PrintedRow encoding of
TableArithmetic: delta in units of 10^-12, sigma0 in hundredths, a in ten thousandths. -/
abbrev row59 : PrintedRow := ⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩

/-- The row is one of the twenty printed rows. -/
theorem row59_mem : row59 ∈ tableTwo := by
  decide +kernel

/-- Named input, cited, not proved. D. J. Platt and T. S. Trudgian, The Riemann hypothesis
is true up to 3 * 10^12, Bull. London Math. Soc. 53 2021, 792 to 797, Theorem 1: every zero
of zeta with real part in the critical strip and ordinate between 0 and 3 000 175 332 800 has
real part 1/2. Stated with the lab's VerifiedHeight of ZeroInputs259. No copy of the article
is in copies/ or papers/ as of 2026-12-05, so the page and the exact height were not re-read
in this run; the height matches EndpointPhase772.table_endpoint_budget_of_published_verifications. -/
def PlattTrudgianHeight : Prop :=
  VerifiedHeight 3000175332800

/-- Named input, cited, not proved. J. B. Rosser, Explicit bounds for some functions of prime
numbers, Amer. J. Math. 63 1941, 211 to 232, Theorem 19, as quoted by P0059 page 6 Theorem
2.4 part d, display 2.32, and page 11 Theorem 3.2 part d: for T at least 2, the number N of T of
zeros with ordinate in 0 to T, counted with multiplicity, differs from
T/2pi log T/2pi - T/2pi + 7/8 by at most 0.137 log T + 0.443 log log T + 1.588. Here N of T is the inclusive count of ordinates in the
half open interval from 0 to T, as in RosserCountTransfer772.rosserCountBound_of_inclusive. No copy of Rosser 1941 is
in copies/ as of 2026-12-05; the constants were checked against P0059 page 11. -/
def RosserTheorem19 : Prop :=
  ∀ T : ℝ, 2 ≤ T →
    |(∑' z : ℂ, if 0 < z.im ∧ z.im ≤ T then ((analyticOrderAt riemannZeta z).toNat : ℝ) else 0) -
      countMain T| ≤ countRemainder T

/-- Display 2.64 at Table 2 row 59 with the true zero sum, exactly the hE hypothesis of
PalomarEntry.row_of_inputs at this row. CONDITIONAL ON the lab's named inputs
VerifiedHeight 3e12 and RosserCountBound of ZeroInputs259. -/
theorem row59_endpoint_budget (hRH : VerifiedHeight 3000000000000)
    (hCount : RosserCountBound) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX row59) +
      tailCoefficient row59.deltaQ row59.uQ (rowEndpointX row59) *
          tailMass row59.m ((row59.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight row59.m t) + (row59.uQ : ℝ) / (2 * rowEndpointX row59) <
      (Real.exp row59.uQ - 1) * rowEndpointX row59 *
        (1 + (row59.deltaQ : ℝ) / 2 - zeroError row59.m row59.deltaQ row59.uQ (rowEndpointX row59)) :=
  table_endpoint_budget_of_rosser_height row59_mem hRH hCount

/-- The same budget from the two published statements in their cited form.
CONDITIONAL ON PlattTrudgianHeight and RosserTheorem19. -/
theorem row59_endpoint_budget_published (hPT : PlattTrudgianHeight) (hR : RosserTheorem19) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX row59) +
      tailCoefficient row59.deltaQ row59.uQ (rowEndpointX row59) *
          tailMass row59.m ((row59.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight row59.m t) + (row59.uQ : ℝ) / (2 * rowEndpointX row59) <
      (Real.exp row59.uQ - 1) * rowEndpointX row59 *
        (1 + (row59.deltaQ : ℝ) / 2 - zeroError row59.m row59.deltaQ row59.uQ (rowEndpointX row59)) :=
  table_endpoint_budget_of_rosser_height row59_mem
    (fun z hz h0 h1 hp ht => hPT z hz h0 h1 hp (ht.trans (by norm_num)))
    (rosserCountBound_of_inclusive (fun T hT => by
      rw [inclusiveCount_eq_tsum_zeta_order]
      exact hR T hT))

/-- P0059 Theorem 1.1 at Table 2 row 59: for every x > e^59 there is a prime in
the interval from x times 1 - 1/1946282821 to x. CONDITIONAL ON the Costa estimate,
Montgomery and Vaughan 1973 Theorem 2, VerifiedHeight 3e12 and RosserCountBound. -/
theorem row59_of_costa (hC : CostaEstimate)
    (hMV : LeanLab.RamareSaouter2003.Thm4Parts.MVBrunTitchmarsh)
    (hRH : VerifiedHeight 3000000000000) (hCount : RosserCountBound) :
    KLRow (Real.exp 59) 1946282821 := by
  convert (PalomarEntry.row_of_inputs hC hMV row59_mem (row59_endpoint_budget hRH hCount))
    using 1
  all_goals try with_reducible_and_instances rfl
  norm_num [Task64.PrintedRow.threshold]

/-- P0059 Theorem 1.1 at Table 2 row 59, with only named published inputs left:
hDus, Dusart 2010 Theorem 5.2 row eta_2 = 0.05, which gives the Costa estimate through
CostaSplit.costa_of_dusart as in PalomarEntry.corollary1_2_of_inputs;
hMV, Montgomery and Vaughan 1973 Theorem 2, the Brun Titchmarsh inequality;
hPT, Platt and Trudgian 2021 Theorem 1; hR, Rosser 1941 Theorem 19.
For every x > e^59 there is a prime p with x times 1 - 1/1946282821 < p < x. -/
theorem row59_of_inputs
    (hDus : ∀ t : ℝ, 122568683 ≤ t →
      |Chebyshev.theta t - t| < 0.05 * t / Real.log t ^ 2)
    (hMV : LeanLab.RamareSaouter2003.Thm4Parts.MVBrunTitchmarsh)
    (hPT : PlattTrudgianHeight) (hR : RosserTheorem19) :
    KLRow (Real.exp 59) 1946282821 := by
  convert (PalomarEntry.row_of_inputs (CostaSplit.costa_of_dusart hDus) hMV row59_mem
    (row59_endpoint_budget_published hPT hR)) using 1
  all_goals try with_reducible_and_instances rfl
  norm_num [Task64.PrintedRow.threshold]

end LeanLab.KadiriLumley2014.Row59Budget
