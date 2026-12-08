/-
P0059, Kadiri and Lumley 2014, arXiv 1407.7902v1, pages 8 and 9 Lemma 2.6, displays 2.50 to 2.58,
and Table 2 on page 13. SPLIT of the HARD leaf endpoint_low_height_envelope_high_S10 of
SPLIT_table_endpoint_budget_high_env.lean into the three pieces of Lemma 2.6, ROUTE BURST S1
burst-20261127, unit S1-05 p10, the high row sibling of SPLIT_envelope_low_pieces.lean: Sigma0 over the ordinates up to T0 = 1132491, Sigma1 from T0 to
the printed T1 of the row, and Sigma2 from T1 to H = 3.061e10, bounded by B0, B1 and B2 times
X^(-1/2). The budgets are the falsifier values B0, B1, B2 at point iii of
notes/burst-20261115/scripts/actualzeros_rows/row_16.json to row_19.json, divided by sqrt X and
rounded up at the sixth decimal; their sum is below highRowEnvelopeBudgetS10 on every row.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.SPLIT_envelope_low_pieces

namespace LeanLab.KadiriLumley2014.Task92
open Real Set MeasureTheory Finset
open Task64

/-- Budget for Sigma0 of Lemma 2.6, B0 = S02 of display 2.51 times X^(-1/2) at the row endpoint,
rows 58, 59, 60 and 150 of Table 2 on page 13; data only, uncertified falsifier values. -/
noncomputable def envelopeB0HighBudgetS1k : ℕ → ℝ
  | 58 => 0.000002 | 59 => 0.000001 | 60 => 0.000001 | 150 => 0.000001
  | _ => 0

/-- Budget for Sigma1 of Lemma 2.6, B1 = S12 of display 2.54 times X^(-1/2) at the row endpoint,
rows 58, 59, 60 and 150 of Table 2 on page 13; data only, uncertified falsifier values. -/
noncomputable def envelopeB1HighBudgetS1k : ℕ → ℝ
  | 58 => 0.034692 | 59 => 0.021046 | 60 => 0.012768 | 150 => 0.000001
  | _ => 0

/-- Budget for Sigma2 of Lemma 2.6, B2 of display 2.58 times X^(-1/2) at the row endpoint,
rows 58, 59, 60 and 150 of Table 2 on page 13; data only, uncertified falsifier values. -/
noncomputable def envelopeB2HighBudgetS1k : ℕ → ℝ
  | 58 => 0.000597 | 59 => 0.000362 | 60 => 0.000220 | 150 => 0.000001
  | _ => 0

/-- The three budgets add up to at most the envelope budget on every row. -/
theorem envelope_pieces_sum_high_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hhigh : 58 ≤ r.logIndex) :
    envelopeB0HighBudgetS1k r.logIndex + envelopeB1HighBudgetS1k r.logIndex +
      envelopeB2HighBudgetS1k r.logIndex ≤ highRowEnvelopeBudgetS10 r.logIndex := by
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hhigh <;> try omega
  all_goals
    simp only [envelopeB0HighBudgetS1k, envelopeB1HighBudgetS1k, envelopeB2HighBudgetS1k,
      highRowEnvelopeBudgetS10]
    norm_num

#print axioms envelope_pieces_sum_high_S1k

end LeanLab.KadiriLumley2014.Task92
