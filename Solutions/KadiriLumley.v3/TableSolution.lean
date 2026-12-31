/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Dusart2010.v1.Conclusions
import IEANTN.Nodes.KadiriLumley.v3.Conclusions
import IEANTN.Nodes.MontgomeryVaughan1973.v1.Conclusions
import IEANTN.Nodes.PlattTrudgian.v1.Conclusions
import IEANTN.Nodes.Rosser1941.v1.Conclusions

import Solution

/-!
# Kadiri and Lumley, Table 2

`Solution` is Steve Hubbard's `KadiriLumley.v2` and brings in the LeanLab
contributors' proofs. We reuse its conversions from the four network statements.
The first two lemmas adapt the domain estimates of `Decomp92`; the third adapts
`PalomarEntry.row_of_inputs` and `Row59Budget.row59_endpoint_budget_published`.
The argument uses neither a strict threshold nor irrationality of the threshold.
-/

namespace KadiriLumleyV3Sol
open Real Set MeasureTheory LeanLab.KadiriLumley2014
open LeanLab.KadiriLumley2014.Task64 LeanLab.KadiriLumley2014.Task92
open LeanLab.KadiriLumley2014.Task259 LeanLab.KadiriLumley2014.Task399
open LeanLab.KadiriLumley2014.Row59Budget

/-- Even at the first threshold the normalized argument is at least `10^18`.
This still gives a strict gap since `u ≥ 10⁻¹²`. -/
private theorem normalized_closed {δ u a x : ℝ}
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 0.0001)
    (hu : 1 / 10 ^ 12 ≤ u) (hu1 : u ≤ 0.0001)
    (ha : 0 ≤ a) (ha2 : a ≤ 1 / 2) (hx : (4 * 10 ^ 18 : ℝ) ≤ x) :
    let X := x / (Real.exp u * (1 + δ * (1 - a)))
    0 < X ∧ Real.exp 38 ≤ X ∧ 1 < X * (Real.exp u - 1) ∧
      Real.exp u * (X * (1 + δ * (1 - a))) = x := by
  dsimp only
  have hu0 : 0 ≤ u := by linarith
  have hB : 0 < 1 + δ * (1 - a) := by
    have : 0 ≤ δ * (1 - a) := mul_nonneg hδ (by linarith)
    linarith
  have hB2 : 1 + δ * (1 - a) ≤ 2 := by nlinarith [mul_nonneg hδ ha]
  have he : Real.exp u ≤ 2 := by
    have h := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 0.0001)
      (by norm_num : (0.0001 : ℝ) < 1)
    have hu' := Real.exp_le_exp.mpr hu1
    norm_num at h
    linarith
  have hS : 0 < Real.exp u * (1 + δ * (1 - a)) := mul_pos (Real.exp_pos u) hB
  have hS4 : Real.exp u * (1 + δ * (1 - a)) ≤ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hB2)]
  have hlarge : (10 : ℝ) ^ 18 ≤ x / (Real.exp u * (1 + δ * (1 - a))) := by
    apply (le_div_iff₀ hS).mpr
    nlinarith
  refine ⟨by positivity, exp38_lt_base_quarter.le.trans hlarge, ?_, ?_⟩
  · have huE : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
    have hE : 1 / (10 : ℝ) ^ 12 ≤ Real.exp u - 1 := hu.trans huE
    have hprod := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ x / (Real.exp u * (1 + δ * (1 - a))))
    nlinarith
  · field_simp

/-- Compare with the least normalized argument, allowing equality at the top. -/
private theorem endpoint_le {r : PrintedRow} {a X : ℝ} (ha : 0 ≤ a)
    (hδ : (0 : ℝ) < r.deltaQ) (hX : 0 < X)
    (hx : r.threshold ≤ exp r.uQ * (X * (1 + (r.deltaQ : ℝ) * (1 - a)))) :
    rowEndpointX r ≤ X := by
  rw [rowEndpointX, div_le_iff₀ (by positivity)]
  refine hx.trans ?_
  rw [← mul_assoc, mul_comm (exp _), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (by nlinarith) (exp_pos _).le) hX.le

/-- Both ends of the prime interval are open, including at the threshold. -/
private def Row (y : ℝ) (d : ℕ) : Prop :=
  ∀ x : ℝ, y ≤ x → ∃ p : ℕ, p.Prime ∧ x * (1 - 1 / (d : ℝ)) < p ∧ (p : ℝ) < x

private theorem row_closed (hC : CostaEstimate)
    (hMV : LeanLab.RamareSaouter2003.Thm4Parts.MVBrunTitchmarsh)
    (hPT : PlattTrudgianHeight) (hR : RosserTheorem19)
    {r : PrintedRow} (hr : r ∈ tableTwo) : Row r.threshold r.gapDenom := by
  have hE := table_endpoint_budget_of_rosser_height hr
    (fun z hz h0 h1 hp ht => hPT z hz h0 h1 hp (ht.trans (by norm_num)))
    (rosserCountBound_of_inclusive (fun T hT => by
      rw [inclusiveCount_eq_tsum_zeta_order]
      exact hR T hT))
  intro x hx
  obtain ⟨a, ha, hD⟩ := tableTwo_rounding_consistent hr
  have hs := table_small_steps r hr
  have hδ : (0 : ℝ) < r.deltaQ := by exact_mod_cast hs.1
  have hδ1 : (r.deltaQ : ℝ) ≤ 0.0001 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hs.2.1
    norm_num at h ⊢
    exact h
  have hu : 1 / (10 : ℝ) ^ 12 ≤ r.uQ := by
    have h := (Rat.cast_le (K := ℝ)).mpr hs.2.2.1
    norm_num at h ⊢
    exact h
  have hu1 : (r.uQ : ℝ) ≤ 0.0001 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hs.2.2.2
    norm_num at h ⊢
    exact h
  have hu0 : (0 : ℝ) < r.uQ := by linarith
  have hrpar := (tableTwo_rounding_arithmetic r hr).1
  have haQ : (0 : ℝ) ≤ r.aQ := by exact_mod_cast hrpar.2.2.2.1
  have hbQ : (r.aQ : ℝ) + 1 / 10000 ≤ 1 / 2 := by
    have hb := (Rat.cast_le (K := ℝ)).mpr hrpar.2.2.2.2.1
    push_cast at hb
    norm_num at hb ⊢
    exact hb
  have ha0 : 0 ≤ a := haQ.trans ha.1
  have ha2 : a ≤ 1 / 2 := ha.2.trans hbQ
  have hbase : (4 * 10 ^ 18 : ℝ) ≤ r.threshold := by
    have h := tableTwo_threshold_ge_base hr
    norm_num [evenBase] at h ⊢
    exact h
  -- The endpoint is the same normalization, with cut zero and x at the threshold.
  have hY := normalized_closed hδ.le hδ1 hu hu1 (le_refl 0) (by norm_num) hbase
  have hY38 : exp 38 ≤ rowEndpointX r := by simpa [rowEndpointX] using hY.2.1
  have hgapY : 1 < rowEndpointX r * (exp r.uQ - 1) := by
    simpa [rowEndpointX] using hY.2.2.1
  let X : ℝ := x / (Real.exp r.uQ * (1 + (r.deltaQ : ℝ) * (1 - a)))
  obtain ⟨hX0, hX38, hgap, htop⟩ :=
    normalized_closed hδ.le hδ1 hu hu1 ha0 ha2 (hbase.trans hx)
  change 0 < X at hX0
  change Real.exp 38 ≤ X at hX38
  change 1 < X * (Real.exp r.uQ - 1) at hgap
  change Real.exp r.uQ * (X * (1 + (r.deltaQ : ℝ) * (1 - a))) = x at htop
  have htail : tailThetaIntegral r.m r.deltaQ r.uQ X a ≤
      tailCoefficient r.deltaQ r.uQ X * tailMass r.m a :=
    tail_bound_of_pointwise r.m hδ.le ((Real.exp_pos 38).le.trans hX38) ha0 ha2
      (fun t ht => BrunTitchmarshMV.brun_titchmarsh_pointwise_of_MV hMV hδ.le hδ1 hu0 hu1
        hX38 hgap ht)
  have hYX := endpoint_le (r := r) ha0 hδ hX0 (by rwa [htop])
  have hm : 0 < r.m := by have := (tableTwo_parameters r hr).1; omega
  have hb := zero_budget_of_endpoint hm hδ hu0 ha0 ha.2 hbQ hY38 hYX hgapY hE
  -- replay of table_psi_margin
  have hl := (smoothed_explicit_lower (tableTwo_parameters r hr).1 hδ hδ1 hu0 hu1 hX38).2
  have hmargin : (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt X +
      tailCoefficient r.deltaQ r.uQ X * tailMass r.m a /
        (∫ t in (0 : ℝ)..1, weight r.m t) < psiAverage r.m r.deltaQ r.uQ X := by
    linarith
  have hpos := central_positive_of_psi_margin hC r.m hδ.le hδ1 hu0.le hu1
    hX38 ha0 ha2 htail hmargin
  obtain ⟨p, hp, hlo, hhi⟩ := prime_of_smoothing hδ hu0.le hX0 ha0 ha2 hpos
  have hB : 1 + (r.deltaQ : ℝ) * (1 - a) ≠ 0 := by
    have : 0 ≤ (r.deltaQ : ℝ) * (1 - a) := mul_nonneg hδ.le (by linarith)
    positivity
  have hlow := lower_endpoint_identity (X := X) hB hD
  rw [htop] at hlow hhi
  exact ⟨p, hp, by rwa [mul_comm x, hlow], hhi⟩

/-- Match the entire list by definitional equality, without transcribing any rows. -/
private theorem table_of_rows (h : ∀ r ∈ tableTwo, Row r.threshold r.gapDenom) :
    KadiriLumley.v3.table_2 := by
  have hall : ∀ q ∈ tableTwo.map (fun r => (r.threshold, r.gapDenom)), Row q.1 q.2 := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    exact h r hr
  have rows : tableTwo.map (fun r => (r.threshold, r.gapDenom)) =
      ((evenBase : ℝ), 36082898) ::
        KadiriLumley.v1.table2ExpRows.map (fun q => (exp (q.1 : ℝ), q.2)) := by rfl
  rw [rows] at hall
  constructor
  · have hfirst : Row evenBase 36082898 := hall _ List.mem_cons_self
    rw [show (evenBase : ℝ) = 4 * 10 ^ 18 by norm_num [evenBase]] at hfirst
    simpa [Row] using hfirst
  · intro n d hnd
    exact hall (exp (n : ℝ), d) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(n,d), hnd, rfl⟩))

end KadiriLumleyV3Sol

open KadiriLumleyV2Sol KadiriLumleyV3Sol LeanLab.KadiriLumley2014 in
theorem KadiriLumley.v3.challenge_table_2
    (platttrudgian_v1_rh_up_to_exact : PlattTrudgian.v1.rh_up_to_exact)
    (rosser1941_v1_theorem_19 : Rosser1941.v1.theorem_19)
    (montgomeryvaughan1973_v1_theorem_2 : MontgomeryVaughan1973.v1.theorem_2)
    (dusart2010_v1_theorem_5_2_k2_005 : Dusart2010.v1.theorem_5_2_k2_005) :
    KadiriLumley.v3.table_2 := by
  apply table_of_rows
  intro r hr
  exact row_closed (CostaSplit.costa_of_dusart dusart2010_v1_theorem_5_2_k2_005)
    (mv_of_node montgomeryvaughan1973_v1_theorem_2)
    (verifiedHeight_of_RH platttrudgian_v1_rh_up_to_exact)
    (rosser_of_node rosser1941_v1_theorem_19) hr
