/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Nodes.Buthe.v1.Conclusions
import IEANTN.Nodes.ButheNumerics.v1.Conclusions
import IEANTN.Nodes.ButheTheorem2.v1.Conclusions
import ButheSmallCert

/-!
# Solution: `ButheTheorem2.v1`

Proves both `ButheTheorem2.v1.challenge_theorem_2_psi` (eq. 1.5) and
`ButheTheorem2.v1.challenge_theorem_2_theta_lower` (eq. 1.7) solely from
`ButheNumerics.v1.eq_6_2` and `Buthe.v1.table_1_interval_bounds`.
-/

namespace ButheTheorem2V1Solution

open Real ButheTheorem2SmallCert
open scoped Chebyshev

/-- Coverage predicate: `L` is a chain of dyadic rows `(x₀, m⁻, m⁺)` covering `[lo, hi]` with
every row satisfying `-0.94 ≤ m⁻` and `m⁺ ≤ 0.94`. -/
private def rowsCover (lo hi : ℝ) : List (ℝ × ℝ × ℝ) → Prop
  | [] => False
  | [r] => r.1 ≤ lo ∧ hi ≤ 2 * r.1 ∧ -0.94 ≤ r.2.1 ∧ r.2.2 ≤ 0.94
  | r :: r' :: rest =>
    r.1 ≤ lo ∧ -0.94 ≤ r.2.1 ∧ r.2.2 ≤ 0.94 ∧ rowsCover (2 * r.1) hi (r' :: rest)

private lemma rowsCover_apply (hT : Buthe.v1.table_1_interval_bounds) :
    ∀ {L : List (ℝ × ℝ × ℝ)} {lo hi x : ℝ},
      (∀ r ∈ L, r ∈ Buthe.v1.table_1) →
      rowsCover lo hi L →
      lo ≤ x → x ≤ hi → 0 < x →
      |x - ψ x| ≤ 0.94 * Real.sqrt x := by
  intro L
  induction L with
  | nil => intro _ _ _ _ hcov; exact False.elim hcov
  | cons r rest ih =>
    cases rest with
    | nil =>
      intro lo hi x hmem hcov hlo hhi hx0
      rcases hcov with ⟨hr_lo, hhi_2r, hmlo, hmhi⟩
      have hb := hT r (hmem r (List.mem_cons_self ..)) x (hr_lo.trans hlo) (hhi.trans hhi_2r)
      have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
      have h1 : -(0.94 * Real.sqrt x) ≤ x - ψ x := by
        have := (le_div_iff₀ hsq).mp (hmlo.trans hb.1); linarith
      have h2 : x - ψ x ≤ 0.94 * Real.sqrt x := by
        have := (div_le_iff₀ hsq).mp (hb.2.trans hmhi); linarith
      exact abs_le.mpr ⟨h1, h2⟩
    | cons r' rest' =>
      intro lo hi x hmem hcov hlo hhi hx0
      rcases hcov with ⟨hr_lo, hmlo, hmhi, hrest⟩
      by_cases hx2 : x ≤ 2 * r.1
      · have hb := hT r (hmem r (List.mem_cons_self ..)) x (hr_lo.trans hlo) hx2
        have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
        have h1 : -(0.94 * Real.sqrt x) ≤ x - ψ x := by
          have := (le_div_iff₀ hsq).mp (hmlo.trans hb.1); linarith
        have h2 : x - ψ x ≤ 0.94 * Real.sqrt x := by
          have := (div_le_iff₀ hsq).mp (hb.2.trans hmhi); linarith
        exact abs_le.mpr ⟨h1, h2⟩
      · exact ih (fun q hq => hmem q (List.mem_cons_of_mem r hq)) hrest
          (lt_of_not_ge hx2).le hhi hx0

private lemma table1_rowsCover :
    rowsCover ((10 : ℝ) ^ (10 : ℕ)) ((10 : ℝ) ^ (19 : ℕ)) Buthe.v1.table_1 := by
  unfold Buthe.v1.table_1
  simp only [rowsCover]
  norm_num

/-- Equation (1.5) proved from `eq_6_2` and `table_1_interval_bounds`. -/
lemma prove_theorem_2_psi
    (heq : ButheNumerics.v1.eq_6_2)
    (hT : Buthe.v1.table_1_interval_bounds) :
    ButheTheorem2.v1.theorem_2_psi := by
  intro x hx1 hx2
  by_cases h100 : x < 100
  · exact psi_bound_small hx1 h100
  · have hx100 : 100 ≤ x := not_lt.mp h100
    by_cases h10 : x ≤ (10 : ℝ) ^ (10 : ℕ)
    · have hb := heq x hx100 (h10.trans (by norm_num))
      have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
      have h1 : -(0.94 * Real.sqrt x) ≤ x - ψ x := by
        have := (le_div_iff₀ hsq).mp (by linarith [hb.1] : -0.94 ≤ (x - ψ x) / Real.sqrt x)
        linarith
      have h2 : x - ψ x ≤ 0.94 * Real.sqrt x := by
        have := (div_le_iff₀ hsq).mp (by linarith [hb.2] : (x - ψ x) / Real.sqrt x ≤ 0.94)
        linarith
      exact abs_le.mpr ⟨h1, h2⟩
    · exact rowsCover_apply hT (fun _ h => h) table1_rowsCover
        (lt_of_not_ge h10).le hx2 (by linarith)

/-- `ψ (√x) ≤ ψ x - θ x` for `0 ≤ x`, directly from Mathlib's
`Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi`. -/
private lemma psi_sqrt_le_psi_sub_theta {x : ℝ} (hx : 0 ≤ x) :
    ψ (Real.sqrt x) ≤ ψ x - θ x := by
  have h := Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi hx
  have hsq : Real.sqrt x = x ^ (2 : ℝ)⁻¹ := by rw [Real.sqrt_eq_rpow, one_div]
  have h3 : 0 ≤ ψ (x ^ (3 : ℝ)⁻¹) := Chebyshev.psi_nonneg _
  have h7 : 0 ≤ ψ (x ^ (7 : ℝ)⁻¹) := Chebyshev.psi_nonneg _
  rw [hsq]
  linarith

/-- Equation (1.7) proved from `eq_6_2` and `table_1_interval_bounds`. -/
lemma prove_theorem_2_theta_lower
    (heq : ButheNumerics.v1.eq_6_2)
    (hT : Buthe.v1.table_1_interval_bounds) :
    ButheTheorem2.v1.theorem_2_theta_lower := by
  have hpsi : ButheTheorem2.v1.theorem_2_psi := prove_theorem_2_psi heq hT
  intro x hx1 hx2
  by_cases h1600 : x < 1600
  · exact theta_lower_small hx1 h1600
  · have hx1600 : 1600 ≤ x := not_lt.mp h1600
    have hx0 : 0 ≤ x := by linarith
    have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    have hsq_ge_40 : 40 ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by norm_num) hx0]; norm_num; linarith
    have hsq_le_1e19 : Real.sqrt x ≤ (10 : ℝ) ^ (19 : ℕ) := by
      have h1 : Real.sqrt x ≤ x := by
        rw [Real.sqrt_le_iff]; exact ⟨hx0, by nlinarith⟩
      exact h1.trans hx2
    -- Apply (1.5) at `√x ∈ [40, 10^19]`: `ψ(√x) ≥ √x - 0.94 * √(√x)`.
    have hpsi_sq := hpsi (Real.sqrt x) (by linarith) hsq_le_1e19
    have hpsi_sq_lo : Real.sqrt x - 0.94 * Real.sqrt (Real.sqrt x) ≤ ψ (Real.sqrt x) := by
      have := (abs_le.mp hpsi_sq).2; linarith
    have hdiff := psi_sqrt_le_psi_sub_theta hx0
    by_cases h10 : x ≤ (10 : ℝ) ^ (10 : ℕ)
    · -- On `[1600, 10^10]`, `eq_6_2` gives `x - ψ x ≥ -0.80 * √x`, while `√(√x) ≥ √40 > 6.32`
      -- so `0.94 * √(√x) < 0.15 * √x`.
      have hb := heq x (by linarith) (h10.trans (by norm_num))
      have hxpsi : -0.8 * Real.sqrt x ≤ x - ψ x := by
        have := (le_div_iff₀ hsq_pos).mp hb.1; linarith
      have h4th : 0.94 * Real.sqrt (Real.sqrt x) < 0.15 * Real.sqrt x := by
        have hsq_sq : (Real.sqrt (Real.sqrt x)) ^ 2 = Real.sqrt x := Real.sq_sqrt hsq_pos.le
        have h1 : (0.94 : ℝ) ^ 2 * Real.sqrt x < (0.15 * Real.sqrt x) ^ 2 := by nlinarith
        have h2 : (0.94 * Real.sqrt (Real.sqrt x)) ^ 2 < (0.15 * Real.sqrt x) ^ 2 := by nlinarith
        have hnn : 0 ≤ 0.94 * Real.sqrt (Real.sqrt x) := by positivity
        nlinarith
      linarith
    · -- On `(10^10, 10^19]`, `(1.5)` gives `x - ψ x ≥ -0.94 * √x`, while `√x ≥ 10^5` gives
      -- `0.94 * √(√x) < 0.01 * √x`.
      have hx10 : (10 : ℝ) ^ (10 : ℕ) ≤ x := (lt_of_not_ge h10).le
      have hsq_ge_1e5 : (10 : ℝ) ^ (5 : ℕ) ≤ Real.sqrt x := by
        rw [Real.le_sqrt (by norm_num) hx0]; norm_num at hx10 ⊢; linarith
      have hpsix := hpsi x (by linarith) hx2
      have hxpsi : -(0.94 * Real.sqrt x) ≤ x - ψ x := (abs_le.mp hpsix).1
      have h4th : 0.94 * Real.sqrt (Real.sqrt x) < 0.01 * Real.sqrt x := by
        have hsq_sq : (Real.sqrt (Real.sqrt x)) ^ 2 = Real.sqrt x := Real.sq_sqrt hsq_pos.le
        have h1 : (0.94 : ℝ) ^ 2 * Real.sqrt x < (0.01 * Real.sqrt x) ^ 2 := by
          norm_num at hsq_ge_1e5 ⊢; nlinarith
        have h2 : (0.94 * Real.sqrt (Real.sqrt x)) ^ 2 < (0.01 * Real.sqrt x) ^ 2 := by nlinarith
        have hnn : 0 ≤ 0.94 * Real.sqrt (Real.sqrt x) := by positivity
        nlinarith
      linarith

end ButheTheorem2V1Solution

open ButheTheorem2V1Solution in
theorem ButheTheorem2.v1.challenge_theorem_2_psi
    (buthenumerics_v1_eq_6_2 : ButheNumerics.v1.eq_6_2)
    (buthe_v1_table_1_interval_bounds : Buthe.v1.table_1_interval_bounds) :
    ButheTheorem2.v1.theorem_2_psi :=
  prove_theorem_2_psi buthenumerics_v1_eq_6_2 buthe_v1_table_1_interval_bounds

open ButheTheorem2V1Solution in
theorem ButheTheorem2.v1.challenge_theorem_2_theta_lower
    (buthenumerics_v1_eq_6_2 : ButheNumerics.v1.eq_6_2)
    (buthe_v1_table_1_interval_bounds : Buthe.v1.table_1_interval_bounds) :
    ButheTheorem2.v1.theorem_2_theta_lower :=
  prove_theorem_2_theta_lower buthenumerics_v1_eq_6_2 buthe_v1_table_1_interval_bounds
