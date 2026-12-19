/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import IEANTN.Nodes.BKLNW.v1.Conclusions
import IEANTN.Nodes.BKLNWNumerics.v1.Conclusions
import IEANTN.Nodes.Buthe.v1.Conclusions
import IEANTN.Nodes.PlattTrudgian2021.v1.Conclusions

/-!
# Unbounded Table 8 `ψ` Bounds and Global `θ` Bounds for `BKLNW.v3`

Combines:
- `BKLNWNumerics.v1.table8_psi_bound` (57 consecutive intervals up to `e^25000`),
- `BKLNWNumerics.v1.table8_last_row` (`[e^25000, e^26000]`, `ε = 7.57240e-50`),
- `PlattTrudgian2021.v1.theorem_1_classical` (row `X = 10000`, `A = 535.4`, `B = 1.51`,
  `C = 1.94`, `R = 5.573412`), which is antitone above `exp(R * (2B/C)^2)` and bounded by
  `5.32e-50 < 7.57240e-50` at `exp 26000`

to establish `|ψ(y) - y| ≤ p.2 * y` for EVERY row `p ∈ BKLNW.v1.table8` and ALL `y ≥ exp p.1`,
together with global non-strict and piecewise-strict upper bounds on `θ(y)`.
-/

namespace BKLNW.v3.Solution

open Real IEANTN

/-- Consecutive `ε` values in a `(b, ε)` table are non-increasing. -/
private def EpsAnti : List (ℕ × ℝ) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b.2 ≤ a.2 ∧ EpsAnti (b :: rest)

private lemma epsAnti_table8 : EpsAnti BKLNW.v1.table8 := by
  unfold BKLNW.v1.table8 EpsAnti
  repeat' first | exact trivial | refine ⟨by norm_num, ?_⟩

private lemma last_eps_le_of_epsAnti :
    ∀ (l : List (ℕ × ℝ)) (hl : l ≠ []),
      EpsAnti l → ∀ p ∈ l, (l.getLast hl).2 ≤ p.2
  | [], hl, _, _, _ => absurd rfl hl
  | [a], _, _, p, hp => by
      simp only [List.mem_singleton] at hp
      subst hp
      simp
  | a :: b :: rest, _, hanti, p, hp => by
      obtain ⟨hba, hanti'⟩ := hanti
      have hlast : ((a :: b :: rest).getLast (List.cons_ne_nil _ _)).2 =
          ((b :: rest).getLast (List.cons_ne_nil _ _)).2 := by simp
      rw [hlast]
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact (last_eps_le_of_epsAnti (b :: rest) (List.cons_ne_nil _ _) hanti' b (by simp)).trans hba
      · exact last_eps_le_of_epsAnti (b :: rest) (List.cons_ne_nil _ _) hanti' p hp'

lemma table8_min_eps_le {p : ℕ × ℝ} (hp : p ∈ BKLNW.v1.table8) :
    (7.57240e-50 : ℝ) ≤ p.2 := by
  have hne : BKLNW.v1.table8 ≠ [] := by simp [BKLNW.v1.table8]
  have h := last_eps_le_of_epsAnti BKLNW.v1.table8 hne epsAnti_table8 p hp
  have hlast : (BKLNW.v1.table8.getLast hne).2 = (7.57240e-50 : ℝ) := by
    simp [BKLNW.v1.table8]
  rwa [hlast] at h

private lemma tail_bound_of_zip :
    ∀ (l : List (ℕ × ℝ)) (hl : l ≠ []),
      EpsAnti l →
      (∀ q ∈ l.zip l.tail, ∀ x : ℝ,
        Real.exp (q.1.1 : ℝ) ≤ x → x ≤ Real.exp (q.2.1 : ℝ) →
          |Chebyshev.psi x - x| ≤ q.1.2 * x) →
      ∀ p ∈ l.dropLast, ∀ x : ℝ,
        Real.exp (p.1 : ℝ) ≤ x → x ≤ Real.exp ((l.getLast hl).1 : ℝ) →
          |Chebyshev.psi x - x| ≤ p.2 * x
  | [], hl, _, _, _, _, _, _, _ => absurd rfl hl
  | [_], _, _, _, _, hp, _, _, _ => by simp at hp
  | a :: b :: rest, _, hanti, hzip, p, hp, x, hlo, hhi => by
    obtain ⟨hba, hanti'⟩ := hanti
    have hzip_head : ∀ y : ℝ, Real.exp (a.1 : ℝ) ≤ y → y ≤ Real.exp (b.1 : ℝ) →
        |Chebyshev.psi y - y| ≤ a.2 * y :=
      hzip (a, b) (by simp)
    have hzip_tail : ∀ q ∈ (b :: rest).zip (b :: rest).tail, ∀ y : ℝ,
        Real.exp (q.1.1 : ℝ) ≤ y → y ≤ Real.exp (q.2.1 : ℝ) →
          |Chebyshev.psi y - y| ≤ q.1.2 * y :=
      fun q hq => hzip q (by
        simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]
        exact Or.inr (by simpa using hq))
    have hlast : ((a :: b :: rest).getLast (List.cons_ne_nil _ _)).1 =
        ((b :: rest).getLast (List.cons_ne_nil _ _)).1 := by
      simp
    rw [hlast] at hhi
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b rest), List.mem_cons] at hp
    rcases hp with rfl | hp'
    · by_cases hxb : x ≤ Real.exp (b.1 : ℝ)
      · exact hzip_head x hlo hxb
      · have hbx : Real.exp (b.1 : ℝ) ≤ x := le_of_not_ge hxb
        cases rest with
        | nil =>
          simp only [List.getLast_singleton] at hhi
          exact absurd hhi hxb
        | cons c rest' =>
          have hb_mem : b ∈ (b :: c :: rest').dropLast := by
            simp [List.dropLast_cons_of_ne_nil]
          have hbound := tail_bound_of_zip (b :: c :: rest') (List.cons_ne_nil _ _)
            hanti' hzip_tail b hb_mem x hbx hhi
          have hx_nonneg : 0 ≤ x := (Real.exp_pos _).le.trans hlo
          exact hbound.trans (mul_le_mul_of_nonneg_right hba hx_nonneg)
    · exact tail_bound_of_zip (b :: rest) (List.cons_ne_nil _ _)
        hanti' hzip_tail p hp' x hlo hhi

/-- For positive parameters, `IEANTN.admissibleBound` is antitone on `[exp(R * (2B/C)^2), ∞)`. -/
theorem admissibleBound_antitone
    (A B C R : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hR : 0 < R) :
    AntitoneOn (IEANTN.admissibleBound A B C R) (Set.Ici (Real.exp (R * (2 * B / C) ^ 2))) := by
  intro a ha b _ hab
  simp only [IEANTN.admissibleBound, mul_assoc]
  have hua : (2 * B / C) ^ 2 ≤ Real.log a / R := by
    rw [le_div_iff₀ hR, mul_comm ((2 * B / C) ^ 2), ← Real.log_exp (R * (2 * B / C) ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) (Set.mem_Ici.mp ha)
  have huab : Real.log a / R ≤ Real.log b / R :=
    div_le_div_of_nonneg_right
      (Real.log_le_log ((Real.exp_pos _).trans_le (Set.mem_Ici.mp ha)) hab) hR.le
  have hua₀ : 0 < Real.log a / R := lt_of_lt_of_le (by positivity) hua
  apply mul_le_mul_of_nonneg_left _ hA.le
  rw [Real.rpow_def_of_pos (hua₀.trans_le huab), Real.rpow_def_of_pos hua₀,
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  set sa := (Real.log a / R) ^ ((1 : ℝ) / 2) with hsa_def
  set sb := (Real.log b / R) ^ ((1 : ℝ) / 2) with hsb_def
  have hlogb : Real.log (Real.log b / R) = 2 * Real.log sb := by
    rw [hsb_def, Real.log_rpow (hua₀.trans_le huab)]; ring
  have hloga : Real.log (Real.log a / R) = 2 * Real.log sa := by
    rw [hsa_def, Real.log_rpow hua₀]; ring
  rw [hlogb, hloga]
  have hsab : sa ≤ sb :=
    Real.rpow_le_rpow (le_trans (by positivity) hua) huab (by positivity)
  have hthr : 2 * B / C ≤ sa := by
    rw [show (2 * B / C : ℝ) = ((2 * B / C) ^ 2) ^ ((1 : ℝ) / 2) from by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      norm_num]
    exact Real.rpow_le_rpow (by positivity) hua (by positivity)
  suffices h : AntitoneOn (fun t ↦ 2 * B * Real.log t - C * t) (Set.Ici (2 * B / C)) by
    have := h (Set.mem_Ici.mpr hthr) (Set.mem_Ici.mpr (hthr.trans hsab)) hsab
    simp only at this
    linarith
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact ((continuousOn_const.mul (Real.continuousOn_log.mono fun t ht ↦
        ne_of_gt ((div_pos (by positivity) hC).trans_le ht))).sub
      (continuousOn_const.mul continuousOn_id))
  · intro t ht
    rw [interior_Ici] at ht
    exact (((Real.hasDerivAt_log ((div_pos (by positivity) hC).trans ht).ne').const_mul _).sub
      ((hasDerivAt_id t).const_mul C)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have hdt : HasDerivAt (fun t ↦ 2 * B * Real.log t - C * t) (2 * B * t⁻¹ - C * 1) t :=
      ((Real.hasDerivAt_log ((div_pos (by positivity) hC).trans ht).ne').const_mul _).sub
        ((hasDerivAt_id t).const_mul C)
    rw [hdt.deriv, mul_one, sub_nonpos, ← div_eq_mul_inv,
      div_le_iff₀ ((div_pos (by positivity) hC).trans ht)]
    linarith [(div_lt_iff₀ hC).mp ht, mul_comm C t]

private lemma mem_pt_table1_10000 :
    ((10000 : ℝ), 535.4, 1.51, 1.94, 6.78e-29) ∈ PlattTrudgian2021.v1.table1 := by
  simp [PlattTrudgian2021.v1.table1]

private lemma rpow_le_of_pow_le {x y : ℝ} {n : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hn : n ≠ 0)
    (h : x ≤ y ^ n) : x ^ ((1 : ℝ) / (n : ℝ)) ≤ y := by
  by_contra! hlt
  have h1 : y ^ n < (x ^ ((1 : ℝ) / (n : ℝ))) ^ n := pow_lt_pow_left₀ hlt hy hn
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h2 : (x ^ ((1 : ℝ) / (n : ℝ))) ^ n = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hnR, Real.rpow_one]
  linarith

private lemma le_rpow_of_pow_le {x y : ℝ} {n : ℕ} (hx : 0 ≤ x) (hn : n ≠ 0)
    (h : y ^ n ≤ x) : y ≤ x ^ ((1 : ℝ) / (n : ℝ)) := by
  by_contra! hlt
  have h1 : (x ^ ((1 : ℝ) / (n : ℝ))) ^ n < y ^ n := pow_lt_pow_left₀ hlt (by positivity) hn
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h2 : (x ^ ((1 : ℝ) / (n : ℝ))) ^ n = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hnR, Real.rpow_one]
  linarith

/-- At `x = exp 26000`, the `X = 10000` row of Platt–Trudgian (2021) is below `7.57240e-50`. -/
lemma pt2021_classical_at_26000 :
    IEANTN.admissibleBound 535.4 1.51 1.94 5.573412 (Real.exp 26000) ≤ 7.57240e-50 := by
  unfold IEANTN.admissibleBound
  rw [Real.log_exp]
  set u : ℝ := 26000 / 5.573412
  have hu_pos : 0 < u := by unfold u; positivity
  have hu_le : u ≤ 4666 := by unfold u; norm_num
  have hu_half_lo : (68.3 : ℝ) ≤ u ^ ((1 : ℝ) / 2) := by
    have hsq : (68.3 : ℝ) ^ (2 : ℕ) ≤ u := by unfold u; norm_num
    have := le_rpow_of_pow_le (x := u) (y := 68.3) hu_pos.le (by norm_num : (2 : ℕ) ≠ 0) hsq
    simpa using this
  have h4666_half : (4666 : ℝ) ^ ((1 : ℝ) / 2) ≤ 68.31 := by
    have := rpow_le_of_pow_le (x := 4666) (y := 68.31) (by norm_num) (by norm_num) (by norm_num : (2 : ℕ) ≠ 0) (by norm_num)
    simpa using this
  have h4666_c : (4666 : ℝ) ^ ((1 : ℝ) / 100) ≤ 1.1 := by
    have h10 : (2.5 : ℝ) ≤ (1.1 : ℝ) ^ (10 : ℕ) := by norm_num
    have h100 : (4666 : ℝ) ≤ (1.1 : ℝ) ^ (100 : ℕ) := by
      calc (4666 : ℝ)
          ≤ (2.5 : ℝ) ^ (10 : ℕ) := by norm_num
        _ ≤ ((1.1 : ℝ) ^ (10 : ℕ)) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) h10 10
        _ = (1.1 : ℝ) ^ (100 : ℕ) := by rw [← pow_mul]
    have := rpow_le_of_pow_le (x := 4666) (y := 1.1) (by norm_num) (by norm_num) (by norm_num : (100 : ℕ) ≠ 0) h100
    simpa using this
  have hu_pow_le : u ^ (1.51 : ℝ) ≤ 4666 * 68.31 * 1.1 := by
    have h1 : u ^ (1.51 : ℝ) ≤ (4666 : ℝ) ^ (1.51 : ℝ) :=
      Real.rpow_le_rpow hu_pos.le hu_le (by norm_num)
    have hsplit : (4666 : ℝ) ^ (1.51 : ℝ) =
        (4666 : ℝ) * (4666 : ℝ) ^ ((1 : ℝ) / 2) * (4666 : ℝ) ^ ((1 : ℝ) / 100) := by
      have hpos4 : (0 : ℝ) < 4666 := by norm_num
      calc (4666 : ℝ) ^ (1.51 : ℝ)
          = (4666 : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 2 + (1 : ℝ) / 100) := by norm_num
        _ = (4666 : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 2) * (4666 : ℝ) ^ ((1 : ℝ) / 100) :=
            Real.rpow_add hpos4 _ _
        _ = ((4666 : ℝ) ^ (1 : ℝ) * (4666 : ℝ) ^ ((1 : ℝ) / 2)) * (4666 : ℝ) ^ ((1 : ℝ) / 100) := by
            rw [Real.rpow_add hpos4]
        _ = (4666 : ℝ) * (4666 : ℝ) ^ ((1 : ℝ) / 2) * (4666 : ℝ) ^ ((1 : ℝ) / 100) := by
            rw [Real.rpow_one]
    have hprod : (4666 : ℝ) * (4666 : ℝ) ^ ((1 : ℝ) / 2) * (4666 : ℝ) ^ ((1 : ℝ) / 100) ≤
        4666 * 68.31 * 1.1 := by
      have h12 : (4666 : ℝ) * (4666 : ℝ) ^ ((1 : ℝ) / 2) ≤ 4666 * 68.31 :=
        mul_le_mul_of_nonneg_left h4666_half (by norm_num)
      exact mul_le_mul h12 h4666_c (by positivity) (by norm_num)
    exact h1.trans (hsplit ▸ hprod)
  have hexp_le : Real.exp (-1.94 * u ^ ((1 : ℝ) / 2)) ≤ Real.exp (-132.5) :=
    Real.exp_le_exp.mpr (by linarith)
  have he1 : (2.71828 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he6 : (403 : ℝ) ≤ Real.exp 1 ^ (6 : ℕ) := by
    calc (403 : ℝ) ≤ (2.71828 : ℝ) ^ (6 : ℕ) := by norm_num
      _ ≤ Real.exp 1 ^ (6 : ℕ) := pow_le_pow_left₀ (by norm_num) he1 6
  have he132 : (403 : ℝ) ^ (22 : ℕ) ≤ Real.exp 1 ^ (132 : ℕ) := by
    calc (403 : ℝ) ^ (22 : ℕ)
        ≤ (Real.exp 1 ^ (6 : ℕ)) ^ (22 : ℕ) := pow_le_pow_left₀ (by norm_num) he6 22
      _ = Real.exp 1 ^ (132 : ℕ) := by rw [← pow_mul]
  have he_half : ((18 : ℝ) / 11) ≤ Real.exp (1 / 2) := by
    by_contra! hlt
    have hsq : Real.exp (1 / 2) ^ (2 : ℕ) < ((18 : ℝ) / 11) ^ (2 : ℕ) :=
      pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by norm_num)
    have h2 : Real.exp (1 / 2) ^ (2 : ℕ) = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith [show ((18 : ℝ) / 11) ^ (2 : ℕ) < 2.71828 by norm_num]
  have hexp1325_lo : (403 : ℝ) ^ (22 : ℕ) * ((18 : ℝ) / 11) ≤ Real.exp 132.5 := by
    have hsplit : Real.exp 132.5 = Real.exp 1 ^ (132 : ℕ) * Real.exp (1 / 2) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    rw [hsplit]
    exact mul_le_mul he132 he_half (by norm_num) (by positivity)
  have hexp_neg_le : Real.exp (-132.5) ≤ ((403 : ℝ) ^ (22 : ℕ) * ((18 : ℝ) / 11))⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) hexp1325_lo
  have hfinal_num : 535.4 * (4666 * 68.31 * 1.1) * ((403 : ℝ) ^ (22 : ℕ) * ((18 : ℝ) / 11))⁻¹ ≤
      7.57240e-50 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    norm_num
  have hstep : 535.4 * u ^ (1.51 : ℝ) * Real.exp (-1.94 * u ^ ((1 : ℝ) / 2)) ≤
      535.4 * (4666 * 68.31 * 1.1) * ((403 : ℝ) ^ (22 : ℕ) * ((18 : ℝ) / 11))⁻¹ := by
    have hA : 535.4 * u ^ (1.51 : ℝ) ≤ 535.4 * (4666 * 68.31 * 1.1) :=
      mul_le_mul_of_nonneg_left hu_pow_le (by norm_num)
    exact mul_le_mul hA (hexp_le.trans hexp_neg_le) (Real.exp_pos _).le (by norm_num)
  exact hstep.trans hfinal_num

/-- Unbounded Table 8 `ψ` bound: for every row `p ∈ BKLNW.v1.table8` and every `y ≥ exp p.1`,
`|ψ(y) - y| ≤ p.2 * y`. -/
theorem table8_psi_bound_unbounded
    (htable8 : BKLNWNumerics.v1.table8_psi_bound)
    (hlast_row : BKLNWNumerics.v1.table8_last_row)
    (hpt_class : PlattTrudgian2021.v1.theorem_1_classical) :
    ∀ p ∈ BKLNW.v1.table8, ∀ y : ℝ, Real.exp (p.1 : ℝ) ≤ y →
      |Chebyshev.psi y - y| ≤ p.2 * y := by
  intro p hp y hlo
  have hy_pos : 0 < y := (Real.exp_pos _).trans_le hlo
  by_cases hy25 : y ≤ Real.exp 25000
  · have hne : BKLNW.v1.table8 ≠ [] := by simp [BKLNW.v1.table8]
    have hsplit : p ∈ BKLNW.v1.table8.dropLast ∨ p = BKLNW.v1.table8.getLast hne := by
      rw [← List.dropLast_append_getLast hne, List.mem_append, List.mem_singleton] at hp
      exact hp
    rcases hsplit with hp_init | rfl
    · have hlast : ((BKLNW.v1.table8.getLast hne).1 : ℝ) = 25000 := by
        simp [BKLNW.v1.table8]
      exact tail_bound_of_zip BKLNW.v1.table8 hne epsAnti_table8 htable8 p hp_init y hlo
        (hlast.symm ▸ hy25)
    · have hlast_eq : BKLNW.v1.table8.getLast hne = (25000, (7.57240e-50 : ℝ)) := by
        simp [BKLNW.v1.table8]
      rw [hlast_eq] at hlo ⊢
      exact hlast_row y (by simpa using hlo) (hy25.trans (Real.exp_le_exp.mpr (by norm_num)))
  · have hy25' : Real.exp 25000 ≤ y := le_of_not_ge hy25
    by_cases hy26 : y ≤ Real.exp 26000
    · have h1 := hlast_row y hy25' hy26
      have hmin := table8_min_eps_le hp
      exact h1.trans (mul_le_mul_of_nonneg_right hmin hy_pos.le)
    · have hy26' : Real.exp 26000 ≤ y := le_of_not_ge hy26
      have hcl := hpt_class 10000 535.4 1.51 1.94 6.78e-29 mem_pt_table1_10000
      have hy10k : Real.exp 10000 ≤ y :=
        (Real.exp_le_exp.mpr (by norm_num : (10000 : ℝ) ≤ 26000)).trans hy26'
      have hEy : IEANTN.Eψ y ≤ IEANTN.admissibleBound 535.4 1.51 1.94 5.573412 y := hcl y hy10k
      have hanti := admissibleBound_antitone 535.4 1.51 1.94 5.573412
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hpeak : Real.exp (5.573412 * (2 * 1.51 / 1.94) ^ 2) ≤ Real.exp 26000 :=
        Real.exp_le_exp.mpr (by norm_num)
      have hadm : IEANTN.admissibleBound 535.4 1.51 1.94 5.573412 y ≤
          IEANTN.admissibleBound 535.4 1.51 1.94 5.573412 (Real.exp 26000) :=
        hanti (Set.mem_Ici.mpr hpeak) (Set.mem_Ici.mpr (hpeak.trans hy26')) hy26'
      have hE_le : IEANTN.Eψ y ≤ p.2 :=
        (hEy.trans hadm).trans (pt2021_classical_at_26000.trans (table8_min_eps_le hp))
      exact (div_le_iff₀ hy_pos).mp hE_le

theorem theta_lt_self_of_le_1e19
    (hbuthe : Buthe.v1.theorem_2_theta_lower)
    {y : ℝ} (hy0 : 0 < y) (hy19 : y ≤ (10 : ℝ) ^ (19 : ℕ)) :
    Chebyshev.theta y < y := by
  by_cases hy1 : y < 1
  · rw [Chebyshev.theta_eq_zero_of_lt_two (by linarith)]
    exact hy0
  · have h := hbuthe y (le_of_not_gt hy1) hy19
    have hsq : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
    linarith

lemma exp_40_le_ten_pow_19 : Real.exp 40 ≤ (10 : ℝ) ^ (19 : ℕ) := by
  have he : Real.exp 1 ≤ 2.8 := by linarith [Real.exp_one_lt_d9]
  calc Real.exp 40
      = Real.exp (40 * 1) := by norm_num
    _ = Real.exp 1 ^ 40 := Real.exp_nat_mul 1 40
    _ ≤ (2.8 : ℝ) ^ 40 := pow_le_pow_left₀ (Real.exp_pos 1).le he 40
    _ ≤ (10 : ℝ) ^ (19 : ℕ) := by norm_num

private lemma mem_table8_40 : (40, (1.93378e-8 : ℝ)) ∈ BKLNW.v1.table8 := by
  simp [BKLNW.v1.table8]

private lemma mem_table8_45 : (45, (1.09073e-8 : ℝ)) ∈ BKLNW.v1.table8 := by
  simp [BKLNW.v1.table8]

theorem theta_le_one_add_alpha
    (hbuthe : Buthe.v1.theorem_2_theta_lower)
    (htable8 : BKLNWNumerics.v1.table8_psi_bound)
    (hlast_row : BKLNWNumerics.v1.table8_last_row)
    (hpt_class : PlattTrudgian2021.v1.theorem_1_classical)
    {y : ℝ} (hy0 : 0 < y) :
    Chebyshev.theta y ≤ (1 + 1.93378e-8) * y := by
  by_cases hy19 : y ≤ (10 : ℝ) ^ (19 : ℕ)
  · have hlt := theta_lt_self_of_le_1e19 hbuthe hy0 hy19
    nlinarith
  · have hy40 : Real.exp 40 ≤ y := exp_40_le_ten_pow_19.trans (not_le.mp hy19).le
    have hpsi := table8_psi_bound_unbounded htable8 hlast_row hpt_class
      (40, 1.93378e-8) mem_table8_40 y (by simpa using hy40)
    have hth := Chebyshev.theta_le_psi y
    have habs := le_abs_self (Chebyshev.psi y - y)
    linarith

theorem theta_lt_one_add_alpha_of_ge_exp45
    (htable8 : BKLNWNumerics.v1.table8_psi_bound)
    (hlast_row : BKLNWNumerics.v1.table8_last_row)
    (hpt_class : PlattTrudgian2021.v1.theorem_1_classical)
    {y : ℝ} (hy45 : Real.exp 45 ≤ y) :
    Chebyshev.theta y < (1 + 1.93378e-8) * y := by
  have hy0 : 0 < y := (Real.exp_pos _).trans_le hy45
  have hpsi := table8_psi_bound_unbounded htable8 hlast_row hpt_class
    (45, 1.09073e-8) mem_table8_45 y (by simpa using hy45)
  have hth := Chebyshev.theta_le_psi y
  have habs := le_abs_self (Chebyshev.psi y - y)
  nlinarith

end BKLNW.v3.Solution
