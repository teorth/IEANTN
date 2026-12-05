/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenzhuo Zhao
-/
import IEANTN.Nodes.BKLNW.v2.Conclusions
import IEANTN.Nodes.BKLNWNumerics.v1.Conclusions

/-!
# Table 8 Tail Bound for `BKLNW.v2`

Derives `BKLNW.v2.table8_psi_bound_above` over all 58 rows of `BKLNW.v1.table8` from the
consecutive-interval claim `BKLNWNumerics.v1.table8_psi_bound` (57 intervals up to `e^25000`,
using that the tabulated `ε` values are non-increasing) together with
`BKLNWNumerics.v1.table8_last_row` for the final row `b = 25000`. Also exports the `b = 40`
specialization needed for `ThetaUpper`.
-/

namespace BKLNW.v2.Solution

/-- Consecutive `ε` values in a `(b, ε)` table are non-increasing. -/
private def EpsAnti : List (ℕ × ℝ) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b.2 ≤ a.2 ∧ EpsAnti (b :: rest)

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

private lemma epsAnti_table8 : EpsAnti BKLNW.v1.table8 := by
  unfold BKLNW.v1.table8 EpsAnti
  repeat' first | exact trivial | refine ⟨by norm_num, ?_⟩

theorem table8_psi_bound_above
    (htable8 : BKLNWNumerics.v1.table8_psi_bound)
    (hlast_row : BKLNWNumerics.v1.table8_last_row) :
    BKLNW.v2.table8_psi_bound_above := by
  intro p hp x hlo hhi
  have hne : BKLNW.v1.table8 ≠ [] := by simp [BKLNW.v1.table8]
  have hsplit : p ∈ BKLNW.v1.table8.dropLast ∨ p = BKLNW.v1.table8.getLast hne := by
    rw [← List.dropLast_append_getLast hne, List.mem_append, List.mem_singleton] at hp
    exact hp
  rcases hsplit with hp_init | rfl
  · have hlast : ((BKLNW.v1.table8.getLast hne).1 : ℝ) = 25000 := by
      simp [BKLNW.v1.table8]
    exact tail_bound_of_zip BKLNW.v1.table8 hne epsAnti_table8 htable8 p hp_init x hlo
      (hlast.symm ▸ hhi)
  · have hlast_eq : BKLNW.v1.table8.getLast hne = (25000, (7.57240e-50 : ℝ)) := by
      simp [BKLNW.v1.table8]
    rw [hlast_eq] at hlo ⊢
    exact hlast_row x (by simpa using hlo) (hhi.trans (Real.exp_le_exp.mpr (by norm_num)))

private lemma mem_table8_dropLast_40 :
    (40, (1.93378e-8 : ℝ)) ∈ BKLNW.v1.table8.dropLast := by
  simp [BKLNW.v1.table8]

theorem psi_bound_from_table8_40
    (htable8 : BKLNWNumerics.v1.table8_psi_bound) :
    ∀ y : ℝ, Real.exp 40 ≤ y → y ≤ Real.exp 25000 →
      |Chebyshev.psi y - y| ≤ 1.93378e-8 * y := by
  intro y hlo hhi
  have hne : BKLNW.v1.table8 ≠ [] := by simp [BKLNW.v1.table8]
  have hlast : ((BKLNW.v1.table8.getLast hne).1 : ℝ) = 25000 := by
    simp [BKLNW.v1.table8]
  exact tail_bound_of_zip BKLNW.v1.table8 hne epsAnti_table8 htable8
    (40, 1.93378e-8) mem_table8_dropLast_40 y (by simpa using hlo) (hlast.symm ▸ hhi)

end BKLNW.v2.Solution
