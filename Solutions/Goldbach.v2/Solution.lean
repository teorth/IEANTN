/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Goldbach.v2.Conclusions
import IEANTN.Nodes.KadiriLumley.v1.Conclusions
import IEANTN.Nodes.OliveiraESilva2014.v1.Conclusions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Goldbach.v2

/-- For `x = n - 2`, a prime in this open interval leaves `2 < n - p < H + 2`.
Both strict inequalities matter when rounding the even remainder. -/
private lemma transfer_interval {x H D : ℕ} (hD : 0 < D) (hlo : H + 2 ≤ x) (hhi : x ≤ H * D)
    (row : ∃ p : ℕ, Nat.Prime p ∧ (x : ℝ) * (1 - 1 / (D : ℝ)) < p ∧ (p : ℝ) < x) :
    ∃ p : ℕ, Nat.Prime p ∧ 2 < p ∧ p < x ∧ x < p + H := by
  obtain ⟨p, hp, hleft, hright⟩ := row
  have hwidth : (x : ℝ) / D ≤ H := by
    apply (div_le_iff₀ (by exact_mod_cast hD : (0 : ℝ) < D)).mpr
    exact_mod_cast hhi
  rw [mul_sub, mul_one, ← mul_div_assoc, mul_one] at hleft
  have hgap : x < p + H := by
    exact_mod_cast (show (x : ℝ) < p + (H : ℝ) by linarith)
  exact ⟨p, hp, by omega, by exact_mod_cast hright, hgap⟩

private lemma exp_sixty_lt : Real.exp 60 < 4 * 10 ^ 18 * 36082898 := by
  calc
    Real.exp 60 = Real.exp 1 ^ 60 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (2.72 : ℝ) ^ 60 := pow_le_pow_left₀ (Real.exp_pos _).le
      (by linarith [Real.exp_one_lt_d9]) _
    _ < _ := by norm_num

theorem challenge_odd_up_to_kadiri_lumley
    (oliveiraesilva2014_v1_even_up_to_4e18 : OliveiraESilva2014.v1.even_up_to_4e18)
    (kadirilumley_v1_table_2 : KadiriLumley.v1.table_2) :
    Goldbach.v2.odd_up_to_kadiri_lumley := by
  intro n hn hodd
  obtain ⟨hn₇, hnmax⟩ := Finset.mem_Icc.mp hn
  let H := 4 * 10 ^ 18
  let x := n - 2
  have hprime : ∃ p : ℕ, Nat.Prime p ∧ 2 < p ∧ p < x ∧ x < p + H := by
    by_cases hsmall : n ≤ H + 3
    · exact ⟨3, Nat.prime_three, by decide, by omega, by omega⟩
    have hlo : H + 2 ≤ x := by omega
    -- The opening row already reaches beyond exp 60.
    by_cases hmid : x ≤ H * 36082898
    · apply transfer_interval (by decide) hlo hmid
      have hx : (4 : ℝ) * 10 ^ 18 ≤ x := by exact_mod_cast (show H ≤ x by omega)
      simpa using kadirilumley_v1_table_2.1 x hx
    · apply transfer_interval (D := 1966196911) (by decide) hlo (by omega)
      have hx : (4 : ℝ) * 10 ^ 18 * 36082898 < x := by exact_mod_cast lt_of_not_ge hmid
      have h60 : Real.exp 60 ≤ x := (exp_sixty_lt.trans hx).le
      have hrow : (60, 1966196911) ∈ KadiriLumley.v1.table2ExpRows :=
        List.getElem_mem (l := KadiriLumley.v1.table2ExpRows) (n := 17) (by decide)
      simpa using kadirilumley_v1_table_2.2 60 1966196911 hrow x (by simpa using h60)
  obtain ⟨p, hp, hp₂, hpx, hx⟩ := hprime
  have heven := Nat.Odd.sub_odd hodd (hp.odd_of_ne_two hp₂.ne')
  have hrem : n - p ∈ Finset.Icc 4 H := by
    rw [Finset.mem_Icc]
    have := Nat.even_iff.mp heven
    omega
  obtain ⟨q, r, hq, hr, hqr⟩ := oliveiraesilva2014_v1_even_up_to_4e18 _ hrem heven
  exact ⟨p, q, r, hp, hq, hr, by omega⟩

end Goldbach.v2
