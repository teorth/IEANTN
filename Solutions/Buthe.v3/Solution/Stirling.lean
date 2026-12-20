/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

open Real
namespace FactorialCert
noncomputable def G (x : ℝ) := (x + 1/2) * log x - x
noncomputable def rem (n : ℕ) := log (n.factorial : ℝ) - G n

lemma increment (x : ℝ) (hx : 0 < x) :
    let d := (x + 1/2)*log ((x+1)/x) - 1
    0 ≤ d ∧ d ≤ 1/(4*x) - 1/(4*(x+1)) := by
  let z := 1/(2*x+1)
  have h0 : 0 ≤ z := by unfold z; positivity
  have h1 : z < 1 := by unfold z; rw [div_lt_iff₀ (by positivity)]; linarith
  have he : (1+z)/(1-z) = (x+1)/x := by
    have ht : 0 < 1-z := sub_pos.mpr h1
    rw [div_eq_div_iff ht.ne' hx.ne']
    unfold z; field_simp; ring
  have hL := Real.sum_range_le_log_div h0 h1 1
  have hU := Real.log_div_le_sum_range_add h0 h1 1
  rw [he] at hL hU
  norm_num at hL hU
  have he₁ : (2*x+1)*z = 1 := by unfold z; field_simp
  have he₂ : (2*x+1)*(z^3/(1-z^2)) = 1/(4*x)-1/(4*(x+1)) := by
    have hz : 0 < 1-z^2 := by nlinarith
    field_simp
    unfold z; field_simp; ring
  constructor
  · linarith [mul_le_mul_of_nonneg_left hL (show 0 ≤ 2*x+1 by positivity)]
  · linarith [mul_le_mul_of_nonneg_left hU (show 0 ≤ 2*x+1 by positivity)]

lemma rem_drop {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ rem n - rem (n+1) ∧ rem n - rem (n+1) ≤ 1/(4*(n:ℝ)) - 1/(4*((n:ℝ)+1)) := by
  have h : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  have he : rem n - rem (n+1) = ((n:ℝ)+1/2) * log (((n:ℝ)+1)/n) - 1 := by
    unfold rem G
    rw [Nat.factorial_succ,Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      log_mul (by positivity) (by positivity), log_div (by positivity) h.ne']
    ring
  rw [he]; exact increment _ h

lemma rem_interval (n N : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) :
    rem N ≤ rem n ∧ rem n ≤ rem N + 1/(4*(n:ℝ)) - 1/(4*(N:ℝ)) := by
  induction N, hN using Nat.le_induction with
  | base => constructor <;> linarith
  | succ k hk ih =>
    obtain ⟨h₁,h₂⟩ := rem_drop (hn.trans hk)
    rw [Nat.cast_succ]
    constructor <;> linarith [ih.1,ih.2]

theorem error (N : ℕ) (hN : 1 ≤ N) :
    ∃ a ∈ Set.Icc (0:ℝ) 1, ∀ n : ℕ, 1 ≤ n → n ≤ N →
    G n + a ≤ log (n.factorial:ℝ) ∧ log (n.factorial:ℝ) ≤ G n + a + 1/(4*(n:ℝ)) := by
  have h1 : rem 1 = 1 := by norm_num [rem,G]
  have h := rem_interval 1 N le_rfl hN
  rw [h1,Nat.cast_one] at h
  have hp : 0 ≤ 1/(4*(N:ℝ)) := by positivity
  refine ⟨rem N,⟨by linarith [h.2],by linarith [h.1]⟩,?_⟩
  intro n hn hN'
  have hh := rem_interval n N hn hN'
  unfold rem at *
  constructor <;> linarith [hh.1,hh.2]
end FactorialCert
