/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import IEANTN.Nodes.RosserSchoenfeld1962Theorem5Finite.v1.Conclusions

open Real Finset
open RosserSchoenfeld1962Theorem5.v1
open RosserSchoenfeld1962Theorem5Finite.v1

namespace RS1962Finite

def reciprocalSumCeil (D n : ℕ) : ℕ :=
  ∑ p ∈ Finset.filter Nat.Prime (Finset.Iic n), (D / p + 1)

lemma primeReciprocalSum_le_scaled (D n c : ℕ) (hD : 0 < D)
    (h : reciprocalSumCeil D n ≤ c) : primeReciprocalSum n ≤ (c : ℝ) / D := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  calc
    primeReciprocalSum n ≤
        ∑ p ∈ Finset.filter Nat.Prime (Finset.Iic n), ((D / p + 1 : ℕ) : ℝ) / D := by
      simp only [primeReciprocalSum, Nat.floor_natCast]
      apply sum_le_sum
      intro p hp
      have hp0 : 0 < p := (mem_filter.mp hp).2.pos
      have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
      apply (div_le_div_iff₀ hpR hDR).mpr
      have hb : D < (D / p + 1) * p := (Nat.div_lt_iff_lt_mul hp0).mp (Nat.lt_succ_self _)
      simpa using (show (D : ℝ) ≤ ((D / p + 1 : ℕ) : ℝ) * p by exact_mod_cast hb.le)
    _ = (reciprocalSumCeil D n : ℝ) / D := by
      rw [← sum_div]
      unfold reciprocalSumCeil
      push_cast
      rfl
    _ ≤ (c : ℝ) / D := div_le_div_of_nonneg_right (by exact_mod_cast h) hDR.le

lemma upperMain_hasDerivAt {x : ℝ} (hx : 1 < x) :
    HasDerivAt upperMain ((log x ^ 2 - 1) / (x * log x ^ 3)) x := by
  have hx0 : x ≠ 0 := ne_of_gt (by linarith)
  have hl : log x ≠ 0 := ne_of_gt (log_pos hx)
  have hd := hasDerivAt_log hx0
  convert! (hd.log hl).add ((hasDerivAt_const x (1 : ℝ)).div ((hd.pow 2).const_mul 2)
    (by change 2 * log x ^ 2 ≠ 0; exact mul_ne_zero (by norm_num) (pow_ne_zero _ hl))) using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

lemma upperMain_strictMonoOn : StrictMonoOn upperMain (Set.Ici 3) := by
  have hd : ∀ x : ℝ, 3 ≤ x → HasDerivAt upperMain ((log x ^ 2 - 1) / (x * log x ^ 3)) x :=
    fun x hx => upperMain_hasDerivAt (by linarith)
  apply strictMonoOn_of_deriv_pos (convex_Ici 3)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  intro x hx
  have hx3 : 3 ≤ x := Set.mem_Ici.mp (interior_subset hx)
  rw [(hd x hx3).deriv]
  have hx0 : 0 < x := by linarith
  have hl : 1 < log x := (lt_log_iff_exp_lt hx0).mpr (exp_one_lt_three.trans_le hx3)
  apply div_pos
  · nlinarith
  · positivity

lemma primeReciprocalSum_succ (n : ℕ) :
    primeReciprocalSum (n + 1 : ℕ) = primeReciprocalSum n +
      if (n + 1).Prime then 1 / ((n + 1 : ℕ) : ℝ) else 0 := by
  simp only [primeReciprocalSum, Nat.floor_natCast, ← Nat.range_succ_eq_Iic, sum_filter]
  rw [sum_range_succ]

lemma endpoint_reduction (a b : ℕ) (ha : 3 ≤ a) (B : ℝ)
    (he : ∀ n : ℕ, a ≤ n → n ≤ b → (n = a ∨ n.Prime) →
      primeReciprocalSum n < upperMain n + B) :
    ∀ x : ℝ, a ≤ x → x < b + 1 → primeReciprocalSum x < upperMain x + B := by
  have hn : ∀ n : ℕ, a ≤ n → n ≤ b → primeReciprocalSum n < upperMain n + B := by
    intro n han
    induction n, han using Nat.le_induction with
    | base => exact fun hab => he a le_rfl hab (Or.inl rfl)
    | succ n hn ih =>
      intro hnb
      by_cases hp : (n + 1).Prime
      · exact he (n + 1) (by omega) hnb (Or.inr hp)
      · simp only [primeReciprocalSum_succ, hp, ↓reduceIte, add_zero]
        have hmono := upperMain_strictMonoOn.monotoneOn
          (show (n : ℝ) ∈ Set.Ici 3 by change (3 : ℝ) ≤ n; exact_mod_cast ha.trans hn)
          (show ((n + 1 : ℕ) : ℝ) ∈ Set.Ici 3 by change (3 : ℝ) ≤ (n + 1 : ℕ); exact_mod_cast (show 3 ≤ n + 1 by omega))
          (show (n : ℝ) ≤ (n + 1 : ℕ) by exact_mod_cast Nat.le_succ n)
        linarith [ih (by omega)]
  intro x hax hxb
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg a) hax
  have haf : a ≤ ⌊x⌋₊ := Nat.le_floor hax
  have hfb : ⌊x⌋₊ ≤ b := by
    have : ⌊x⌋₊ < b + 1 := (Nat.floor_lt (by omega)).mpr (by exact_mod_cast hxb)
    omega
  have hsum : primeReciprocalSum x = primeReciprocalSum (⌊x⌋₊ : ℕ) := by
    simp [primeReciprocalSum]
  rw [hsum]
  have hmono := upperMain_strictMonoOn.monotoneOn
    (show (⌊x⌋₊ : ℝ) ∈ Set.Ici 3 by change (3 : ℝ) ≤ ⌊x⌋₊; exact_mod_cast ha.trans haf)
    (show x ∈ Set.Ici 3 by
      change (3 : ℝ) ≤ x
      exact (show (3 : ℝ) ≤ a by exact_mod_cast ha).trans hax)
    (Nat.floor_le hx0)
  linarith [hn _ haf hfb]

lemma endpoint_of_enclosures (x B s L U LL : ℝ)
    (hs : primeReciprocalSum x ≤ s) (hL : 0 < L)
    (hlog : L ≤ log x ∧ log x ≤ U) (hloglog : LL ≤ log L)
    (hcheck : s < LL + B + 1 / (2 * U ^ 2)) :
    primeReciprocalSum x < upperMain x + B := by
  have hlx : 0 < log x := hL.trans_le hlog.1
  have hll := log_le_log hL hlog.1
  have hrecip : 1 / (2 * U ^ 2) ≤ 1 / (2 * log x ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [hlog.2]
  unfold upperMain
  linarith

end RS1962Finite
