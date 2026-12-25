/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.ButheNumerics.v1.Conclusions
import IEANTN.Nodes.Buthe.v1.Conclusions
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An endpoint estimate for the transfer to π

Bound the normalised deficit of θ by the deficit of ψ plus the contribution of prime
powers. Use (6.2) at the square and cube roots, a coarser bound at the fifth root,
and progressively longer prefixes of Table 1 as the cost of prime powers falls.
-/

namespace ButheTransfer

open Real
open scoped Chebyshev

/-- Successive rows suffice to cover `[lo, U)` with upper bound at most `c`. -/
private def rowsCover (U c lo : ℝ) : List (ℝ × ℝ × ℝ) → Prop
  | [] => U ≤ lo
  | r :: rest => r.1 ≤ lo ∧ r.2.2 ≤ c ∧ rowsCover U c (2 * r.1) rest

private lemma rowsCover_apply (hT : Buthe.v1.table_1_interval_bounds)
    {x U c : ℝ} (hX : x < U) {L : List (ℝ × ℝ × ℝ)}
    (hL : L ⊆ Buthe.v1.table_1) {lo : ℝ} (hc : rowsCover U c lo L) (hx : lo ≤ x) :
    (x - ψ x) / √x ≤ c := by
  induction L generalizing lo with
  | nil => exact (hX.not_ge (le_trans hc hx)).elim
  | cons r rest ih =>
    obtain ⟨hr, hb, hc'⟩ := hc
    rcases le_total x (2 * r.1) with h | h
    · exact (hT r (hL (List.mem_cons_self ..)) x (hr.trans hx) h).2.trans hb
    · exact ih (fun _ hq => hL (List.mem_cons_of_mem r hq)) hc' h

private lemma first_rows : rowsCover (32 * 10 ^ (12 : ℕ)) 0.86 (10 ^ (10 : ℕ))
    (Buthe.v1.table_1.take 12) := by
  norm_num [Buthe.v1.table_1, rowsCover]

private lemma more_rows : rowsCover (512 * 10 ^ (16 : ℕ)) 0.93 (10 ^ (10 : ℕ))
    (Buthe.v1.table_1.take 30) := by
  norm_num [Buthe.v1.table_1, rowsCover]

private lemma all_rows : rowsCover (1024 * 10 ^ (16 : ℕ)) 0.94
    (10 ^ (10 : ℕ)) Buthe.v1.table_1 := by
  norm_num [Buthe.v1.table_1, rowsCover]

private lemma sieve (heq : ButheNumerics.v1.eq_6_2) {x a : ℝ} (hx : 10 ^ (7 : ℕ) ≤ x)
    (hX : x ≤ 10 ^ (19 : ℕ)) (ha : a ≤ 1 / 2) (h : 100 ≤ x ^ a) :
    ψ (x ^ a) ≤ x ^ a + 0.8 * √(x ^ a) := by
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have hu : x ^ a ≤ 5 * 10 ^ (10 : ℕ) := by
    apply (rpow_le_rpow_of_exponent_le hx1 ha).trans
    rw [← sqrt_eq_rpow, sqrt_le_left (by norm_num)]
    exact hX.trans (by norm_num)
  have hl := (le_div_iff₀ (sqrt_pos.mpr (show 0 < x ^ a by positivity))).mp (heq _ h hu).1
  linarith

/-- In units of `√x`, write the sieve terms at `x^a` as powers of `x^(-1/60)`. -/
private lemma root_bound (heq : ButheNumerics.v1.eq_6_2)
    {x : ℝ} (hx : 10 ^ (7 : ℕ) ≤ x) (hX : x ≤ 10 ^ (19 : ℕ))
    (a : ℝ) (m n : ℕ) (ha : 1 / 3 ≤ a) (hA : a ≤ 1 / 2)
    (hm : a - 1 / 2 = (-1 / 60 : ℝ) * m) (hn : a * (1 / 2) - 1 / 2 = (-1 / 60 : ℝ) * n) :
    ψ (x ^ a) / √x ≤ (x ^ (-1 / 60 : ℝ)) ^ m + 0.8 * (x ^ (-1 / 60 : ℝ)) ^ n := by
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have hx0 := zero_lt_one.trans_le hx1
  have hlo : 100 ≤ x ^ a := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity) ?_
    rw [← rpow_mul_natCast hx0.le]
    calc
      (100 : ℝ) ^ 3 ≤ x := le_trans (by norm_num) hx
      _ = x ^ (1 : ℝ) := (rpow_one x).symm
      _ ≤ _ := rpow_le_rpow_of_exponent_le hx1 (by norm_num; linarith)
  calc
    ψ (x ^ a) / √x ≤ (x ^ a + 0.8 * √(x ^ a)) / √x :=
      div_le_div_of_nonneg_right (sieve heq hx hX hA hlo) (sqrt_nonneg _)
    _ = _ := by
      rw [add_div, mul_div_assoc, sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul hx0.le,
        ← rpow_sub hx0, ← rpow_sub hx0, hm, hn, rpow_mul_natCast hx0.le,
        rpow_mul_natCast hx0.le]

private lemma psi_small {y : ℝ} {n k : ℕ} (hy : y ≤ n) (h : Nat.lcmUpto n ≤ 2 ^ k) :
    ψ y ≤ k * log 2 := by
  apply (Chebyshev.psi_mono hy).trans
  rw [Chebyshev.psi_eq_log_lcmUpto, ← log_pow]
  exact log_le_log (by exact_mod_cast Nat.lcmUpto_pos n) (by exact_mod_cast h)

/-- The fifth root can be below 100, outside the range of (6.2). Three LCM bounds
cover the missing interval starting at 25. -/
private lemma fifth (heq : ButheNumerics.v1.eq_6_2)
    {x : ℝ} (hx : 10 ^ (7 : ℕ) ≤ x) (hX : x ≤ 10 ^ (19 : ℕ)) :
    ψ (x ^ (5 : ℝ)⁻¹) / √x ≤ 1.8 * (x ^ (-1 / 60 : ℝ)) ^ 18 := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  let y := x ^ (5 : ℝ)⁻¹
  have hy : 25 ≤ y := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by decide) (by unfold y; positivity) ?_
    unfold y
    rw [← rpow_mul_natCast hx0.le, show (5 : ℝ)⁻¹ * ↑(5 : ℕ) = 1 by norm_num, rpow_one]
    exact le_trans (by norm_num) hx
  have h : ψ y ≤ 1.8 * y := by
    have hb {n k : ℕ} (hn : y ≤ n) (hk : Nat.lcmUpto n ≤ 2 ^ k) (hl : k * (0.7 : ℝ) ≤ 1.8 * y) :
        ψ y ≤ 1.8 * y := by
      exact (psi_small hn hk).trans ((mul_le_mul_of_nonneg_left
        (show log 2 ≤ 0.7 by linarith [log_two_lt_d9]) (Nat.cast_nonneg k)).trans hl)
    rcases le_total y 41 with h | h
    · exact hb (n := 41) (k := 60) (by norm_num; exact h)
        (by decide +kernel) (by norm_num; linarith)
    rcases le_total y 69 with h' | h'
    · exact hb (n := 69) (k := 100) (by norm_num; exact h')
        (by decide +kernel) (by norm_num; linarith)
    rcases le_total y 100 with h'' | h''
    · exact hb (n := 100) (k := 136) (by norm_num; exact h'')
        (by decide +kernel) (by norm_num; linarith)
    have hs : √y ≤ y := by
      rw [sqrt_le_left (by linarith)]
      nlinarith
    exact (sieve heq hx hX (by norm_num : (5 : ℝ)⁻¹ ≤ 1 / 2) h'').trans
      (by change y + 0.8 * √y ≤ _; linarith)
  apply (div_le_div_of_nonneg_right h (sqrt_nonneg x)).trans_eq
  unfold y
  rw [mul_div_assoc, sqrt_eq_rpow, ← rpow_sub hx0, ← rpow_mul_natCast hx0.le]
  norm_num

/-- Bound for `(ψ(x) - θ(x)) / √x` at `t = x^(-1/60)`. -/
private noncomputable def cost (t : ℝ) : ℝ :=
  1 + 0.8 * t ^ 15 + (t ^ 10 + 0.8 * t ^ 20) + 1.8 * t ^ 18

private lemma prime_powers (heq : ButheNumerics.v1.eq_6_2)
    {x : ℝ} (hx : 10 ^ (7 : ℕ) ≤ x) (hX : x ≤ 10 ^ (19 : ℕ)) :
    (ψ x - θ x) / √x ≤ cost (x ^ (-1 / 60 : ℝ)) := by
  have h := div_le_div_of_nonneg_right
    (Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x) (sqrt_nonneg x)
  rw [add_div, add_div] at h
  have h₂ := root_bound heq hx hX (2 : ℝ)⁻¹ 0 15 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [pow_zero] at h₂
  exact h.trans (add_le_add (add_le_add h₂
    (root_bound heq hx hX (3 : ℝ)⁻¹ 10 20 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)))
    (fifth heq hx hX))

/-- A rational upper bound `t` for `x^(-1/60)` can be certified at the left endpoint. -/
private lemma cost_le {x L t : ℝ} (hx : 0 < x) (hL : L ≤ x) (ht : 0 ≤ t)
    (hc : 1 ≤ t ^ 60 * L) : cost (x ^ (-1 / 60 : ℝ)) ≤ cost t := by
  have h : x ^ (-1 / 60 : ℝ) ≤ t := by
    apply le_of_pow_le_pow_left₀ (n := 60) (by decide) ht
    rw [← rpow_mul_natCast hx.le, show (-1 / 60 : ℝ) * ↑(60 : ℕ) = -1 by norm_num,
      rpow_neg_one, ← one_div]
    exact (div_le_iff₀ hx).mpr (hc.trans (mul_le_mul_of_nonneg_left hL (pow_nonneg ht 60)))
  unfold cost
  gcongr

/-- After clearing denominators the logarithmic comparison has only increasing terms. -/
private lemma log_comparison {u k c : ℝ} (hk : 0 < k) (hu : k ≤ u) (hc : c ≤ 1.942)
    (h : 187.2 ≤ (1.942 - c) * k ^ 3 + 3.9 * k) :
    c ≤ 1.942 + 3.9 / u ^ 2 - 187.2 / u ^ 3 := by
  have hu0 := hk.trans_le hu
  have h' : 187.2 ≤ (1.942 - c) * u ^ 3 + 3.9 * u := by
    apply h.trans
    have := sub_nonneg.mpr hc
    gcongr
  field_simp
  linarith only [h']

/-- The endpoint term in the partial summation formula, with room for the integral error. -/
theorem endpoint (heq : ButheNumerics.v1.eq_6_2) (hT : Buthe.v1.table_1_interval_bounds)
    {x : ℝ} (hx : 10 ^ (7 : ℕ) ≤ x)
    (hX : x ≤ 10 ^ (19 : ℕ)) :
    (x - Chebyshev.theta x) / √x ≤ 1.942 + 3.9 / log x ^ 2 - 187.2 / log x ^ 3 := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have h10 : 2.3 ≤ log 10 := by
    rw [log_ten_eq]
    linarith [log_two_gt_d9, log_five_gt_d9]
  have h16 : 16 ≤ log x := by
    apply le_trans _ (log_le_log (by norm_num) hx)
    rw [log_pow]
    norm_num
    linarith
  have hp := prime_powers heq hx hX
  rw [show x - θ x = (x - ψ x) + (ψ x - θ x) by ring, add_div]
  rcases lt_or_ge x (10 ^ (10 : ℕ)) with h | h
  · have hs := (heq x (le_trans (by norm_num) hx) (h.le.trans (by norm_num))).2
    refine (add_le_add hs (hp.trans (cost_le (t := 0.765) hx0 hx (by norm_num)
      (by norm_num)))).trans ?_
    exact log_comparison (by norm_num) h16 (by norm_num [cost]) (by norm_num [cost])
  rcases lt_or_ge x (32 * 10 ^ (12 : ℕ)) with h' | h'
  · have hs := rowsCover_apply hT h' (List.take_sublist 12 _).subset first_rows h
    refine (add_le_add hs (hp.trans (cost_le (t := 0.7) hx0 h (by norm_num)
      (by norm_num)))).trans ?_
    exact log_comparison (by norm_num) h16 (by norm_num [cost]) (by norm_num [cost])
  have h29 : 29 ≤ log x := by
    have hx13 : 10 ^ (13 : ℕ) ≤ x := le_trans (by norm_num) h'
    apply le_trans _ (log_le_log (by norm_num) hx13)
    rw [log_pow]
    norm_num
    linarith
  rcases lt_or_ge x (512 * 10 ^ (16 : ℕ)) with h'' | h''
  · have hs := rowsCover_apply hT h'' (List.take_sublist 30 _).subset more_rows h
    refine (add_le_add hs (hp.trans (cost_le (t := 0.6) hx0 h' (by norm_num)
      (by norm_num)))).trans ?_
    exact log_comparison (by norm_num) h29 (by norm_num [cost]) (by norm_num [cost])
  have h41 : 41 ≤ log x := by
    have hx18 : 10 ^ (18 : ℕ) ≤ x := le_trans (by norm_num) h''
    apply le_trans _ (log_le_log (by norm_num) hx18)
    rw [log_pow]
    norm_num
    linarith
  have hs := rowsCover_apply hT (lt_of_le_of_lt hX (by norm_num)) (List.Subset.refl _) all_rows h
  refine (add_le_add hs (hp.trans (cost_le (t := 0.49) hx0 h'' (by norm_num)
    (by norm_num)))).trans ?_
  exact log_comparison (by norm_num) h41 (by norm_num [cost]) (by norm_num [cost])

end ButheTransfer
