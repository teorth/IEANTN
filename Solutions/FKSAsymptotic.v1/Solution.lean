/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.FKSAsymptotic.v1.Conclusions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Monotonicity, refinement and a uniform bound for the FKS sum

In (3.33) the factor `C₁,ₖ` still depends on `L = log t₀`. To compare its values at `L ≤ M`,
write the difference of two powers at a single `w` as a product of nonnegative increasing
functions of `w`. This makes the difference of the normalized densities increasing too.
-/

noncomputable section
namespace FKSAsymptotic.v1
open Real Finset

private def shape (q w : ℝ) : ℝ := exp (16 * w / (3 * 5.5666305)) * w ^ q

private lemma shape_nonneg (q : ℝ) {w : ℝ} (hw : 1 ≤ w) : 0 ≤ shape q w := by
  unfold shape
  positivity

private lemma shape_mono {q u v : ℝ} (hq : 0 ≤ q) (hu : 1 ≤ u) (huv : u ≤ v) :
    shape q u ≤ shape q v := by
  unfold shape
  have hu' : 0 ≤ u := by linarith
  exact mul_le_mul (exp_le_exp.mpr (by gcongr)) (rpow_le_rpow hu' huv hq)
    (by positivity) (by positivity)

private lemma density_mono {L u v : ℝ} (hL : 0 < L) (hu : 1 ≤ u) (huv : u ≤ v) :
    density L u ≤ density L v := by
  have hu' : 0 ≤ u := by linarith
  unfold density
  exact add_le_add (mul_le_mul_of_nonneg_left (shape_mono (by positivity) hu huv)
    (by positivity)) (by gcongr)

private lemma scale_le {L M : ℝ} (hL : exp 1 ≤ L) (h : L ≤ M) :
    L ^ (4 / (5.5666305 * L)) ≥ M ^ (4 / (5.5666305 * M)) := by
  have hL' := (exp_pos 1).trans_le hL
  have hM := hL'.trans_le h
  rw [rpow_def_of_pos hL', rpow_def_of_pos hM, ge_iff_le, exp_le_exp]
  have hlog : log M / M ≤ log L / L := log_div_self_antitoneOn hL (hL.trans h) h
  calc
    _ = 4 / 5.5666305 * (log M / M) := by ring
    _ ≤ 4 / 5.5666305 * (log L / L) := by gcongr
    _ = _ := by ring

private lemma shape_gap {p q u v : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hu : 1 ≤ u) (huv : u ≤ v) :
    shape q u - shape p u ≤ shape q v - shape p v := by
  have heq (w : ℝ) (hw : 1 ≤ w) :
      shape q w - shape p w = shape p w * (w ^ (q - p) - 1) := by
    have hw' : 0 < w := by linarith
    unfold shape
    rw [rpow_sub hw', mul_sub, mul_one, mul_assoc, mul_div_cancel₀ _ (by positivity)]
  rw [heq u hu, heq v (hu.trans huv)]
  exact mul_le_mul (shape_mono hp hu huv)
    (sub_le_sub (rpow_le_rpow (by linarith) huv (sub_nonneg.mpr hpq)) le_rfl)
    (sub_nonneg.mpr (one_le_rpow hu (sub_nonneg.mpr hpq))) (shape_nonneg _ (hu.trans huv))

private lemma density_gap {L M u v : ℝ} (hL : exp 1 ≤ L) (h : L ≤ M)
    (hu : 1 ≤ u) (huv : u ≤ v) :
    density L u - density M u ≤ density L v - density M v := by
  have hL' := (exp_pos 1).trans_le hL
  have hM := hL'.trans_le h
  have hu' : 0 ≤ u := by linarith
  let a := 17.4194 * L ^ (4 / (5.5666305 * L))
  let b := 17.4194 * M ^ (4 / (5.5666305 * M))
  let p := 3 + 4 / (5.5666305 * M)
  let q := 3 + 4 / (5.5666305 * L)
  have hab : b ≤ a := mul_le_mul_of_nonneg_left (scale_le hL h) (by norm_num)
  have hp : 0 ≤ p := by unfold p; positivity
  have hpq : p ≤ q := by unfold p q; gcongr
  have ht : 0 ≤ 2.9089 / L - 2.9089 / M := sub_nonneg.mpr (by gcongr)
  have decomp (w : ℝ) : density L w - density M w =
      (a - b) * shape p w + a * (shape q w - shape p w) + (2.9089 / L - 2.9089 / M) * w ^ 2 := by
    unfold density a b p q shape
    ring
  rw [decomp u, decomp v]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (shape_mono hp hu huv) (sub_nonneg.mpr hab))
    (mul_le_mul_of_nonneg_left (shape_gap hp hpq hu huv) (by unfold a; positivity)))
    (mul_le_mul_of_nonneg_left (by gcongr) ht)

private lemma density_first {L M w : ℝ} (hL : exp 1 ≤ L) (h : L ≤ M) (hw : 1 ≤ w) :
    density M w ≤ density L w := by
  have hL' := (exp_pos 1).trans_le hL
  have hM := hL'.trans_le h
  have hw' : 0 < w := by linarith
  have hscale := scale_le hL h
  unfold density
  gcongr

private lemma grid_one (K i : ℕ) : 1 ≤ grid K i := by
  unfold grid
  exact le_add_of_nonneg_right (by positivity)

private lemma grid_mono (K i : ℕ) : grid K i ≤ grid K (i + 1) := by
  unfold grid
  gcongr
  exact Nat.le_succ _

private def term (K : ℕ) (L : ℝ) (i : ℕ) : ℝ :=
  weight L (grid K i) * (density L (grid K (i + 1)) - (if i = 0 then 0 else density L (grid K i)))

theorem challenge_coefficient_antitone : coefficient_antitone := by
  intro K _ L hL M _ h
  change exp 1 ≤ L at hL
  have hM := ((exp_pos 1).trans_le hL).trans_le h
  unfold coefficient
  gcongr 2 * (∑ i ∈ _, ?_) + _ + _ + _
  have hi := grid_one K i
  have hi' := grid_one K (i+1)
  have hw : weight M (grid K i) ≤ weight L (grid K i) := by
    unfold weight
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left h
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by linarith))
  refine mul_le_mul hw ?_ ?_ (exp_pos _).le
  · split
    · simpa using density_first hL h hi'
    · linarith only [density_gap hL h hi (grid_mono K i)]
  · split
    · rw [sub_zero]; unfold density; have : 0 < grid K (i + 1) := by linarith
      positivity
    · exact sub_nonneg.mpr (density_mono hM hi (grid_mono K i))

private lemma weight_le {u v L : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) (hL : 0 < L) :
    weight L v ≤ weight L u := by
  have hu' : 0 < u := by linarith
  have hv' := hu'.trans_le huv
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ hL.le
  rw [div_le_div_iff₀ hv' hu']
  have hp : 0 ≤ (v - u) * (u * v - 1) := by
    exact mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hu
      (hu.trans huv)))
  linarith only [hp]

private lemma grid_even (K i : ℕ) : grid (2*K) (2*i) = grid K i := by
  unfold grid
  push_cast
  ring

private lemma split_term (K i : ℕ) {L : ℝ} (hL : 0 < L) :
    term (2*K) L (2*i) + term (2*K) L (2*i+1) ≤ term K L i := by
  have hleft := grid_mono (2*K) (2*i)
  have hright := grid_mono (2*K) (2*i+1)
  rw [grid_even] at hleft
  rw [show 2*i+1+1 = 2*(i+1) by omega, grid_even] at hright
  have hw := weight_le (grid_one K i) hleft hL
  have hd := density_mono hL (grid_one (2*K) (2*i+1)) hright
  have hprod := mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hd)
  unfold term
  rw [show 2*i+1+1 = 2*(i+1) by omega, grid_even, grid_even,
    ite_eq_right (show 2*i+1 ≠ 0 by omega)]
  simp only [show (2*i = 0) = (i = 0) by simp]
  linarith only [hprod]

private lemma split_sum (K n : ℕ) {L : ℝ} (hL : 0 < L) :
    ∑ i ∈ range (2*n), term (2*K) L i ≤ ∑ i ∈ range n, term K L i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n+1) = 2*n+1+1 by omega, sum_range_succ, sum_range_succ,
      sum_range_succ, add_assoc]
    exact add_le_add ih (split_term K n hL)

theorem challenge_coefficient_doubling : coefficient_doubling := by
  intro K _ L hL
  unfold coefficient
  exact add_le_add_left (add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (split_sum K K hL) (by norm_num)) _) _) _

/-!
## Table 6 with doubled `K`

We bound the sum at `L = 189.5478`, rounding down from `√(200000 / R)`. Write `t = w - 1`,
`W(t) = weight L (1 + t)` and `h = 3 / K`. Replace the density by an upper bound `m` via
summation by parts. To avoid evaluating 200000 summands, find a nonnegative `p` with

`m(t + h) - m(t) + (W(t + h) / W(t)) * p(t + h) ≤ p(t)`.

Multiplication by `W(t)` gives a telescoping bound with total `m(0) + p(0)`. Both `m` and
`p` are chosen so the step inequality follows from a single polynomial with positive
coefficients. This certificate uses no evaluations from `audit.py`.
-/

/-- Reserve at each grid point: `p` pays for future increments of the majorant `m`.
The unused gap between `m` and the density can be carried forward because the weight
is decreasing. At the first point the entire majorant is unused. -/
private lemma mesh_bound (K : ℕ) (L d : ℝ) (hL : 0 < L) (hd : 3 / (K : ℝ) = d)
    (m p : ℝ → ℝ) (hp : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ p t)
    (hs : ∀ {t : ℝ}, 0 ≤ t → m (t + d) - m t +
      weight L (1 + (t + d)) / weight L (1 + t) * p (t + d) ≤ p t)
    (hm : ∀ {t : ℝ}, 0 ≤ t → density L (1 + t) ≤ m t) :
    ∑ i ∈ range K, term K L i ≤ p 0 + m 0 := by
  let t (i : ℕ) : ℝ := 3 * i / (K : ℝ)
  let w (i : ℕ) := weight L (grid K i)
  let D (i : ℕ) := if i = 0 then 0 else density L (grid K i)
  let R (i : ℕ) := w i * (p (t i) + (m (t i) - D i))
  have ht (i : ℕ) : 0 ≤ t i := by unfold t; positivity
  have hw (i : ℕ) : 0 < w i := exp_pos _
  have hgap (i : ℕ) : 0 ≤ m (t i) - D i := by
    apply sub_nonneg.mpr
    refine le_trans ?_ (hm (ht i))
    unfold D
    split
    · unfold density; have := ht i; positivity
    · exact le_rfl
  have step (i : ℕ) : term K L i ≤ R i - R (i + 1) := by
    have hi : t (i + 1) = t i + d := by
      unfold t
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_div, hd]
    have hs' := hs (ht i)
    rw [← hi] at hs'
    change m (t (i + 1)) - m (t i) + w (i + 1) / w i * p (t (i + 1)) ≤ p (t i) at hs'
    have hpay := mul_le_mul_of_nonneg_left hs' (hw i).le
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ (hw i).ne'] at hpay
    have hdec : w (i + 1) ≤ w i := weight_le (grid_one K i) (grid_mono K i) hL
    have hcarry := mul_le_mul_of_nonneg_right hdec (hgap (i + 1))
    have hnext : D (i + 1) = density L (grid K (i + 1)) :=
      ite_eq_right (Nat.succ_ne_zero i)
    change w i * (density L (grid K (i + 1)) - D i) ≤ _
    rw [← hnext]
    unfold R
    linarith only [hpay, hcarry]
  calc
    _ ≤ ∑ i ∈ range K, (R i - R (i + 1)) := sum_le_sum fun i _ ↦ step i
    _ = R 0 - R K := sum_range_sub' R K
    _ ≤ R 0 := sub_le_self _ (mul_nonneg (hw K).le (add_nonneg (hp (ht K)) (hgap K)))
    _ = _ := by simp [R, w, weight, grid, t, D]

/-- Majorize the fractional power in the density by its tangent at 1. -/
private def maj (t : ℝ) : ℝ :=
  46.31922 * exp (0.958091 * t) * ((1 + t) ^ 3 * (1 + 0.0037911 * t)) +
    0.015347 * (1 + t) ^ 2

private lemma exp_step : exp (0.958091 * 0.000015) ≤ 1.0000143715 := by
  refine (exp_bound' (by norm_num) (by norm_num) (n := 3) (by decide)).trans ?_
  norm_num [sum_range_succ, Nat.factorial]

private lemma log_base_bound : log 189.5478 ≤ 5.24467 := by
  have h : 1.27719 ≤ exp 0.24467 := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 5)
    norm_num [sum_range_succ, Nat.factorial]
  rw [log_le_iff_le_exp (by norm_num), show (5.24467 : ℝ) = (↑(5 : ℕ) : ℝ) + 0.24467 by norm_num,
    exp_add, ← exp_one_pow]
  calc
    _ ≤ (2.7182818283 : ℝ) ^ 5 * 1.27719 := by norm_num
    _ ≤ _ := by gcongr; exact exp_one_gt_d9.le

-- Combine the two constant exponentials before rounding. A cubic lower bound
-- at the small complementary argument suffices for the resulting upper bound.
private lemma density_scale_bound :
    17.4194 * (189.5478 : ℝ) ^ (4 / (5.5666305 * 189.5478) : ℝ) *
      exp (16 / (3 * 5.5666305)) ≤ 46.31922 := by
  have h : 1.02227198 ≤ exp 0.0220276 := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 4)
    norm_num [sum_range_succ, Nat.factorial]
  rw [rpow_def_of_pos (by norm_num), mul_assoc, ← exp_add]
  calc
    _ ≤ 17.4194 * exp (1 - 0.0220276) := by
      apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
      linarith only [log_base_bound]
    _ ≤ 46.31922 := by
      rw [exp_sub, ← mul_div_assoc, div_le_iff₀ (exp_pos _)]
      linarith only [h, exp_one_lt_d9]

private lemma density_bound {t : ℝ} (ht : 0 ≤ t) : density 189.5478 (1 + t) ≤ maj t := by
  have hp : (1 + t) ^ (3 + 4 / (5.5666305 * 189.5478) : ℝ) ≤
      (1 + t) ^ 3 * (1 + 0.0037911 * t) := by
    rw [rpow_add (by positivity), rpow_ofNat]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (rpow_one_add_le_one_add_mul_self (by linarith) (by norm_num) (by norm_num)).trans ?_
    gcongr
    norm_num
  have he : exp (16 / (3 * 5.5666305) * t) ≤ exp (0.958091 * t) := by
    gcongr
    norm_num
  unfold density maj
  rw [show 16 * (1 + t) / (3 * 5.5666305) =
    16 / (3 * 5.5666305) + 16 / (3 * 5.5666305) * t by ring, exp_add,
    ← mul_assoc, ← mul_assoc, ← div_mul_eq_mul_div]
  exact add_le_add (mul_le_mul (mul_le_mul density_scale_bound he (exp_pos _).le (by norm_num))
    hp (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

private def h : ℝ := 0.000015
private def E : ℝ := 1.0000143715
private def F (t : ℝ) : ℝ := 46.31922 * ((1 + t) ^ 3 * (1 + 0.0037911 * t))
private def G (t : ℝ) : ℝ := E * F (t + h) - F t + 0.015347 * h * (2 + 2 * t + h)
private def U (t : ℝ) : ℝ := (1 + t) * (1 + (t + h))
private def V (t : ℝ) : ℝ := 189.5478 * h * (U t - 1)
private def M (t : ℝ) : ℝ := U t ^ 2 + U t * V t + V t ^ 2 / 2

-- With `m = maj` and `a = 0.958091`, `G` bounds the majorant increment divided by
-- `exp (a*t)`. Also `W(t + h)/W(t) = exp (-V/U) ≤ U²/M` by a quadratic Taylor bound.
-- So for `p(t) = exp (a*t) * P(t)/Q(t)` we only need `rational` below. For fixed `Q`,
-- requiring every coefficient after clearing denominators to be positive gives linear
-- constraints on `P`. The following choice costs only `P(0)/Q(0) = 14.183`.
private def P (t : ℝ) : ℝ := 14.183 + 171.62 * t + 1209.4 * t ^ 2 + 4102 * t ^ 3 +
  8179 * t ^ 4 + 7257 * t ^ 5 + 4510 * t ^ 6 + t ^ 7 + 1304 * t ^ 8
private def Q (t : ℝ) : ℝ := 1 + 26 * t + 265 * t ^ 2 + 1260 * t ^ 3 + 2360 * t ^ 4

/-- All 17 coefficients are positive. -/
private lemma residual {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ M t * (P t - G t * Q t) * Q (t + h) - E * U t ^ 2 * P (t + h) * Q t := by
  unfold M G F V U P Q h E
  ring_nf
  positivity

private lemma h_pos : 0 < h := by norm_num [h]

private lemma U_pos {t : ℝ} (ht : 0 ≤ t) : 0 < U t := by
  unfold U; have := h_pos; positivity

private lemma V_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ V t := by
  unfold V
  refine mul_nonneg (mul_pos (by norm_num) h_pos).le (sub_nonneg.mpr ?_)
  unfold U
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right ht)
    (le_add_of_nonneg_right (add_nonneg ht h_pos.le))

private lemma M_pos {t : ℝ} (ht : 0 ≤ t) : 0 < M t := by
  unfold M; have := U_pos ht; have := V_nonneg ht; positivity

private lemma Q_pos {t : ℝ} (ht : 0 ≤ t) : 0 < Q t := by unfold Q; positivity

private lemma rational {t : ℝ} (ht : 0 ≤ t) :
    G t + U t ^ 2 / M t * (E * (P (t + h) / Q (t + h))) ≤ P t / Q t := by
  have hM := M_pos ht
  have hQ := Q_pos ht
  have hQ' := Q_pos (add_nonneg ht h_pos.le)
  field_simp
  linarith only [residual ht]

private lemma ratio {t : ℝ} (ht : 0 ≤ t) :
    weight 189.5478 (1 + (t + h)) / weight 189.5478 (1 + t) ≤ U t ^ 2 / M t := by
  have hu := U_pos ht
  have he := quadratic_le_exp_of_nonneg (div_nonneg (V_nonneg ht) hu.le)
  unfold weight
  rw [← exp_sub, show -(1 + (t + h) - 1) ^ 2 / (1 + (t + h)) * 189.5478 -
      -(1 + t - 1) ^ 2 / (1 + t) * 189.5478 = -(V t / U t) by
        have := h_pos
        unfold V U
        field_simp
        ring, exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (M_pos ht)]
  calc
    _ = U t ^ 2 * (1 + V t / U t + (V t / U t) ^ 2 / 2) := by unfold M; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left he (sq_nonneg _)

private def p (t : ℝ) : ℝ := exp (0.958091 * t) * (P t / Q t)

private lemma p_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ p t := by unfold p P Q; positivity

private lemma exp_succ (t : ℝ) :
    exp (0.958091 * (t + h)) ≤ exp (0.958091 * t) * E := by
  rw [mul_add, exp_add]
  exact mul_le_mul_of_nonneg_left exp_step (exp_pos _).le

private lemma maj_step {t : ℝ} (ht : 0 ≤ t) :
    maj (t + h) - maj t ≤ exp (0.958091 * t) * G t := by
  have := h_pos
  have hf : 0 ≤ F (t + h) := by unfold F; positivity
  have he : 1 ≤ exp (0.958091 * t) := one_le_exp (by positivity)
  have hfm (x : ℝ) : maj x = exp (0.958091 * x) * F x + 0.015347 * (1 + x) ^ 2 := by
    unfold maj F
    ring
  rw [hfm, hfm]
  unfold G
  linarith only [mul_le_mul_of_nonneg_right (exp_succ t) hf,
    mul_le_mul_of_nonneg_right he (show 0 ≤ 0.015347 * h * (2 + 2 * t + h) by positivity)]

private lemma reserve_step {t : ℝ} (ht : 0 ≤ t) :
    maj (t + h) - maj t + weight 189.5478 (1 + (t + h)) / weight 189.5478 (1 + t) *
      p (t + h) ≤ p t := by
  have ht' := add_nonneg ht h_pos.le
  have hm := M_pos ht
  have hp : 0 ≤ P (t + h) / Q (t + h) := by unfold P Q; positivity
  calc
    _ ≤ exp (0.958091 * t) * G t + U t ^ 2 / M t *
        (exp (0.958091 * t) * E * (P (t + h) / Q (t + h))) :=
      add_le_add (maj_step ht) (mul_le_mul (ratio ht)
        (mul_le_mul_of_nonneg_right (exp_succ t) hp) (p_nonneg ht') (by positivity))
    _ = exp (0.958091 * t) * (G t + U t ^ 2 / M t * (E * (P (t + h) / Q (t + h)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rational ht) (exp_pos _).le

private lemma endpoint : coefficient 200000 189.5478 ≤ 121.036 := by
  have hb := mesh_bound 200000 189.5478 h (by norm_num) (by norm_num [h])
    maj p p_nonneg reserve_step density_bound
  unfold coefficient
  refine le_trans (add_le_add_left (add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_left hb (by norm_num)) _) _) _) ?_
  norm_num [maj, p, P, Q]

theorem challenge_coefficient_ray : coefficient_ray := by
  intro L hL
  have hlo : (189.5478 : ℝ) ≤ L := (le_sqrt_of_sq_le (by norm_num)).trans hL
  have he : exp 1 ≤ 189.5478 := exp_one_lt_d9.le.trans (by norm_num)
  exact (challenge_coefficient_antitone 200000 (by decide) he (he.trans hlo) hlo).trans endpoint

end FKSAsymptotic.v1
