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

/-! ### Failure on the original mesh

Reverse the comparisons and round `L` up. A cubic Taylor bound for the weight ratio
suffices. For the density use `exp (a*t)` times a cubic minorant, where the logarithm
bound in `bound_F` keeps the cubic term. Only compare densities for `0 ≤ t ≤ 0.9`:
we discard the remaining increments, and pay for the last reserve in `terminal`.
-/

/-- On an initial segment, carry the gap above a minorant forward at decreasing
weight. The reserve at the last point need not vanish. -/
private lemma mesh_lower (K n : ℕ) (L h : ℝ) (hL : 0 < L) (hh : h = 3 / (K : ℝ))
    (hn : n ≤ K) (hK : 0 < K) (m p : ℝ → ℝ)
    (hs : ∀ {t : ℝ}, 0 ≤ t → t + h ≤ (n : ℝ) * h → p t ≤ m (t + h) - m t +
      weight L (1 + (t + h)) / weight L (1 + t) * p (t + h))
    (hd : ∀ {t : ℝ}, 0 ≤ t → t ≤ (n : ℝ) * h → m t ≤ density L (1 + t)) :
    m 0 + p 0 ≤ (∑ i ∈ range K, term K L i) + weight L (1 + ((n : ℝ) * h)) * p ((n : ℝ) * h) := by
  let t (i : ℕ) : ℝ := 3 * i / (K : ℝ)
  let w (i : ℕ) := weight L (grid K i)
  let D (i : ℕ) := density L (grid K i)
  let inc (i : ℕ) := w i * (D (i + 1) - D i)
  let R (i : ℕ) := w i * (p (t i) + (m (t i) - D i))
  have ht (i : ℕ) : 0 ≤ t i := by unfold t; positivity
  have hw (i : ℕ) : 0 < w i := exp_pos _
  have hend : t n = (n : ℝ) * h := by unfold t; rw [hh]; ring
  have ht_le (i : ℕ) (hi : i ≤ n) : t i ≤ (n : ℝ) * h := by
    rw [← hend]
    unfold t
    gcongr
  have hgap (i : ℕ) (hi : i ≤ n) : m (t i) ≤ D i := hd (ht i) (ht_le i hi)
  have step (i : ℕ) (hi : i < n) : R i - R (i + 1) ≤ inc i := by
    have hnext : t (i + 1) = t i + h := by
      unfold t
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_div, hh]
    have hs' := hs (ht i) (hnext ▸ ht_le (i + 1) hi)
    rw [← hnext] at hs'
    change p (t i) ≤ m (t (i + 1)) - m (t i) + w (i + 1) / w i * p (t (i + 1)) at hs'
    have hpay := mul_le_mul_of_nonneg_left hs' (hw i).le
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ (hw i).ne'] at hpay
    have hdec : w (i + 1) ≤ w i := weight_le (grid_one K i) (grid_mono K i) hL
    have hcarry := mul_le_mul_of_nonneg_right hdec (sub_nonneg.mpr (hgap (i + 1) hi))
    unfold R inc
    linarith only [hpay, hcarry]
  have mass : (∑ i ∈ range K, term K L i) = (∑ i ∈ range K, inc i) + D 0 := by
    have heq (i : ℕ) : term K L i = inc i + (if i = 0 then D 0 else 0) := by
      by_cases hi : i = 0
      · simp [hi, term, inc, w, weight, grid, D]
      · simp [hi, term, inc, w, D]
    simp [heq, sum_add_distrib, hK]
  have hsum : R 0 - R n ≤ ∑ i ∈ range K, inc i := calc
    _ = ∑ i ∈ range n, (R i - R (i + 1)) := (sum_range_sub' R n).symm
    _ ≤ ∑ i ∈ range n, inc i := sum_le_sum fun i hi ↦ step i (mem_range.mp hi)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hn) fun i _ _ ↦
      mul_nonneg (hw i).le (sub_nonneg.mpr (density_mono hL (grid_one K i) (grid_mono K i)))
  have hstart : R 0 = p 0 + (m 0 - D 0) := by simp [R, t, w, weight, grid]
  have hlast : R n ≤ w n * p (t n) := mul_le_mul_of_nonneg_left
    (add_le_of_nonpos_right (sub_nonpos.mpr (hgap n le_rfl))) (hw n).le
  rw [mass, ← hend]
  change m 0 + p 0 ≤ _ + w n * p (t n)
  linarith only [hsum, hstart, hlast]

namespace Original

private lemma low_step : 1.00002874311 ≤ exp (0.95809005705 * 0.00003) := by
  refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 3)
  norm_num [sum_range_succ, Nat.factorial]

private lemma low_log_base : 5.2446413 ≤ log 189.547823 := by
  have h : exp 0.2446413 ≤ 1.27716313 := by
    refine (exp_bound' (by norm_num) (by norm_num) (n := 7) (by decide)).trans ?_
    norm_num [sum_range_succ, Nat.factorial]
  rw [le_log_iff_exp_le (by norm_num),
    show (5.2446413 : ℝ) = (↑(5 : ℕ) : ℝ) + 0.2446413 by norm_num, exp_add, ← exp_one_pow]
  calc
    _ ≤ (2.7182818286 : ℝ) ^ 5 * 1.27716313 := by gcongr; exact exp_one_lt_d9.le
    _ ≤ _ := by norm_num

private lemma low_scale :
    46.3192106 ≤ 17.4194 * (189.547823 : ℝ) ^ (4 / (5.5666305 * 189.547823) : ℝ) *
      exp (16 / (3 * 5.5666305)) := by
  have h : exp 0.0220277362 ≤ 1.0222721381 := by
    refine (exp_bound' (by norm_num) (by norm_num) (n := 5) (by decide)).trans ?_
    norm_num [sum_range_succ, Nat.factorial]
  rw [rpow_def_of_pos (by norm_num), mul_assoc, ← exp_add]
  calc
    _ ≤ 17.4194 * exp (1 - 0.0220277362) := by
      rw [exp_sub, ← mul_div_assoc, le_div_iff₀ (exp_pos _)]
      linarith only [h, exp_one_gt_d9]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
      linarith only [low_log_base]

private lemma log_lower {t : ℝ} (ht : 0 ≤ t) :
    t + 5 * t ^ 2 / 2 + 11 * t ^ 3 / 6 ≤ (1 + t) ^ 3 * log (1 + t) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_hasSum (range 2) (fun i _ ↦ by positivity) (hasSum_log_one_add ht)) (by positivity))
  norm_num [sum_range_succ]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

private lemma cubic {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ exp ( - x) := by
  have hc : 0 ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 := by
    linarith only [hx', mul_nonneg (sq_nonneg x) (show 0 ≤ 3 - x by linarith)]
  have he := exp_bound' hx hx' (n := 5) (by decide)
  norm_num [sum_range_succ, Nat.factorial] at he
  rw [exp_neg, inv_eq_one_div, le_div_iff₀ (exp_pos _)]
  refine le_trans (mul_le_mul_of_nonneg_left he hc) ?_
  rw [← sub_nonneg]
  ring_nf
  positivity

private def a : ℝ := 0.95809005705
private def b : ℝ := 0.00379095645
private def L : ℝ := 189.547823
private def h : ℝ := 0.00003
private def E : ℝ := 1.00002874311
private def F (t : ℝ) : ℝ := (1 + t) ^ 3 + b * (t + 5 * t ^ 2 / 2 + 11 * t ^ 3 / 6)
private def G (t : ℝ) : ℝ := (1 + t) ^ 2 * (1 - a * t) + a ^ 2 / 2 * (1 + t) * t ^ 2
private def H (t : ℝ) : ℝ := 46.3192106 * F t + 0.0153465228 * G t
private def m (t : ℝ) : ℝ := exp (a * t) * H t

private lemma bound_F {t : ℝ} (ht : 0 ≤ t) :
    F t ≤ (1 + t) ^ (3 + 4 / (5.5666305 * L) : ℝ) := by
  rw [rpow_add (by positivity), rpow_ofNat, rpow_def_of_pos (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))
  unfold F
  have hb : b ≤ 4 / (5.5666305 * L) := by norm_num [b, L]
  linarith only [mul_le_mul hb (log_lower ht) (by positivity) (by norm_num [L])]

private lemma bound_G {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    G t ≤ exp ( - (a * t)) * (1 + t) ^ 2 := by
  have ha : 0 ≤ a := by norm_num [a]
  have hat : a * t ≤ 1 := by unfold a; linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (cubic (by positivity) hat) (sq_nonneg _))
  unfold G
  linarith only [show 0 ≤ a ^ 2 * t ^ 3 * (1 + t) * (3 - a * (1 + t)) by
    have : 0 ≤ 3 - a * (1 + t) := by unfold a; linarith
    positivity]

private lemma density_lower {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    m t ≤ density L (1 + t) := by
  have ha : exp (a * t) ≤ exp (16 / (3 * 5.5666305) * t) := by
    gcongr
    norm_num [a]
  unfold density m H
  rw [show 16 * (1 + t) / (3 * 5.5666305) =
    16 / (3 * 5.5666305) + 16 / (3 * 5.5666305) * t by ring, exp_add,
    ← mul_assoc, ← mul_assoc, ← div_mul_eq_mul_div, mul_add, mul_left_comm]
  have hf : 0 ≤ F t := by unfold F b; positivity
  apply add_le_add
  · rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul low_scale ha (exp_pos _).le (by unfold L; positivity)) (bound_F ht) hf
      (by unfold L; positivity)
  rw [mul_left_comm]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (bound_G ht ht') (exp_pos _).le) (by norm_num)) ?_
  rw [← mul_assoc (exp _), ← exp_add, add_neg_cancel, exp_zero, one_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num [L]) (sq_nonneg _)

private def D (t : ℝ) : ℝ := (1 + t) * (1 + (t + h))
private def X (t : ℝ) : ℝ := h * L * (D t - 1)
private def M (t : ℝ) : ℝ := D t ^ 3 - X t * D t ^ 2 + X t ^ 2 * D t / 2 - X t ^ 3 / 6
private def P (t : ℝ) : ℝ := 14.183445 + 230.997 * t + 1992.364 * t ^ 2 + 9734.9 * t ^ 3 +
  28529.666 * t ^ 4 + 47529.895 * t ^ 5 + 43061.224 * t ^ 6 + 21100.48 * t ^ 7
private def Q (t : ℝ) : ℝ := 1 + 30.185 * t + 378.36 * t ^ 2 + 2472.5 * t ^ 3 + 8470 * t ^ 4 + 12260 * t ^ 5
private def p (t : ℝ) : ℝ := exp (a * t) * (P t / Q t)
private def J (t : ℝ) : ℝ := E * H (t + h) - H t

/-- The lower certificate, with degrees (7,5). Clearing denominators leaves a degree-19
polynomial whose coefficients are all positive, as on the upper side. -/
private lemma residual {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ D t ^ 3 * (J t * Q t - P t) * Q (t + h) + E * M t * P (t + h) * Q t := by
  unfold M J X D H F G P Q L h a b E
  ring_nf
  positivity

private lemma h_pos : 0 < h := by norm_num [h]
private lemma D_pos {t : ℝ} (ht : 0 ≤ t) : 0 < D t := by
  unfold D; have := h_pos; positivity
private lemma Q_pos {t : ℝ} (ht : 0 ≤ t) : 0 < Q t := by unfold Q; positivity

private lemma rational {t : ℝ} (ht : 0 ≤ t) :
    P t / Q t ≤ J t + M t / D t ^ 3 * (E * (P (t + h) / Q (t + h))) := by
  have hd := D_pos ht
  have hq := Q_pos ht
  have hq' := Q_pos (add_nonneg ht h_pos.le)
  field_simp
  linarith only [residual ht]

private lemma ratio {t : ℝ} (ht : 0 ≤ t) :
    M t / D t ^ 3 ≤ weight L (1 + (t + h)) / weight L (1 + t) := by
  have hd := D_pos ht
  have hd1 : 1 ≤ D t := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right ht)
    (le_add_of_nonneg_right (add_nonneg ht h_pos.le))
  have hx : 0 ≤ X t := mul_nonneg (by norm_num [L, h]) (sub_nonneg.mpr hd1)
  have hxd : X t / D t ≤ 1 := by
    rw [div_le_iff₀ hd, one_mul]
    unfold X h L
    linarith
  unfold weight
  rw [← exp_sub, show -(1 + (t + h) - 1) ^ 2 / (1 + (t + h)) * L -
      -(1 + t - 1) ^ 2 / (1 + t) * L = -(X t / D t) by
        have := h_pos
        unfold X D
        field_simp
        ring]
  refine le_trans ?_ (cubic (by positivity) hxd)
  unfold M
  field_simp
  linarith

private lemma lower_step {t : ℝ} (ht : 0 ≤ t) : p t ≤ m (t + h) - m t +
    weight L (1 + (t + h)) / weight L (1 + t) * p (t + h) := by
  have ht' := add_nonneg ht h_pos.le
  have hh : exp (a * t) * E ≤ exp (a * (t + h)) := by
    rw [mul_add, exp_add]
    exact mul_le_mul_of_nonneg_left low_step (exp_pos _).le
  have hm : 0 ≤ M t := by unfold M X D h L; ring_nf; positivity
  have hd := D_pos ht
  have hh' : 0 ≤ H (t + h) := by unfold H F G a b h; ring_nf; positivity
  have hp : 0 ≤ P (t + h) / Q (t + h) := by unfold Q P; positivity
  have he : 0 ≤ E := by norm_num [E]
  calc
    p t ≤ exp (a * t) * (J t + M t / D t ^ 3 * (E * (P (t + h) / Q (t + h)))) :=
      mul_le_mul_of_nonneg_left (rational ht) (exp_pos _).le
    _ = exp (a * t) * E * H (t + h) - m t + M t / D t ^ 3 *
        (exp (a * t) * E * (P (t + h) / Q (t + h))) := by unfold m J; ring
    _ ≤ _ := add_le_add (sub_le_sub (mul_le_mul_of_nonneg_right hh hh') le_rfl)
      (mul_le_mul (ratio ht) (mul_le_mul_of_nonneg_right hh hp) (by positivity)
        (div_nonneg (exp_pos _).le (exp_pos _).le))

private lemma terminal : weight L (1 + (↑(30000 : ℕ) * h)) * p (↑(30000 : ℕ) * h) ≤ 0.000001 := by
  unfold weight p
  rw [← mul_assoc, ← exp_add]
  have hr : P (↑(30000 : ℕ) * h) / Q (↑(30000 : ℕ) * h) ≤ 100 := by norm_num [P, Q, h]
  have hl : exp ( - (1 + ↑(30000 : ℕ) * h - 1) ^ 2 / (1 + ↑(30000 : ℕ) * h) * L +
      a * (↑(30000 : ℕ) * h)) ≤ exp ( - (↑(20 : ℕ) : ℝ)) := by
    rw [exp_le_exp]
    norm_num [L, h, a]
  refine le_trans (mul_le_mul hl hr (by norm_num [P, Q, h]) (exp_pos _).le) ?_
  rw [exp_neg, ← exp_one_pow, inv_mul_le_iff₀ (by positivity)]
  grw [← exp_one_gt_d9]
  norm_num

private lemma failure : 121.036 < coefficient 100000 L := by
  have hb := mesh_lower 100000 30000 L h (by norm_num [L]) (by norm_num [h])
    (by decide) (by decide) m p (fun h₁ _ ↦ lower_step h₁)
    (fun h₁ h₂ ↦ density_lower h₁ (h₂.trans (by norm_num [h])))
  have hi : m 0 + p 0 = 60.5180021228 := by norm_num [m, H, F, G, p, P, Q]
  rw [hi] at hb
  have hs : 60.518001 ≤ ∑ i ∈ range 100000, term 100000 L i := by
    linarith only [hb, terminal]
  unfold coefficient
  refine lt_of_lt_of_le ?_ (add_le_add_left (add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_left hs (by norm_num)) _) _) _)
  norm_num

end Original

open Original in
theorem challenge_coefficient_failure : coefficient_failure := by
  have he : exp 1 ≤ √(200000 / 5.5666305) :=
    exp_one_lt_d9.le.trans (le_sqrt_of_sq_le (by norm_num))
  have hlo : √(200000 / 5.5666305) ≤ L := by
    rw [sqrt_le_iff]
    norm_num [L]
  exact lt_of_lt_of_le failure
    (challenge_coefficient_antitone 100000 (by decide) he (he.trans hlo) hlo)

end FKSAsymptotic.v1
