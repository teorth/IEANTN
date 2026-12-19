/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Certified rational bounds on `Real.log` and `Real.exp`

Pure kernel-checked rational bounds (zero `native_decide`) via the series
`log((1+u)/(1-u)) = 2(u + u³/3 + u⁵/5 + ...)` for `0 ≤ u < 1` and Taylor bounds for `exp(1/16)`.
-/

open Real

namespace ButheNumericsRiemannPi.v1.Dev

/-- Scale factor `S = 10⁹` for integer-scaled rational enclosures. -/
def SCALE : ℕ := 1000000000

theorem SCALE_pos : (0 : ℝ) < (SCALE : ℝ) := by norm_num [SCALE]

/-- Ceiling integer division `⌈a / b⌉`. -/
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

theorem floorDiv_le_real (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

theorem real_le_ceilDiv (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((ceilDiv a b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have h1 : a ≤ (a + b - 1) / b * b := by
    have hdiv := Nat.div_add_mod (a + b - 1) b
    have hmod : (a + b - 1) % b < b := Nat.mod_lt _ hb
    have hmul : b * ((a + b - 1) / b) = (a + b - 1) / b * b := Nat.mul_comm _ _
    omega
  exact_mod_cast h1

private theorem hasDerivAt_log_ratio {t : ℝ} (ht0 : -1 < t) (ht1 : t < 1) :
    HasDerivAt (fun s : ℝ ↦ log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
  have h1p : 0 < 1 + t := by linarith
  have h1m : 0 < 1 - t := by linarith
  have hq : 0 < (1 + t) / (1 - t) := div_pos h1p h1m
  have ha : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
  have hb : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  have hd1 : HasDerivAt (fun s : ℝ ↦ (1 + s) / (1 - s)) (2 / (1 - t) ^ 2) t := by
    refine (ha.div hb h1m.ne').congr_deriv ?_
    field_simp [h1m.ne']
    ring
  refine (hd1.log hq.ne').congr_deriv ?_
  have hne3 : 1 - t ^ 2 ≠ 0 := by nlinarith
  field_simp [h1p.ne', h1m.ne', hne3]
  ring

private theorem mono_nonneg_of_hasDerivAt {u : ℝ} (hu0 : 0 ≤ u) {f f' : ℝ → ℝ}
    (hf0 : f 0 = 0)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt f (f' t) t)
    (hnn : ∀ t ∈ Set.Ioo (0 : ℝ) u, 0 ≤ f' t) : 0 ≤ f u := by
  have hmono : MonotoneOn f (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · exact fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hd t (Set.Ioo_subset_Icc_self ht)).deriv]
      exact hnn t ht
  have := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  linarith

/-- Lower bound `2(u + u³/3) ≤ log((1+u)/(1-u))` for `0 ≤ u < 1`. -/
theorem log_one_add_div_one_sub_ge_3 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * (u + u ^ 3 / 3) ≤ log ((1 + u) / (1 - u)) := by
  have h := mono_nonneg_of_hasDerivAt hu0
    (f := fun t ↦ log ((1 + t) / (1 - t)) - 2 * (t + t ^ 3 / 3))
    (f' := fun t ↦ 2 * t ^ 4 / (1 - t ^ 2))
    (by simp)
    (fun t ht ↦ by
      have ht1 : t < 1 := lt_of_le_of_lt ht.2 hu1
      have hdlog := hasDerivAt_log_ratio (by linarith [ht.1]) ht1
      have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
        refine ((hasDerivAt_pow 3 t).div_const (3 : ℝ)).congr_deriv ?_
        ring
      have hdpoly : HasDerivAt (fun s : ℝ ↦ 2 * (s + s ^ 3 / 3)) (2 * (1 + t ^ 2)) t := by
        simpa using ((hasDerivAt_id t).add h3).const_mul (2 : ℝ)
      refine (hdlog.sub hdpoly).congr_deriv ?_
      have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1]
      field_simp [hne]
      ring)
    (fun t ht ↦ by
      have ht1 : t < 1 := lt_of_lt_of_le ht.2 hu1.le
      have : 0 < 1 - t ^ 2 := by nlinarith [ht.1]
      positivity)
  linarith

/-- Lower bound `2(u + u³/3 + u⁵/5) ≤ log((1+u)/(1-u))` for `0 ≤ u < 1`. -/
theorem log_one_add_div_one_sub_ge_5 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * (u + u ^ 3 / 3 + u ^ 5 / 5) ≤ log ((1 + u) / (1 - u)) := by
  have h := mono_nonneg_of_hasDerivAt hu0
    (f := fun t ↦ log ((1 + t) / (1 - t)) - 2 * (t + t ^ 3 / 3 + t ^ 5 / 5))
    (f' := fun t ↦ 2 * t ^ 6 / (1 - t ^ 2))
    (by simp)
    (fun t ht ↦ by
      have ht1 : t < 1 := lt_of_le_of_lt ht.2 hu1
      have hdlog := hasDerivAt_log_ratio (by linarith [ht.1]) ht1
      have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
        refine ((hasDerivAt_pow 3 t).div_const (3 : ℝ)).congr_deriv ?_; ring
      have h5 : HasDerivAt (fun s : ℝ ↦ s ^ 5 / 5) (t ^ 4) t := by
        refine ((hasDerivAt_pow 5 t).div_const (5 : ℝ)).congr_deriv ?_; ring
      have hdpoly : HasDerivAt (fun s : ℝ ↦ 2 * (s + s ^ 3 / 3 + s ^ 5 / 5))
          (2 * (1 + t ^ 2 + t ^ 4)) t := by
        simpa using (((hasDerivAt_id t).add h3).add h5).const_mul (2 : ℝ)
      refine (hdlog.sub hdpoly).congr_deriv ?_
      have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1]
      field_simp [hne]; ring)
    (fun t ht ↦ by
      have ht1 : t < 1 := lt_of_lt_of_le ht.2 hu1.le
      have : 0 < 1 - t ^ 2 := by nlinarith [ht.1]
      positivity)
  linarith

/-- Upper bound `log((1+u)/(1-u)) ≤ 2(u + u³/3 + u⁵/(5(1-u²)))` for `0 ≤ u < 1`. -/
theorem log_one_add_div_one_sub_le_5 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    log ((1 + u) / (1 - u)) ≤ 2 * (u + u ^ 3 / 3 + u ^ 5 / (5 * (1 - u ^ 2))) := by
  have h := mono_nonneg_of_hasDerivAt hu0
    (f := fun t ↦ 2 * (t + t ^ 3 / 3 + t ^ 5 / (5 * (1 - t ^ 2))) - log ((1 + t) / (1 - t)))
    (f' := fun t ↦ 4 * t ^ 6 / (5 * (1 - t ^ 2) ^ 2))
    (by simp)
    (fun t ht ↦ by
      have ht1 : t < 1 := lt_of_le_of_lt ht.2 hu1
      have h1m2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1]
      have hdlog := hasDerivAt_log_ratio (by linarith [ht.1]) ht1
      have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
        refine ((hasDerivAt_pow 3 t).div_const (3 : ℝ)).congr_deriv ?_; ring
      have hden : HasDerivAt (fun s : ℝ ↦ 5 * (1 - s ^ 2)) (-10 * t) t := by
        have hsq : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t := by
          refine ((hasDerivAt_pow 2 t).const_sub (1 : ℝ)).congr_deriv ?_; ring
        refine (hsq.const_mul (5 : ℝ)).congr_deriv ?_; ring
      have h5 := (hasDerivAt_pow 5 t).div hden (by positivity)
      have hdpoly := (((hasDerivAt_id t).add h3).add h5).const_mul (2 : ℝ)
      refine (hdpoly.sub hdlog).congr_deriv ?_
      field_simp [h1m2.ne']
      ring)
    (fun t ht ↦ by
      have ht1 : t < 1 := lt_of_lt_of_le ht.2 hu1.le
      have : 0 < 1 - t ^ 2 := by nlinarith [ht.1]
      positivity)
  linarith

/-- Upper bound `log((1+u)/(1-u)) ≤ 2(u + u³/3 + u⁵/5 + u⁷/(7(1-u²)))` for `0 ≤ u < 1`. -/
theorem log_one_add_div_one_sub_le_7 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    log ((1 + u) / (1 - u)) ≤
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / (7 * (1 - u ^ 2))) := by
  have h := mono_nonneg_of_hasDerivAt hu0
    (f := fun t ↦ 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - t ^ 2))) -
        log ((1 + t) / (1 - t)))
    (f' := fun t ↦ 4 * t ^ 8 / (7 * (1 - t ^ 2) ^ 2))
    (by simp)
    (fun t ht ↦ by
      have ht1 : t < 1 := lt_of_le_of_lt ht.2 hu1
      have h1m2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1]
      have hdlog := hasDerivAt_log_ratio (by linarith [ht.1]) ht1
      have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
        refine ((hasDerivAt_pow 3 t).div_const (3 : ℝ)).congr_deriv ?_; ring
      have h5 : HasDerivAt (fun s : ℝ ↦ s ^ 5 / 5) (t ^ 4) t := by
        refine ((hasDerivAt_pow 5 t).div_const (5 : ℝ)).congr_deriv ?_; ring
      have hden : HasDerivAt (fun s : ℝ ↦ 7 * (1 - s ^ 2)) (-14 * t) t := by
        have hsq : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t := by
          refine ((hasDerivAt_pow 2 t).const_sub (1 : ℝ)).congr_deriv ?_; ring
        refine (hsq.const_mul (7 : ℝ)).congr_deriv ?_; ring
      have h7 := (hasDerivAt_pow 7 t).div hden (by positivity)
      have hdpoly := ((((hasDerivAt_id t).add h3).add h5).add h7).const_mul (2 : ℝ)
      refine (hdpoly.sub hdlog).congr_deriv ?_
      field_simp [h1m2.ne']
      ring)
    (fun t ht ↦ by
      have ht1 : t < 1 := lt_of_lt_of_le ht.2 hu1.le
      have : 0 < 1 - t ^ 2 := by nlinarith [ht.1]
      positivity)
  linarith

/-- Lower and upper bounds on `log (a / b)` for positive integers `b ≤ a`. -/
theorem log_div_nat_bounds {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) :
    let num : ℝ := (a : ℝ) - (b : ℝ)
    let den : ℝ := (a : ℝ) + (b : ℝ)
    2 * (num / den) + 2 * (num / den) ^ 3 / 3 + 2 * (num / den) ^ 5 / 5 ≤
      log ((a : ℝ) / (b : ℝ)) ∧
    log ((a : ℝ) / (b : ℝ)) ≤
      2 * (num / den) + 2 * (num / den) ^ 3 / 3 + 2 * (num / den) ^ 5 / 5 +
        num ^ 7 / (14 * den ^ 5 * (a : ℝ) * (b : ℝ)) := by
  intro num den
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have ha' : (0 : ℝ) < a := by exact_mod_cast lt_of_lt_of_le hb hba
  have hba' : (b : ℝ) ≤ a := by exact_mod_cast hba
  have hden : 0 < den := by dsimp [den]; linarith
  have hu0 : 0 ≤ num / den := div_nonneg (by dsimp [num]; linarith) hden.le
  have hu1 : num / den < 1 := by
    rw [div_lt_one hden]; dsimp [num, den]; linarith
  have hratio : (1 + num / den) / (1 - num / den) = (a : ℝ) / (b : ℝ) := by
    dsimp [num, den]
    have hne : (a : ℝ) + b ≠ 0 := by linarith
    field_simp [hne, hb'.ne']
    ring
  have hlo := log_one_add_div_one_sub_ge_5 hu0 hu1
  have hhi := log_one_add_div_one_sub_le_7 hu0 hu1
  rw [hratio] at hlo hhi
  refine ⟨by linarith, ?_⟩
  have hterm : 2 * ((num / den) ^ 7 / (7 * (1 - (num / den) ^ 2))) =
      num ^ 7 / (14 * den ^ 5 * (a : ℝ) * (b : ℝ)) := by
    have h1m : 1 - (num / den) ^ 2 = 4 * (a : ℝ) * b / den ^ 2 := by
      dsimp [num, den]; field_simp [hden.ne']; ring
    rw [h1m]
    field_simp [hden.ne', ha'.ne', hb'.ne']
    ring
  linarith

theorem log_two_scaled_lo : (693147180 : ℝ) / SCALE ≤ log 2 := by
  have := Real.log_two_gt_d9
  norm_num [SCALE] at this ⊢
  linarith

theorem log_two_scaled_hi : log 2 ≤ (693147181 : ℝ) / SCALE := by
  have := Real.log_two_lt_d9
  norm_num [SCALE] at this ⊢
  linarith

/-- Halving loop to reduce `a / b` into `[1, 2]` before evaluating `log (a / b)`. -/
def logRatAux (a b r : ℕ) (fuel : ℕ) : ℕ × ℕ :=
  match fuel with
  | 0 => (r * 693147180, r * 693147181)
  | fuel' + 1 =>
    if a > 2 * b then
      logRatAux a (2 * b) (r + 1) fuel'
    else
      let num := a - b
      let den := a + b
      let lo := r * 693147180 +
        (2 * SCALE * num) / den +
        (2 * SCALE * num ^ 3) / (3 * den ^ 3) +
        (2 * SCALE * num ^ 5) / (5 * den ^ 5)
      let hi := r * 693147181 +
        ceilDiv (2 * SCALE * num) den +
        ceilDiv (2 * SCALE * num ^ 3) (3 * den ^ 3) +
        ceilDiv (2 * SCALE * num ^ 5) (5 * den ^ 5) +
        ceilDiv (SCALE * num ^ 7) (14 * den ^ 5 * a * b)
      (lo, hi)

/-- Computable `SCALE`-scaled enclosure `(lo, hi)` for `log (a / b)` when `0 < b ≤ a`. -/
def logRat (a b : ℕ) : ℕ × ℕ := logRatAux a b 0 32

theorem logRatAux_spec : ∀ fuel a b r : ℕ, 0 < b → b ≤ a → a ≤ 2 ^ fuel * b →
    ((logRatAux a b r fuel).1 : ℝ) / SCALE ≤ r * log 2 + log ((a : ℝ) / (b : ℝ)) ∧
    r * log 2 + log ((a : ℝ) / (b : ℝ)) ≤ ((logRatAux a b r fuel).2 : ℝ) / SCALE := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b r hb hba hle
    have hab : a = b := by simp at hle; omega
    subst hab
    simp only [logRatAux]
    have hlog1 : log ((a : ℝ) / (a : ℝ)) = 0 := by
      rw [div_self (by exact_mod_cast hb.ne'), log_one]
    rw [hlog1, add_zero]
    have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hlo := mul_le_mul_of_nonneg_left log_two_scaled_lo hr
    have hhi := mul_le_mul_of_nonneg_left log_two_scaled_hi hr
    push_cast
    exact ⟨by linarith [show (r : ℝ) * ((693147180 : ℝ) / SCALE) = (r : ℝ) * 693147180 / SCALE by ring],
           by linarith [show (r : ℝ) * ((693147181 : ℝ) / SCALE) = (r : ℝ) * 693147181 / SCALE by ring]⟩
  | succ fuel' ih =>
    intro a b r hb hba hle
    simp only [logRatAux]
    split_ifs with hgt
    · have hb2 : 0 < 2 * b := by omega
      have hba2 : 2 * b ≤ a := by omega
      have hle2 : a ≤ 2 ^ fuel' * (2 * b) := by
        rw [pow_succ'] at hle
        linarith
      have hrec := ih a (2 * b) (r + 1) hb2 hba2 hle2
      have hlog_eq : ((r + 1 : ℕ) : ℝ) * log 2 + log ((a : ℝ) / ((2 * b : ℕ) : ℝ)) =
          (r : ℝ) * log 2 + log ((a : ℝ) / (b : ℝ)) := by
        have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
        have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
        push_cast
        rw [show (a : ℝ) / (2 * (b : ℝ)) = ((a : ℝ) / (b : ℝ)) / 2 by ring,
            log_div (div_ne_zero ha0 hb0) (by norm_num)]
        ring
      rwa [hlog_eq] at hrec
    · have hS := SCALE_pos
      have ha_pos : 0 < a := lt_of_lt_of_le hb hba
      have hden_pos : 0 < a + b := by omega
      have h3den : 0 < 3 * (a + b) ^ 3 := by positivity
      have h5den : 0 < 5 * (a + b) ^ 5 := by positivity
      have h14den : 0 < 14 * (a + b) ^ 5 * a * b := by positivity
      have ⟨hb_lo, hb_hi⟩ := log_div_nat_bounds hb hba
      have hnum_cast : ((a - b : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) := Nat.cast_sub hba
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have hd1 := floorDiv_le_real (2 * SCALE * (a - b)) (a + b) hden_pos
      have hd3 := floorDiv_le_real (2 * SCALE * (a - b) ^ 3) (3 * (a + b) ^ 3) h3den
      have hd5 := floorDiv_le_real (2 * SCALE * (a - b) ^ 5) (5 * (a + b) ^ 5) h5den
      have hc1 := real_le_ceilDiv (2 * SCALE * (a - b)) (a + b) hden_pos
      have hc3 := real_le_ceilDiv (2 * SCALE * (a - b) ^ 3) (3 * (a + b) ^ 3) h3den
      have hc5 := real_le_ceilDiv (2 * SCALE * (a - b) ^ 5) (5 * (a + b) ^ 5) h5den
      have hc7 := real_le_ceilDiv (SCALE * (a - b) ^ 7) (14 * (a + b) ^ 5 * a * b) h14den
      have hden_ne : ((a : ℝ) + b) ≠ 0 := by positivity
      have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast ha_pos.ne'
      have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
      constructor
      · rw [div_le_iff₀ hS]
        push_cast [hnum_cast] at hd1 hd3 hd5 ⊢
        have h2lo' : (r : ℝ) * 693147180 ≤ (r : ℝ) * log 2 * SCALE := by
          have := (div_le_iff₀ hS).mp log_two_scaled_lo
          nlinarith
        have hsc : (2 * (((a : ℝ) - b) / ((a : ℝ) + b)) +
            2 * (((a : ℝ) - b) / ((a : ℝ) + b)) ^ 3 / 3 +
            2 * (((a : ℝ) - b) / ((a : ℝ) + b)) ^ 5 / 5) * SCALE =
            2 * SCALE * ((a : ℝ) - b) / ((a : ℝ) + b) +
            2 * SCALE * ((a : ℝ) - b) ^ 3 / (3 * ((a : ℝ) + b) ^ 3) +
            2 * SCALE * ((a : ℝ) - b) ^ 5 / (5 * ((a : ℝ) + b) ^ 5) := by
          field_simp [hden_ne]
        nlinarith [mul_le_mul_of_nonneg_right hb_lo hS.le]
      · rw [le_div_iff₀ hS]
        push_cast [hnum_cast] at hc1 hc3 hc5 hc7 ⊢
        have h2hi' : (r : ℝ) * log 2 * SCALE ≤ (r : ℝ) * 693147181 := by
          have := (le_div_iff₀ hS).mp log_two_scaled_hi
          nlinarith
        have hsc : (2 * (((a : ℝ) - b) / ((a : ℝ) + b)) +
            2 * (((a : ℝ) - b) / ((a : ℝ) + b)) ^ 3 / 3 +
            2 * (((a : ℝ) - b) / ((a : ℝ) + b)) ^ 5 / 5 +
            ((a : ℝ) - b) ^ 7 / (14 * ((a : ℝ) + b) ^ 5 * a * b)) * SCALE =
            2 * SCALE * ((a : ℝ) - b) / ((a : ℝ) + b) +
            2 * SCALE * ((a : ℝ) - b) ^ 3 / (3 * ((a : ℝ) + b) ^ 3) +
            2 * SCALE * ((a : ℝ) - b) ^ 5 / (5 * ((a : ℝ) + b) ^ 5) +
            SCALE * ((a : ℝ) - b) ^ 7 / (14 * ((a : ℝ) + b) ^ 5 * a * b) := by
          field_simp [hden_ne, ha_ne, hb_ne]
        nlinarith [mul_le_mul_of_nonneg_right hb_hi hS.le]

theorem logRat_spec {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) (hle : a ≤ 2 ^ 32 * b) :
    ((logRat a b).1 : ℝ) / SCALE ≤ log ((a : ℝ) / (b : ℝ)) ∧
    log ((a : ℝ) / (b : ℝ)) ≤ ((logRat a b).2 : ℝ) / SCALE := by
  have h := logRatAux_spec 32 a b 0 hb hba hle
  simpa [logRat] using h

/-- Integer step lower bound for `log (n + 1) - log n` (`n ≥ 1`). -/
def logStepLo (n : ℕ) : ℕ :=
  let m := 2 * n + 1
  (2 * SCALE) / m + (2 * SCALE) / (3 * m ^ 3)

/-- Integer step upper bound for `log (n + 1) - log n` (`n ≥ 1`). -/
def logStepHi (n : ℕ) : ℕ :=
  let m := 2 * n + 1
  ceilDiv (2 * SCALE) m + ceilDiv (2 * SCALE) (3 * m ^ 3) +
    ceilDiv SCALE (10 * n * (n + 1) * m ^ 3)

theorem logStep_spec {n : ℕ} (hn : 1 ≤ n) :
    (logStepLo n : ℝ) / SCALE ≤ log ((n + 1 : ℕ) : ℝ) - log (n : ℝ) ∧
    log ((n + 1 : ℕ) : ℝ) - log (n : ℝ) ≤ (logStepHi n : ℝ) / SCALE := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by exact_mod_cast (show 0 < n + 1 by omega)
  have hdiff : log ((n + 1 : ℕ) : ℝ) - log (n : ℝ) =
      log ((1 + 1 / (2 * (n : ℝ) + 1)) / (1 - 1 / (2 * (n : ℝ) + 1))) := by
    rw [← log_div hn1.ne' hn0.ne']
    congr 1
    push_cast
    have hm : (2 * (n : ℝ) + 1) ≠ 0 := by linarith
    field_simp [hm, hn0.ne']
    ring
  rw [hdiff]
  set u : ℝ := 1 / (2 * (n : ℝ) + 1)
  have hm_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by linarith
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u < 1 := by
    rw [div_lt_one hm_pos]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlo := log_one_add_div_one_sub_ge_3 hu0 hu1
  have hhi := log_one_add_div_one_sub_le_5 hu0 hu1
  have hS := SCALE_pos
  have hm_nat : 0 < 2 * n + 1 := by omega
  have h3m_nat : 0 < 3 * (2 * n + 1) ^ 3 := by positivity
  have h10_nat : 0 < 10 * n * (n + 1) * (2 * n + 1) ^ 3 := by positivity
  have hd1 := floorDiv_le_real (2 * SCALE) (2 * n + 1) hm_nat
  have hd3 := floorDiv_le_real (2 * SCALE) (3 * (2 * n + 1) ^ 3) h3m_nat
  have hc1 := real_le_ceilDiv (2 * SCALE) (2 * n + 1) hm_nat
  have hc3 := real_le_ceilDiv (2 * SCALE) (3 * (2 * n + 1) ^ 3) h3m_nat
  have hc5 := real_le_ceilDiv SCALE (10 * n * (n + 1) * (2 * n + 1) ^ 3) h10_nat
  constructor
  · rw [div_le_iff₀ hS]
    simp only [logStepLo]
    push_cast at hd1 hd3 ⊢
    have hsc : 2 * (u + u ^ 3 / 3) * SCALE =
        2 * SCALE / (2 * (n : ℝ) + 1) + 2 * SCALE / (3 * (2 * (n : ℝ) + 1) ^ 3) := by
      dsimp [u]; field_simp [hm_pos.ne']
    nlinarith [mul_le_mul_of_nonneg_right hlo hS.le]
  · rw [le_div_iff₀ hS]
    simp only [logStepHi]
    push_cast at hc1 hc3 hc5 ⊢
    have h1mu : 1 - u ^ 2 = 4 * (n : ℝ) * ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) ^ 2 := by
      dsimp [u]; field_simp [hm_pos.ne']; ring
    have hsc : 2 * (u + u ^ 3 / 3 + u ^ 5 / (5 * (1 - u ^ 2))) * SCALE =
        2 * SCALE / (2 * (n : ℝ) + 1) + 2 * SCALE / (3 * (2 * (n : ℝ) + 1) ^ 3) +
          SCALE / (10 * (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) ^ 3) := by
      rw [h1mu]; dsimp [u]; field_simp [hm_pos.ne', hn0.ne', (by linarith : (n : ℝ) + 1 ≠ 0)]; ring
    nlinarith [mul_le_mul_of_nonneg_right hhi hS.le]

/-- Upper bound for `log (n + 1/2) - log n` (`n ≥ 1`). -/
def logHalfStepHi (n : ℕ) : ℕ :=
  let m := 4 * n + 1
  ceilDiv (2 * SCALE) m + ceilDiv SCALE (m ^ 3)

theorem logHalfStepHi_spec {n : ℕ} (hn : 1 ≤ n) :
    log ((n : ℝ) + 1 / 2) - log (n : ℝ) ≤ (logHalfStepHi n : ℝ) / SCALE := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnh : (0 : ℝ) < (n : ℝ) + 1 / 2 := by linarith
  have hdiff : log ((n : ℝ) + 1 / 2) - log (n : ℝ) =
      log ((1 + 1 / (4 * (n : ℝ) + 1)) / (1 - 1 / (4 * (n : ℝ) + 1))) := by
    rw [← log_div hnh.ne' hn0.ne']
    congr 1
    have hm : 4 * (n : ℝ) + 1 ≠ 0 := by linarith
    field_simp [hm, hn0.ne']
    ring
  rw [hdiff]
  set u : ℝ := 1 / (4 * (n : ℝ) + 1)
  have hm_pos : (0 : ℝ) < 4 * (n : ℝ) + 1 := by linarith
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u < 1 := by
    rw [div_lt_one hm_pos]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hhi := log_one_add_div_one_sub_le_5 hu0 hu1
  have hu_le : u ≤ 1 / 5 := by
    dsimp [u]
    rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 5)]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h1m : (24 : ℝ) / 25 ≤ 1 - u ^ 2 := by nlinarith
  have h5_le : 2 * (u ^ 3 / 3 + u ^ 5 / (5 * (1 - u ^ 2))) ≤ u ^ 3 := by
    have hu3 : 0 ≤ u ^ 3 := by positivity
    have hfrac : u ^ 2 / (5 * (1 - u ^ 2)) ≤ 1 / 6 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    have hrem : 2 * (u ^ 5 / (5 * (1 - u ^ 2))) ≤ u ^ 3 / 3 := by
      calc 2 * (u ^ 5 / (5 * (1 - u ^ 2)))
          = 2 * (u ^ 3 * (u ^ 2 / (5 * (1 - u ^ 2)))) := by ring
        _ ≤ 2 * (u ^ 3 * (1 / 6)) := by gcongr
        _ = u ^ 3 / 3 := by ring
    linarith
  have hbound : log ((1 + u) / (1 - u)) ≤ 2 * u + u ^ 3 := by linarith
  have hS := SCALE_pos
  have hc1 := real_le_ceilDiv (2 * SCALE) (4 * n + 1) (by omega)
  have hc3 := real_le_ceilDiv SCALE ((4 * n + 1) ^ 3) (by positivity)
  rw [le_div_iff₀ hS]
  simp only [logHalfStepHi]
  push_cast at hc1 hc3 ⊢
  have hsc : (2 * u + u ^ 3) * SCALE =
      2 * SCALE / (4 * (n : ℝ) + 1) + SCALE / (4 * (n : ℝ) + 1) ^ 3 := by
    dsimp [u]; field_simp [hm_pos.ne']
  nlinarith [mul_le_mul_of_nonneg_right hbound hS.le]

/-- Certified `10⁹`-scaled bounds on `exp (1 / 16)`. -/
theorem exp_one_sixteenth_bounds :
    (1064494458 : ℝ) / SCALE ≤ exp (1 / 16) ∧
    exp (1 / 16) ≤ (1064494459 : ℝ) / SCALE := by
  have h := Real.exp_bound (x := (1 : ℝ) / 16) (n := 6) (by norm_num) (by norm_num)
  rw [abs_le] at h
  norm_num [Finset.sum_range_succ, Nat.factorial, SCALE] at h ⊢
  constructor <;> linarith

end ButheNumericsRiemannPi.v1.Dev
