/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Certified pure-`Nat` bounds for `Real.log` and `Real.sqrt`

Provides self-contained, call-by-value kernel-checkable integer functions `logLoNat`, `logHiNat`
(at scale `10^7`, accuracy `≤ 1.5e-5` for every `1 ≤ n < 2^32`) and `sqrtLoNat`, `sqrtHiNat`
(at scale `10^3`, exact for `n ≤ 10^7`), avoiding `WellFounded.fix` (`Nat.log2`, `Nat.sqrt`) for
fast kernel reduction under `decide +kernel`.
-/

namespace ButheNumericsPiSol

open Real

/-- Call-by-value forcing combinator for fast kernel reduction. -/
def forceNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

theorem forceNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  cases n <;> rfl

/-- Fixed-point scale `10^7` for rational `log` bounds. -/
def LOG_SCALE : ℕ := 10000000

/-- Fixed-point scale `10^3` for rational `sqrt` bounds. -/
def SQRT_SCALE : ℕ := 1000

/-- Branchless structural `floor(log₂ n)` for `1 ≤ n < 2^32` (zero `WellFounded.fix`). -/
def log2Fast (n : ℕ) : ℕ :=
  let k1 := match Nat.ble 65536 n with | true => 16 | false => 0
  let x1 := match Nat.ble 65536 n with | true => n / 65536 | false => n
  forceNat x1 fun x1 ↦
  let k2 := match Nat.ble 256 x1 with | true => k1 + 8 | false => k1
  let x2 := match Nat.ble 256 x1 with | true => x1 / 256 | false => x1
  forceNat x2 fun x2 ↦
  let k3 := match Nat.ble 16 x2 with | true => k2 + 4 | false => k2
  let x3 := match Nat.ble 16 x2 with | true => x2 / 16 | false => x2
  forceNat x3 fun x3 ↦
  let k4 := match Nat.ble 4 x3 with | true => k3 + 2 | false => k3
  let x4 := match Nat.ble 4 x3 with | true => x3 / 4 | false => x3
  forceNat x4 fun x4 ↦
  match Nat.ble 2 x4 with | true => k4 + 1 | false => k4

lemma ble_false_iff (a b : ℕ) : Nat.ble a b = false ↔ b < a := by
  rw [← Bool.not_eq_true, Nat.ble_eq]; omega

theorem log2Fast_spec {n : ℕ} (hn1 : 1 ≤ n) (hn_hi : n < 4294967296) :
    2 ^ log2Fast n ≤ n ∧ n < 2 ^ (log2Fast n + 1) := by
  unfold log2Fast
  simp only [forceNat_eq]
  cases h1 : Nat.ble 65536 n <;> simp only
  all_goals
    try (have h1' : 65536 ≤ n := Nat.ble_eq.mp h1)
    try (have h1' : n < 65536 := (ble_false_iff _ _).mp h1)
    cases h2 : Nat.ble 256 _ <;> simp only
  all_goals
    try (have h2' := Nat.ble_eq.mp h2)
    try (have h2' := (ble_false_iff _ _).mp h2)
    cases h3 : Nat.ble 16 _ <;> simp only
  all_goals
    try (have h3' := Nat.ble_eq.mp h3)
    try (have h3' := (ble_false_iff _ _).mp h3)
    cases h4 : Nat.ble 4 _ <;> simp only
  all_goals
    try (have h4' := Nat.ble_eq.mp h4)
    try (have h4' := (ble_false_iff _ _).mp h4)
    cases h5 : Nat.ble 2 _ <;> simp only
  all_goals
    try (have h5' := Nat.ble_eq.mp h5)
    try (have h5' := (ble_false_iff _ _).mp h5)
    omega

/-- `floor(x * y / LOG_SCALE)`. -/
def mulLo (x y : ℕ) : ℕ := (x * y) / LOG_SCALE

/-- `ceil(x * y / LOG_SCALE)`. -/
def mulHi (x y : ℕ) : ℕ := (x * y + LOG_SCALE - 1) / LOG_SCALE

/-- Certified lower bound for `10^7 * Real.log n` (`1 ≤ n < 2^32`). -/
def logLoNat (n : ℕ) : ℕ :=
  forceNat (log2Fast n) fun k ↦
  forceNat (2 ^ k) fun p2 ↦
  forceNat (n - p2) fun a ↦
  forceNat (n + p2) fun b ↦
  forceNat ((a * LOG_SCALE) / b) fun tLo ↦
  forceNat (mulLo tLo tLo) fun t2Lo ↦
  forceNat (mulLo tLo t2Lo) fun t3Lo ↦
  forceNat (mulLo t3Lo t2Lo) fun t5Lo ↦
  forceNat (mulLo t5Lo t2Lo) fun t7Lo ↦
  k * 6931471 + 2 * tLo + (2 * t3Lo) / 3 + (2 * t5Lo) / 5 + (2 * t7Lo) / 7

/-- Certified upper bound for `10^7 * Real.log n` (`1 ≤ n < 2^32`). -/
def logHiNat (n : ℕ) : ℕ :=
  forceNat (log2Fast n) fun k ↦
  forceNat (2 ^ k) fun p2 ↦
  forceNat (n - p2) fun a ↦
  forceNat (n + p2) fun b ↦
  forceNat ((a * LOG_SCALE + b - 1) / b) fun tHi ↦
  forceNat (mulHi tHi tHi) fun t2Hi ↦
  forceNat (mulHi tHi t2Hi) fun t3Hi ↦
  forceNat (mulHi t3Hi t2Hi) fun t5Hi ↦
  forceNat (mulHi t5Hi t2Hi) fun t7Hi ↦
  forceNat (mulHi t7Hi t2Hi) fun t9Hi ↦
  k * 6931472 + 2 * tHi + (2 * t3Hi + 2) / 3 + (2 * t5Hi + 4) / 5 + (2 * t7Hi + 6) / 7 +
    (t9Hi + 3) / 4

/-- Structural binary-search integer square root (zero `WellFounded.fix`). -/
def isqrtAux (x lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | fuel + 1 =>
      forceNat lo fun lo ↦
      forceNat hi fun hi ↦
      forceNat ((lo + hi + 1) / 2) fun mid ↦
      match Nat.ble (mid * mid) x with
      | true => isqrtAux x mid hi fuel
      | false => isqrtAux x lo (mid - 1) fuel

/-- Exact integer square root for all `x < 4194304^2 = 17592186044416`. -/
def isqrtFast (x : ℕ) : ℕ := isqrtAux x 0 4194303 22

private theorem isqrtAux_spec (x : ℕ) :
    ∀ (fuel lo hi : ℕ), lo * lo ≤ x → x < (hi + 1) * (hi + 1) → hi - lo < 2 ^ fuel →
      let r := isqrtAux x lo hi fuel
      r * r ≤ x ∧ x < (r + 1) * (r + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hlo hhi hgap
    simp only [Nat.pow_zero] at hgap
    have heq : hi ≤ lo := by omega
    have hhi' : x < (lo + 1) * (lo + 1) := by
      have : (hi + 1) * (hi + 1) ≤ (lo + 1) * (lo + 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    exact ⟨hlo, hhi'⟩
  | succ fuel ih =>
    intro lo hi hlo hhi hgap
    unfold isqrtAux
    simp only [forceNat_eq]
    set mid := (lo + hi + 1) / 2
    have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
    cases hcmp : Nat.ble (mid * mid) x
    · simp only
      have hlt : x < mid * mid := (ble_false_iff _ _).mp hcmp
      have hmid_pos : 1 ≤ mid := by
        by_contra h0
        have : mid = 0 := by omega
        rw [this] at hlt; omega
      have hhi' : x < (mid - 1 + 1) * (mid - 1 + 1) := by
        have : mid - 1 + 1 = mid := by omega
        rwa [this]
      exact ih lo (mid - 1) hlo hhi' (by omega)
    · simp only
      have hle : mid * mid ≤ x := Nat.ble_eq.mp hcmp
      exact ih mid hi hle hhi (by omega)

theorem isqrtFast_spec {x : ℕ} (hx : x < 17592186044416) :
    isqrtFast x * isqrtFast x ≤ x ∧ x < (isqrtFast x + 1) * (isqrtFast x + 1) :=
  isqrtAux_spec x 22 0 4194303 (by norm_num) (by norm_num at hx ⊢; omega) (by norm_num)

/-- Certified lower bound for `10^3 * Real.sqrt n` (`n ≤ 10^7`). -/
def sqrtLoNat (n : ℕ) : ℕ := isqrtFast (n * 1000000)

/-- Certified upper bound for `10^3 * Real.sqrt n` (`n ≤ 10^7`). -/
def sqrtHiNat (n : ℕ) : ℕ :=
  forceNat (isqrtFast (n * 1000000)) fun s ↦
  match Nat.beq (s * s) (n * 1000000) with
  | true => s
  | false => s + 1

/-! ### Elementary `Nat` division-to-`ℝ` rounding lemmas -/

lemma nat_div_le_real_div (m d : ℕ) (hd : 0 < d) :
    ((m / d : ℕ) : ℝ) ≤ (m : ℝ) / (d : ℝ) := by
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [le_div_iff₀ hd']
  exact_mod_cast Nat.div_mul_le_self m d

lemma real_div_le_nat_ceil (m d : ℕ) (hd : 0 < d) :
    (m : ℝ) / (d : ℝ) ≤ (((m + d - 1) / d : ℕ) : ℝ) := by
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [div_le_iff₀ hd']
  have h : m ≤ ((m + d - 1) / d) * d := by
    have h1 := Nat.div_add_mod (m + d - 1) d
    have h2 : (m + d - 1) % d < d := Nat.mod_lt _ hd
    have h3 : m + d - 1 = ((m + d - 1) / d) * d + (m + d - 1) % d := by
      rw [mul_comm]; exact h1.symm
    omega
  exact_mod_cast h

lemma mulLo_le {x y : ℕ} {rx ry : ℝ}
    (hx : (x : ℝ) / (LOG_SCALE : ℝ) ≤ rx) (hy : (y : ℝ) / (LOG_SCALE : ℝ) ≤ ry) :
    ((mulLo x y : ℕ) : ℝ) / (LOG_SCALE : ℝ) ≤ rx * ry := by
  have hS : (0 : ℝ) < (LOG_SCALE : ℝ) := by norm_num [LOG_SCALE]
  have h1 : ((mulLo x y : ℕ) : ℝ) ≤ ((x * y : ℕ) : ℝ) / (LOG_SCALE : ℝ) :=
    nat_div_le_real_div (x * y) LOG_SCALE (by norm_num [LOG_SCALE])
  have h2 : ((mulLo x y : ℕ) : ℝ) / (LOG_SCALE : ℝ) ≤
      ((x : ℝ) / (LOG_SCALE : ℝ)) * ((y : ℝ) / (LOG_SCALE : ℝ)) := by
    rw [div_le_iff₀ hS]
    have : ((x * y : ℕ) : ℝ) / (LOG_SCALE : ℝ) =
        ((x : ℝ) / (LOG_SCALE : ℝ)) * ((y : ℝ) / (LOG_SCALE : ℝ)) * (LOG_SCALE : ℝ) := by
      push_cast; field_simp [hS.ne']
    linarith
  exact h2.trans (mul_le_mul hx hy (by positivity) (le_trans (by positivity) hx))

lemma le_mulHi {x y : ℕ} {rx ry : ℝ} (hrx : 0 ≤ rx) (hry : 0 ≤ ry)
    (hx : rx ≤ (x : ℝ) / (LOG_SCALE : ℝ)) (hy : ry ≤ (y : ℝ) / (LOG_SCALE : ℝ)) :
    rx * ry ≤ ((mulHi x y : ℕ) : ℝ) / (LOG_SCALE : ℝ) := by
  have hS : (0 : ℝ) < (LOG_SCALE : ℝ) := by norm_num [LOG_SCALE]
  have h1 : ((x * y : ℕ) : ℝ) / (LOG_SCALE : ℝ) ≤ ((mulHi x y : ℕ) : ℝ) :=
    real_div_le_nat_ceil (x * y) LOG_SCALE (by norm_num [LOG_SCALE])
  have h2 : ((x : ℝ) / (LOG_SCALE : ℝ)) * ((y : ℝ) / (LOG_SCALE : ℝ)) ≤
      ((mulHi x y : ℕ) : ℝ) / (LOG_SCALE : ℝ) := by
    rw [le_div_iff₀ hS]
    have : ((x : ℝ) / (LOG_SCALE : ℝ)) * ((y : ℝ) / (LOG_SCALE : ℝ)) * (LOG_SCALE : ℝ) =
        ((x * y : ℕ) : ℝ) / (LOG_SCALE : ℝ) := by
      push_cast; field_simp [hS.ne']
    linarith
  exact (mul_le_mul hx hy hry (le_trans hrx hx)).trans h2

/-! ### 4-term `atanh` bracket for `log ((1 + t) / (1 - t))` on `[0, 1 / 3]` -/

private lemma hasDerivAt_log_one_add_div_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasDerivAt (fun u : ℝ ↦ Real.log ((1 + u) / (1 - u))) (2 / (1 - x ^ 2)) x := by
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 - x := by linarith
  have hdiv : HasDerivAt (fun u : ℝ ↦ (1 + u) / (1 - u))
      ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) x :=
    ((hasDerivAt_id x).const_add 1).div ((hasDerivAt_id x).const_sub 1) h2.ne'
  have hlog : HasDerivAt (fun u : ℝ ↦ Real.log ((1 + u) / (1 - u)))
      (((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) / ((1 + x) / (1 - x))) x := by
    simpa [Function.comp_def] using hdiv.log (div_pos h1 h2).ne'
  refine hlog.congr_deriv ?_
  have h1x2 : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  rw [h1x2]
  field_simp [h1.ne', h2.ne']
  ring

private lemma hasDerivAt_atanh_poly4 (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7))
      (2 * (1 + x ^ 2 + x ^ 4 + x ^ 6)) x := by
  have h1 := hasDerivAt_id x
  have h3 := (hasDerivAt_pow 3 x).div_const (3 : ℝ)
  have h5 := (hasDerivAt_pow 5 x).div_const (5 : ℝ)
  have h7 := (hasDerivAt_pow 7 x).div_const (7 : ℝ)
  have hsum := (((h1.add h3).add h5).add h7).const_mul (2 : ℝ)
  exact hsum.congr_deriv (by ring)

lemma atanh2_bounds4 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) ≤ Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) ≤
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) + t ^ 9 / 4 := by
  have hdiff : ∀ x ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦ Real.log ((1 + u) / (1 - u)) -
        2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7))
        (2 * x ^ 8 / (1 - x ^ 2)) x := by
    intro x hx
    have hxlt : x < 1 := by linarith [hx.2]
    have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hxlt]
    have h := (hasDerivAt_log_one_add_div_one_sub hx.1 hxlt).sub (hasDerivAt_atanh_poly4 x)
    exact h.congr_deriv (by field_simp [h1x2]; ring)
  constructor
  · let g : ℝ → ℝ := fun u ↦ Real.log ((1 + u) / (1 - u)) -
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7)
    have hmono : MonotoneOn g (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
      · exact fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt
      · exact fun x hx ↦ (hdiff x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxm := interior_subset hx
        rw [(hdiff x hxm).deriv]
        have hxlt : x < 1 := by linarith [hxm.2]
        have hden : 0 < 1 - x ^ 2 := by nlinarith [hxm.1, hxlt]
        positivity
    have h0 : g 0 = 0 := by simp [g]
    have hle := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
    rw [h0] at hle
    dsimp [g] at hle
    linarith
  · let g : ℝ → ℝ := fun u ↦ 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7) + u ^ 9 / 4 -
      Real.log ((1 + u) / (1 - u))
    have hg : ∀ x ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt g (9 * x ^ 8 / 4 - 2 * x ^ 8 / (1 - x ^ 2)) x := by
      intro x hx
      have h9 : HasDerivAt (fun u : ℝ ↦ u ^ 9 / 4) (9 * x ^ 8 / 4) x := by
        simpa using (hasDerivAt_pow 9 x).div_const (4 : ℝ)
      have h := h9.sub (hdiff x hx)
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
        simp only [Pi.sub_apply, g]; ring)
    have hmono : MonotoneOn g (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
      · exact fun x hx ↦ (hg x hx).continuousAt.continuousWithinAt
      · exact fun x hx ↦ (hg x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxm := interior_subset hx
        rw [(hg x hxm).deriv]
        have hx13 : x ≤ 1 / 3 := le_trans hxm.2 ht1
        have hden : (8 : ℝ) / 9 ≤ 1 - x ^ 2 := by nlinarith [hxm.1, hx13]
        have hdenpos : 0 < 1 - x ^ 2 := by linarith
        have hquot : 2 * x ^ 8 / (1 - x ^ 2) ≤ 9 * x ^ 8 / 4 := by
          rw [div_le_iff₀ hdenpos]
          have hx8 : 0 ≤ x ^ 8 := by positivity
          nlinarith
        linarith
    have h0 : g 0 = 0 := by simp [g]
    have hle := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
    rw [h0] at hle
    dsimp [g] at hle
    linarith

/-! ### Soundness of `logLoNat`, `logHiNat`, `sqrtLoNat`, `sqrtHiNat` -/

theorem log_bounds_of_pos {n : ℕ} (hn : 1 ≤ n) (hn_hi : n < 4294967296 := by omega) :
    ((logLoNat n : ℕ) : ℝ) / (LOG_SCALE : ℝ) ≤ Real.log (n : ℝ) ∧
    Real.log (n : ℝ) ≤ ((logHiNat n : ℕ) : ℝ) / (LOG_SCALE : ℝ) := by
  set k := log2Fast n
  set p2 := 2 ^ k
  have hspec := log2Fast_spec hn hn_hi
  have hp2_pos : 0 < p2 := Nat.two_pow_pos k
  have hp2_le : p2 ≤ n := hspec.1
  have hn_lt : n < 2 * p2 := by
    have h := hspec.2
    rw [pow_succ, mul_comm] at h
    exact h
  set a := n - p2
  set b := n + p2
  have hb_pos : 0 < b := by omega
  set t : ℝ := (a : ℝ) / (b : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 3 := by
    dsimp [t]
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hb_pos) (by norm_num : (0 : ℝ) < 3)]
    have h3 : a * 3 ≤ 1 * b := by omega
    exact_mod_cast h3
  have hlog_eq : Real.log (n : ℝ) = (k : ℝ) * Real.log 2 + Real.log ((1 + t) / (1 - t)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp2_r : (0 : ℝ) < (p2 : ℝ) := Nat.cast_pos.mpr hp2_pos
    have hratio : (1 + t) / (1 - t) = (n : ℝ) / (p2 : ℝ) := by
      have ha_r : (a : ℝ) = (n : ℝ) - (p2 : ℝ) := by
        dsimp [a]; exact Nat.cast_sub hp2_le
      have hb_r : (b : ℝ) = (n : ℝ) + (p2 : ℝ) := by push_cast [b]; rfl
      have hb_ne : (b : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb_pos).ne'
      have h1mt : 1 - t = 2 * (p2 : ℝ) / (b : ℝ) := by
        dsimp [t]; rw [ha_r, hb_r]; field_simp [hb_ne]; ring
      have h1pt : 1 + t = 2 * (n : ℝ) / (b : ℝ) := by
        dsimp [t]; rw [ha_r, hb_r]; field_simp [hb_ne]; ring
      rw [h1pt, h1mt]
      field_simp [hb_ne, hp2_r.ne']
    rw [hratio, Real.log_div hn_pos.ne' hp2_r.ne']
    have hp2_log : Real.log (p2 : ℝ) = (k : ℝ) * Real.log 2 := by
      simp [p2, Real.log_pow]
    linarith
  have hat := atanh2_bounds4 ht0 ht1
  have hl2_lo : (6931471 : ℝ) / (LOG_SCALE : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num [LOG_SCALE] at *; linarith
  have hl2_hi : Real.log 2 ≤ (6931472 : ℝ) / (LOG_SCALE : ℝ) := by
    have := Real.log_two_lt_d9
    norm_num [LOG_SCALE] at *; linarith
  have hS : (0 : ℝ) < (LOG_SCALE : ℝ) := by norm_num [LOG_SCALE]
  constructor
  · set tLo := (a * LOG_SCALE) / b
    set t2Lo := mulLo tLo tLo
    set t3Lo := mulLo tLo t2Lo
    set t5Lo := mulLo t3Lo t2Lo
    set t7Lo := mulLo t5Lo t2Lo
    have htLo : (tLo : ℝ) / (LOG_SCALE : ℝ) ≤ t := by
      dsimp [tLo, t]
      rw [div_le_iff₀ hS]
      have h1 := nat_div_le_real_div (a * LOG_SCALE) b hb_pos
      have : ((a * LOG_SCALE : ℕ) : ℝ) / (b : ℝ) = (a : ℝ) / (b : ℝ) * (LOG_SCALE : ℝ) := by
        push_cast; ring
      linarith
    have ht2Lo : (t2Lo : ℝ) / (LOG_SCALE : ℝ) ≤ t ^ 2 := by
      simpa [sq] using mulLo_le htLo htLo
    have ht3Lo : (t3Lo : ℝ) / (LOG_SCALE : ℝ) ≤ t ^ 3 := by
      have := mulLo_le htLo ht2Lo
      simpa [show t * t ^ 2 = t ^ 3 by ring] using this
    have ht5Lo : (t5Lo : ℝ) / (LOG_SCALE : ℝ) ≤ t ^ 5 := by
      have := mulLo_le ht3Lo ht2Lo
      simpa [show t ^ 3 * t ^ 2 = t ^ 5 by ring] using this
    have ht7Lo : (t7Lo : ℝ) / (LOG_SCALE : ℝ) ≤ t ^ 7 := by
      have := mulLo_le ht5Lo ht2Lo
      simpa [show t ^ 5 * t ^ 2 = t ^ 7 by ring] using this
    have hd3 : (((2 * t3Lo) / 3 : ℕ) : ℝ) / (LOG_SCALE : ℝ) ≤ 2 * (t ^ 3 / 3) := by
      have h1 := nat_div_le_real_div (2 * t3Lo) 3 (by norm_num)
      push_cast at h1
      have h2 : (((2 * t3Lo) / 3 : ℕ) : ℝ) / (LOG_SCALE : ℝ) ≤
          2 * ((t3Lo : ℝ) / (LOG_SCALE : ℝ)) / 3 := by
        rw [div_le_iff₀ hS]
        have : 2 * ((t3Lo : ℝ) / (LOG_SCALE : ℝ)) / 3 * (LOG_SCALE : ℝ) = 2 * (t3Lo : ℝ) / 3 := by
          field_simp [hS.ne']
        linarith
      linarith
    have hd5 : (((2 * t5Lo) / 5 : ℕ) : ℝ) / (LOG_SCALE : ℝ) ≤ 2 * (t ^ 5 / 5) := by
      have h1 := nat_div_le_real_div (2 * t5Lo) 5 (by norm_num)
      push_cast at h1
      have h2 : (((2 * t5Lo) / 5 : ℕ) : ℝ) / (LOG_SCALE : ℝ) ≤
          2 * ((t5Lo : ℝ) / (LOG_SCALE : ℝ)) / 5 := by
        rw [div_le_iff₀ hS]
        have : 2 * ((t5Lo : ℝ) / (LOG_SCALE : ℝ)) / 5 * (LOG_SCALE : ℝ) = 2 * (t5Lo : ℝ) / 5 := by
          field_simp [hS.ne']
        linarith
      linarith
    have hd7 : (((2 * t7Lo) / 7 : ℕ) : ℝ) / (LOG_SCALE : ℝ) ≤ 2 * (t ^ 7 / 7) := by
      have h1 := nat_div_le_real_div (2 * t7Lo) 7 (by norm_num)
      push_cast at h1
      have h2 : (((2 * t7Lo) / 7 : ℕ) : ℝ) / (LOG_SCALE : ℝ) ≤
          2 * ((t7Lo : ℝ) / (LOG_SCALE : ℝ)) / 7 := by
        rw [div_le_iff₀ hS]
        have : 2 * ((t7Lo : ℝ) / (LOG_SCALE : ℝ)) / 7 * (LOG_SCALE : ℝ) = 2 * (t7Lo : ℝ) / 7 := by
          field_simp [hS.ne']
        linarith
      linarith
    have hk : ((k * 6931471 : ℕ) : ℝ) / (LOG_SCALE : ℝ) ≤ (k : ℝ) * Real.log 2 := by
      have : ((k * 6931471 : ℕ) : ℝ) / (LOG_SCALE : ℝ) =
          (k : ℝ) * ((6931471 : ℝ) / (LOG_SCALE : ℝ)) := by push_cast; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hl2_lo (Nat.cast_nonneg k)
    have hdef : ((logLoNat n : ℕ) : ℝ) / (LOG_SCALE : ℝ) =
        ((k * 6931471 : ℕ) : ℝ) / (LOG_SCALE : ℝ) +
        2 * ((tLo : ℝ) / (LOG_SCALE : ℝ)) +
        (((2 * t3Lo) / 3 : ℕ) : ℝ) / (LOG_SCALE : ℝ) +
        (((2 * t5Lo) / 5 : ℕ) : ℝ) / (LOG_SCALE : ℝ) +
        (((2 * t7Lo) / 7 : ℕ) : ℝ) / (LOG_SCALE : ℝ) := by
      unfold logLoNat
      simp only [forceNat_eq]
      dsimp only [k, p2, a, b, tLo, t2Lo, t3Lo, t5Lo, t7Lo]
      push_cast
      ring
    rw [hdef, hlog_eq]
    linarith [hat.1]
  · set tHi := (a * LOG_SCALE + b - 1) / b
    set t2Hi := mulHi tHi tHi
    set t3Hi := mulHi tHi t2Hi
    set t5Hi := mulHi t3Hi t2Hi
    set t7Hi := mulHi t5Hi t2Hi
    set t9Hi := mulHi t7Hi t2Hi
    have htHi : t ≤ (tHi : ℝ) / (LOG_SCALE : ℝ) := by
      dsimp [tHi, t]
      rw [le_div_iff₀ hS]
      have h1 := real_div_le_nat_ceil (a * LOG_SCALE) b hb_pos
      have : ((a * LOG_SCALE : ℕ) : ℝ) / (b : ℝ) = (a : ℝ) / (b : ℝ) * (LOG_SCALE : ℝ) := by
        push_cast; ring
      linarith
    have ht2Hi : t ^ 2 ≤ (t2Hi : ℝ) / (LOG_SCALE : ℝ) := by
      simpa [sq] using le_mulHi ht0 ht0 htHi htHi
    have ht3Hi : t ^ 3 ≤ (t3Hi : ℝ) / (LOG_SCALE : ℝ) := by
      have := le_mulHi ht0 (by positivity : 0 ≤ t ^ 2) htHi ht2Hi
      simpa [show t * t ^ 2 = t ^ 3 by ring] using this
    have ht5Hi : t ^ 5 ≤ (t5Hi : ℝ) / (LOG_SCALE : ℝ) := by
      have := le_mulHi (by positivity : 0 ≤ t ^ 3) (by positivity : 0 ≤ t ^ 2) ht3Hi ht2Hi
      simpa [show t ^ 3 * t ^ 2 = t ^ 5 by ring] using this
    have ht7Hi : t ^ 7 ≤ (t7Hi : ℝ) / (LOG_SCALE : ℝ) := by
      have := le_mulHi (by positivity : 0 ≤ t ^ 5) (by positivity : 0 ≤ t ^ 2) ht5Hi ht2Hi
      simpa [show t ^ 5 * t ^ 2 = t ^ 7 by ring] using this
    have ht9Hi : t ^ 9 ≤ (t9Hi : ℝ) / (LOG_SCALE : ℝ) := by
      have := le_mulHi (by positivity : 0 ≤ t ^ 7) (by positivity : 0 ≤ t ^ 2) ht7Hi ht2Hi
      simpa [show t ^ 7 * t ^ 2 = t ^ 9 by ring] using this
    have hd3 : 2 * (t ^ 3 / 3) ≤ (((2 * t3Hi + 2) / 3 : ℕ) : ℝ) / (LOG_SCALE : ℝ) := by
      have h1 := real_div_le_nat_ceil (2 * t3Hi) 3 (by norm_num)
      have heq3 : 2 * t3Hi + 3 - 1 = 2 * t3Hi + 2 := by omega
      rw [heq3] at h1
      have h1' : (2 * (t3Hi : ℝ)) / 3 ≤ (((2 * t3Hi + 2) / 3 : ℕ) : ℝ) := by
        push_cast at h1; exact h1
      have h2 : 2 * ((t3Hi : ℝ) / (LOG_SCALE : ℝ)) / 3 ≤
          (((2 * t3Hi + 2) / 3 : ℕ) : ℝ) / (LOG_SCALE : ℝ) := by
        rw [le_div_iff₀ hS]
        have : 2 * ((t3Hi : ℝ) / (LOG_SCALE : ℝ)) / 3 * (LOG_SCALE : ℝ) = 2 * (t3Hi : ℝ) / 3 := by
          field_simp [hS.ne']
        linarith
      linarith
    have hd5 : 2 * (t ^ 5 / 5) ≤ (((2 * t5Hi + 4) / 5 : ℕ) : ℝ) / (LOG_SCALE : ℝ) := by
      have h1 := real_div_le_nat_ceil (2 * t5Hi) 5 (by norm_num)
      have heq5 : 2 * t5Hi + 5 - 1 = 2 * t5Hi + 4 := by omega
      rw [heq5] at h1
      have h1' : (2 * (t5Hi : ℝ)) / 5 ≤ (((2 * t5Hi + 4) / 5 : ℕ) : ℝ) := by
        push_cast at h1; exact h1
      have h2 : 2 * ((t5Hi : ℝ) / (LOG_SCALE : ℝ)) / 5 ≤
          (((2 * t5Hi + 4) / 5 : ℕ) : ℝ) / (LOG_SCALE : ℝ) := by
        rw [le_div_iff₀ hS]
        have : 2 * ((t5Hi : ℝ) / (LOG_SCALE : ℝ)) / 5 * (LOG_SCALE : ℝ) = 2 * (t5Hi : ℝ) / 5 := by
          field_simp [hS.ne']
        linarith
      linarith
    have hd7 : 2 * (t ^ 7 / 7) ≤ (((2 * t7Hi + 6) / 7 : ℕ) : ℝ) / (LOG_SCALE : ℝ) := by
      have h1 := real_div_le_nat_ceil (2 * t7Hi) 7 (by norm_num)
      have heq7 : 2 * t7Hi + 7 - 1 = 2 * t7Hi + 6 := by omega
      rw [heq7] at h1
      have h1' : (2 * (t7Hi : ℝ)) / 7 ≤ (((2 * t7Hi + 6) / 7 : ℕ) : ℝ) := by
        push_cast at h1; exact h1
      have h2 : 2 * ((t7Hi : ℝ) / (LOG_SCALE : ℝ)) / 7 ≤
          (((2 * t7Hi + 6) / 7 : ℕ) : ℝ) / (LOG_SCALE : ℝ) := by
        rw [le_div_iff₀ hS]
        have : 2 * ((t7Hi : ℝ) / (LOG_SCALE : ℝ)) / 7 * (LOG_SCALE : ℝ) = 2 * (t7Hi : ℝ) / 7 := by
          field_simp [hS.ne']
        linarith
      linarith
    have hd9 : t ^ 9 / 4 ≤ (((t9Hi + 3) / 4 : ℕ) : ℝ) / (LOG_SCALE : ℝ) := by
      have h1 := real_div_le_nat_ceil t9Hi 4 (by norm_num)
      have heq9 : t9Hi + 4 - 1 = t9Hi + 3 := by omega
      rw [heq9] at h1
      have h1' : (t9Hi : ℝ) / 4 ≤ (((t9Hi + 3) / 4 : ℕ) : ℝ) := by
        push_cast at h1; exact h1
      have h2 : ((t9Hi : ℝ) / (LOG_SCALE : ℝ)) / 4 ≤
          (((t9Hi + 3) / 4 : ℕ) : ℝ) / (LOG_SCALE : ℝ) := by
        rw [le_div_iff₀ hS]
        have : ((t9Hi : ℝ) / (LOG_SCALE : ℝ)) / 4 * (LOG_SCALE : ℝ) = (t9Hi : ℝ) / 4 := by
          field_simp [hS.ne']
        linarith
      linarith
    have hk : (k : ℝ) * Real.log 2 ≤ ((k * 6931472 : ℕ) : ℝ) / (LOG_SCALE : ℝ) := by
      have : ((k * 6931472 : ℕ) : ℝ) / (LOG_SCALE : ℝ) =
          (k : ℝ) * ((6931472 : ℝ) / (LOG_SCALE : ℝ)) := by push_cast; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hl2_hi (Nat.cast_nonneg k)
    have hdef : ((logHiNat n : ℕ) : ℝ) / (LOG_SCALE : ℝ) =
        ((k * 6931472 : ℕ) : ℝ) / (LOG_SCALE : ℝ) +
        2 * ((tHi : ℝ) / (LOG_SCALE : ℝ)) +
        (((2 * t3Hi + 2) / 3 : ℕ) : ℝ) / (LOG_SCALE : ℝ) +
        (((2 * t5Hi + 4) / 5 : ℕ) : ℝ) / (LOG_SCALE : ℝ) +
        (((2 * t7Hi + 6) / 7 : ℕ) : ℝ) / (LOG_SCALE : ℝ) +
        (((t9Hi + 3) / 4 : ℕ) : ℝ) / (LOG_SCALE : ℝ) := by
      unfold logHiNat
      simp only [forceNat_eq]
      dsimp only [k, p2, a, b, tHi, t2Hi, t3Hi, t5Hi, t7Hi, t9Hi]
      push_cast
      ring
    rw [hdef, hlog_eq]
    linarith [hat.2]

theorem sqrtLoNat_le {n : ℕ} (hn : n ≤ 10000000 := by omega) :
    ((sqrtLoNat n : ℕ) : ℝ) / (SQRT_SCALE : ℝ) ≤ Real.sqrt (n : ℝ) := by
  have h1 : (sqrtLoNat n) ^ 2 ≤ n * 1000000 := by
    have hsp := (isqrtFast_spec (x := n * 1000000) (by omega)).1
    simpa [sqrtLoNat, sq] using hsp
  have h2 : (((sqrtLoNat n : ℕ) : ℝ) / (SQRT_SCALE : ℝ)) ^ 2 ≤ (n : ℝ) := by
    have h1r : ((sqrtLoNat n : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) * 1000000 := by exact_mod_cast h1
    rw [div_pow]
    have hS : ((SQRT_SCALE : ℝ)) ^ 2 = 1000000 := by norm_num [SQRT_SCALE]
    rw [hS, div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000)]
    linarith
  exact Real.le_sqrt_of_sq_le h2

theorem le_sqrtHiNat {n : ℕ} (hn : n ≤ 10000000 := by omega) :
    Real.sqrt (n : ℝ) ≤ ((sqrtHiNat n : ℕ) : ℝ) / (SQRT_SCALE : ℝ) := by
  have h1 : n * 1000000 ≤ (sqrtHiNat n) ^ 2 := by
    unfold sqrtHiNat
    simp only [forceNat_eq]
    have hsp := (isqrtFast_spec (x := n * 1000000) (by omega)).2
    cases h : Nat.beq (isqrtFast (n * 1000000) * isqrtFast (n * 1000000)) (n * 1000000)
    · simp only; rw [sq]; omega
    · simp only; have heq := Nat.beq_eq.mp h; rw [sq]; omega
  have h2 : (n : ℝ) ≤ (((sqrtHiNat n : ℕ) : ℝ) / (SQRT_SCALE : ℝ)) ^ 2 := by
    have h1r : (n : ℝ) * 1000000 ≤ ((sqrtHiNat n : ℕ) : ℝ) ^ 2 := by exact_mod_cast h1
    rw [div_pow]
    have hS : ((SQRT_SCALE : ℝ)) ^ 2 = 1000000 := by norm_num [SQRT_SCALE]
    rw [hS, le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000)]
    linarith
  exact (Real.sqrt_le_iff).mpr ⟨by positivity, h2⟩

end ButheNumericsPiSol
