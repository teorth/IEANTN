/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Nodes.ButheNumerics.v1.Conclusions
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.Deriv
import LogBounds
import LogIntegral
import Stieltjes

/-!
# Large range `[3000, 10⁷]` for `ButheNumericsRiemannPi.v1`

Using `Stieltjes.li_sub_riemannPrimeCounting_eq` at basepoint `a = 3000` and
`ButheNumerics.v1.eq_6_2` (`-0.8 ≤ (t - ψ(t))/√t ≤ 0.81` on `[100, 5·10¹⁰]`), we reduce
`|li(x) - π*(x)| < √x / log x` on `[3000, 10⁷]` to bounding
`∫_{log 3000}^{log x} exp(u/2) / u² du`.

Since `h(u) = exp(u/2) / u²` is strictly convex on `(0, ∞)` and `u ↦ u / exp(u/2)` is antitone
on `[2, ∞)`, a 66-knot uniform trapezoid grid `u_k = 8 + k/8` covering `[8, 16.25] ⊃ [log 3000, log 10⁷]`
certifies `|li(x) - π*(x)| / (√x / log x) < 0.988 < 1` uniformly via pure kernel `rfl`.
-/

open Real MeasureTheory Set Finset

namespace ButheNumericsRiemannPi.v1.Dev

/-- The integrand `h(u) = exp(u/2) / u²` obtained after substituting `t = exp u`. -/
noncomputable def hExp (u : ℝ) : ℝ := exp (u / 2) / u ^ 2

theorem hExp_hasDerivAt {u : ℝ} (hu : 0 < u) :
    HasDerivAt hExp (exp (u / 2) * (u - 4) / (2 * u ^ 3)) u := by
  have he : HasDerivAt (fun s : ℝ ↦ exp (s / 2)) (exp (u / 2) / 2) u := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) u := (hasDerivAt_id u).div_const 2
    refine ((Real.hasDerivAt_exp (u / 2)).comp u h1).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * u) u := by
    simpa using hasDerivAt_pow 2 u
  refine (he.div h2 (pow_ne_zero 2 hu.ne')).congr_deriv ?_
  field_simp [hu.ne']
  ring

theorem hExp_deriv_hasDerivAt {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun s : ℝ ↦ exp (s / 2) * (s - 4) / (2 * s ^ 3))
      (exp (u / 2) * ((u - 4) ^ 2 + 8) / (4 * u ^ 4)) u := by
  have he : HasDerivAt (fun s : ℝ ↦ exp (s / 2)) (exp (u / 2) / 2) u := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) u := (hasDerivAt_id u).div_const 2
    refine ((Real.hasDerivAt_exp (u / 2)).comp u h1).congr_deriv ?_
    ring
  have hlin : HasDerivAt (fun s : ℝ ↦ s - 4) 1 u := (hasDerivAt_id u).sub_const 4
  have hnum := he.mul hlin
  have hden : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 3) (6 * u ^ 2) u := by
    refine ((hasDerivAt_pow 3 u).const_mul (2 : ℝ)).congr_deriv ?_; ring
  refine (hnum.div hden (by positivity)).congr_deriv ?_
  dsimp only [Pi.mul_apply]
  field_simp [hu.ne']
  ring

theorem convexOn_hExp : ConvexOn ℝ (Ioi (0 : ℝ)) hExp := by
  have hmono_deriv : MonotoneOn (fun s : ℝ ↦ exp (s / 2) * (s - 4) / (2 * s ^ 3)) (Ioi (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun u hu ↦ (hExp_deriv_hasDerivAt hu).continuousAt.continuousWithinAt
    · exact fun u hu ↦ (hExp_deriv_hasDerivAt (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu0 : 0 < u := interior_subset hu
      rw [(hExp_deriv_hasDerivAt hu0).deriv]
      positivity
  have hmono : MonotoneOn (deriv hExp) (interior (Ioi (0 : ℝ))) := by
    rw [interior_Ioi]
    intro x hx y hy hxy
    rw [(hExp_hasDerivAt hx).deriv, (hExp_hasDerivAt hy).deriv]
    exact hmono_deriv hx hy hxy
  exact hmono.convexOn_of_deriv (convex_Ioi 0)
    (fun u hu ↦ (hExp_hasDerivAt hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hExp_hasDerivAt (interior_subset hu)).differentiableAt.differentiableWithinAt)

theorem intervalIntegrable_hExp {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable hExp volume a b := by
  refine ContinuousOn.intervalIntegrable fun u hu ↦ ?_
  rw [uIcc_of_le hab] at hu
  exact (hExp_hasDerivAt (lt_of_lt_of_le ha hu.1)).continuousAt.continuousWithinAt

theorem integral_hExp_le_trapezoid {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in a..b, hExp u ≤ (b - a) / 2 * (hExp a + hExp b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hba : 0 < b - a := sub_pos.mpr hlt
  let chord : ℝ → ℝ := fun u ↦
    ((b - u) / (b - a)) * hExp a + ((u - a) / (b - a)) * hExp b
  have hchord_cont : Continuous chord := by dsimp [chord]; fun_prop
  have hle : ∀ u ∈ Icc a b, hExp u ≤ chord u := by
    intro u hu
    have h1 : 0 ≤ (b - u) / (b - a) := div_nonneg (by linarith [hu.2]) hba.le
    have h2 : 0 ≤ (u - a) / (b - a) := div_nonneg (by linarith [hu.1]) hba.le
    have hsum : (b - u) / (b - a) + (u - a) / (b - a) = 1 := by field_simp; ring
    have hcomb : (b - u) / (b - a) * a + (u - a) / (b - a) * b = u := by field_simp; ring
    have hconv := convexOn_hExp.2 (mem_Ioi.mpr ha) (mem_Ioi.mpr (lt_trans ha hlt)) h1 h2 hsum
    simpa only [smul_eq_mul, hcomb, chord] using hconv
  have hint_chord : ∫ u in a..b, chord u = (b - a) / 2 * (hExp a + hExp b) := by
    have hA : ∫ u in a..b, ((b - u) / (b - a)) * hExp a = (b - a) / 2 * hExp a := by
      have hsub : ∫ u in a..b, (b - u) = (b - a) ^ 2 / 2 := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          ((by fun_prop : Continuous fun u : ℝ ↦ u).intervalIntegrable _ _),
          intervalIntegral.integral_const, integral_id, smul_eq_mul]; ring
      calc ∫ u in a..b, ((b - u) / (b - a)) * hExp a
          = (∫ u in a..b, (b - u)) * (1 / (b - a) * hExp a) := by
            rw [← intervalIntegral.integral_mul_const]
            refine intervalIntegral.integral_congr fun u _ ↦ by ring
        _ = (b - a) ^ 2 / 2 * (1 / (b - a) * hExp a) := by rw [hsub]
        _ = (b - a) / 2 * hExp a := by field_simp
    have hB : ∫ u in a..b, ((u - a) / (b - a)) * hExp b = (b - a) / 2 * hExp b := by
      have hsub : ∫ u in a..b, (u - a) = (b - a) ^ 2 / 2 := by
        rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun u : ℝ ↦ u).intervalIntegrable _ _)
          intervalIntegrable_const, integral_id, intervalIntegral.integral_const, smul_eq_mul]; ring
      calc ∫ u in a..b, ((u - a) / (b - a)) * hExp b
          = (∫ u in a..b, (u - a)) * (1 / (b - a) * hExp b) := by
            rw [← intervalIntegral.integral_mul_const]
            refine intervalIntegral.integral_congr fun u _ ↦ by ring
        _ = (b - a) ^ 2 / 2 * (1 / (b - a) * hExp b) := by rw [hsub]
        _ = (b - a) / 2 * hExp b := by field_simp
    dsimp [chord]
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun u : ℝ ↦ (b - u) / (b - a) * hExp a).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun u : ℝ ↦ (u - a) / (b - a) * hExp b).intervalIntegrable _ _),
      hA, hB]
    ring
  calc ∫ u in a..b, hExp u
      ≤ ∫ u in a..b, chord u :=
        intervalIntegral.integral_mono_on hab (intervalIntegrable_hExp ha hab)
          (hchord_cont.intervalIntegrable _ _) hle
    _ = (b - a) / 2 * (hExp a + hExp b) := hint_chord

theorem sqrt_exp_eq (u : ℝ) : √(exp u) = exp (u / 2) := by
  rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos u).le (Real.exp_pos (u / 2)).le,
      ← Real.exp_add]
  ring_nf

/-- Change of variables `t = exp u` in `∫ a..x, 1 / (√t * log t ^ 2)`. -/
theorem integral_inv_sqrt_log_sq_eq {a x : ℝ} (ha : 2 ≤ a) (hax : a ≤ x) :
    ∫ t in a..x, 1 / (√t * log t ^ 2) = ∫ u in log a..log x, hExp u := by
  have ha0 : 0 < a := by linarith
  have hx0 : 0 < x := by linarith
  have hla : 0 < log a := log_pos (by linarith)
  have hlax : log a ≤ log x := log_le_log ha0 hax
  have hcomp := intervalIntegral.integral_comp_mul_deriv'
    (f := exp) (f' := exp)
    (g := fun t : ℝ ↦ 1 / (√t * log t ^ 2))
    (a := log a) (b := log x)
    (fun u _ ↦ Real.hasDerivAt_exp u)
    (Real.continuous_exp.continuousOn)
    (by
      rintro _ ⟨u, hu, rfl⟩
      rw [uIcc_of_le hlax] at hu
      have ht1 : 1 < exp u := Real.one_lt_exp_iff.mpr (lt_of_lt_of_le hla hu.1)
      have ht0 : 0 < exp u := Real.exp_pos u
      have hl : log (exp u) ≠ 0 := (log_pos ht1).ne'
      have hs : √(exp u) ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
      exact (continuousAt_const.div
        (Real.continuous_sqrt.continuousAt.mul ((continuousAt_log ht0.ne').pow 2))
        (mul_ne_zero hs (pow_ne_zero 2 hl))).continuousWithinAt)
  rw [Real.exp_log ha0, Real.exp_log hx0] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le hlax] at hu
  have hu0 : 0 < u := lt_of_lt_of_le hla hu.1
  dsimp only [Function.comp_apply, hExp]
  rw [Real.log_exp, sqrt_exp_eq]
  have he : exp (u / 2) * exp (u / 2) = exp u := by rw [← Real.exp_add]; ring_nf
  have hepos : exp (u / 2) ≠ 0 := (Real.exp_pos _).ne'
  rw [← he]
  field_simp [hepos, hu0.ne']

theorem div_exp_half_antitone : AntitoneOn (fun u : ℝ ↦ u / exp (u / 2)) (Ici (2 : ℝ)) := by
  have hd : ∀ u : ℝ, HasDerivAt (fun s : ℝ ↦ s / exp (s / 2)) ((1 - u / 2) / exp (u / 2)) u := by
    intro u
    have he : HasDerivAt (fun s : ℝ ↦ exp (s / 2)) (exp (u / 2) / 2) u := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) u := (hasDerivAt_id u).div_const 2
      refine ((Real.hasDerivAt_exp (u / 2)).comp u h1).congr_deriv ?_
      ring
    refine ((hasDerivAt_id u).div he (Real.exp_pos _).ne').congr_deriv ?_
    simp only [id_eq]
    field_simp [(Real.exp_pos _).ne']
  apply antitoneOn_of_deriv_nonpos (convex_Ici 2)
  · exact fun u _ ↦ (hd u).continuousAt.continuousWithinAt
  · exact fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [(hd u).deriv]
    have hu2 : 2 ≤ u := interior_subset hu
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le

/-! ### 66-knot kernel-verified trapezoid grid on `[8, 16.25]` -/

/-- Recursive `SCALE`-scaled lower bound on `exp (m / 16)`. -/
def expPowLo : ℕ → ℕ
  | 0 => SCALE
  | m + 1 => (expPowLo m * 1064494458) / SCALE

/-- Recursive `SCALE`-scaled upper bound on `exp (m / 16)`. -/
def expPowHi : ℕ → ℕ
  | 0 => SCALE
  | m + 1 => ceilDiv (expPowHi m * 1064494459) SCALE

theorem expPow_spec : ∀ m : ℕ,
    (expPowLo m : ℝ) / SCALE ≤ exp ((m : ℝ) / 16) ∧
    exp ((m : ℝ) / 16) ≤ (expPowHi m : ℝ) / SCALE := by
  intro m
  induction m with
  | zero =>
    simp [expPowLo, expPowHi, SCALE_pos.ne']
  | succ m ih =>
    have hS := SCALE_pos
    have hexp := exp_one_sixteenth_bounds
    have hadd : exp (((m + 1 : ℕ) : ℝ) / 16) = exp ((m : ℝ) / 16) * exp (1 / 16) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [hadd]
    constructor
    · simp only [expPowLo]
      have hd := floorDiv_le_real (expPowLo m * 1064494458) SCALE (by norm_num [SCALE])
      push_cast at hd
      calc (((expPowLo m * 1064494458) / SCALE : ℕ) : ℝ) / SCALE
          ≤ ((expPowLo m : ℝ) * 1064494458 / SCALE) / SCALE := by gcongr
        _ = ((expPowLo m : ℝ) / SCALE) * ((1064494458 : ℝ) / SCALE) := by ring
        _ ≤ exp ((m : ℝ) / 16) * exp (1 / 16) :=
            mul_le_mul ih.1 hexp.1 (by positivity) (Real.exp_pos _).le
    · simp only [expPowHi]
      have hc := real_le_ceilDiv (expPowHi m * 1064494459) SCALE (by norm_num [SCALE])
      push_cast at hc
      calc exp ((m : ℝ) / 16) * exp (1 / 16)
          ≤ ((expPowHi m : ℝ) / SCALE) * ((1064494459 : ℝ) / SCALE) :=
            mul_le_mul ih.2 hexp.2 (Real.exp_pos _).le (by positivity)
        _ = ((expPowHi m : ℝ) * 1064494459 / SCALE) / SCALE := by ring
        _ ≤ ((ceilDiv (expPowHi m * 1064494459) SCALE : ℕ) : ℝ) / SCALE := by gcongr

/-- Knot point `u_k = (64 + k) / 8` (`k = 0..66`). -/
noncomputable def knot (k : ℕ) : ℝ := ((64 + k : ℕ) : ℝ) / 8

/-- `SCALE`-scaled upper bound on `hExp (knot k)`. -/
def hHi (k : ℕ) : ℕ := ceilDiv (64 * expPowHi (64 + k)) ((64 + k) ^ 2)

theorem hHi_spec (k : ℕ) : hExp (knot k) ≤ (hHi k : ℝ) / SCALE := by
  have hS := SCALE_pos
  have hk0 : (0 : ℝ) < (64 + k : ℕ) := by positivity
  have he := (expPow_spec (64 + k)).2
  have hc := real_le_ceilDiv (64 * expPowHi (64 + k)) ((64 + k) ^ 2) (by positivity)
  have hknot : knot k / 2 = ((64 + k : ℕ) : ℝ) / 16 := by unfold knot; ring
  have hrewrite : hExp (knot k) = 64 * exp (((64 + k : ℕ) : ℝ) / 16) / ((64 + k : ℕ) : ℝ) ^ 2 := by
    unfold hExp; rw [hknot]; unfold knot; field_simp [hk0.ne']; ring
  rw [hrewrite]
  simp only [hHi]
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hc
  calc 64 * exp (((64 + k : ℕ) : ℝ) / 16) / ((64 + k : ℕ) : ℝ) ^ 2
      ≤ 64 * ((expPowHi (64 + k) : ℝ) / SCALE) / ((64 + k : ℕ) : ℝ) ^ 2 := by gcongr
    _ = (64 * (expPowHi (64 + k) : ℝ) / ((64 + k : ℕ) : ℝ) ^ 2) / SCALE := by ring
    _ ≤ ((ceilDiv (64 * expPowHi (64 + k)) ((64 + k) ^ 2) : ℕ) : ℝ) / SCALE := by gcongr

/-- Cumulative trapezoid upper bound on `∫_{knot 0}^{knot k} hExp`, scaled by `SCALE`. -/
def cumHi : ℕ → ℕ
  | 0 => 0
  | k + 1 => cumHi k + ceilDiv (hHi k + hHi (k + 1)) 16

theorem cumHi_spec : ∀ k : ℕ, ∫ u in knot 0..knot k, hExp u ≤ (cumHi k : ℝ) / SCALE := by
  intro k
  induction k with
  | zero => simp [cumHi]
  | succ k ih =>
    have h0 : 0 < knot 0 := by norm_num [knot]
    have h0k : knot 0 ≤ knot k := by
      unfold knot
      exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 64 + 0 ≤ 64 + k)) (by norm_num)
    have hkk1 : knot k ≤ knot (k + 1) := by
      unfold knot
      exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 64 + k ≤ 64 + (k + 1))) (by norm_num)
    have hlen : (knot (k + 1) - knot k) / 2 = (1 : ℝ) / 16 := by
      unfold knot; push_cast; ring
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_hExp h0 h0k) (intervalIntegrable_hExp (lt_of_lt_of_le h0 h0k) hkk1)
    have htrap := integral_hExp_le_trapezoid (lt_of_lt_of_le h0 h0k) hkk1
    rw [hlen] at htrap
    have hc := real_le_ceilDiv (hHi k + hHi (k + 1)) 16 (by norm_num)
    push_cast at hc
    have hstep : ∫ u in knot k..knot (k + 1), hExp u ≤
        ((ceilDiv (hHi k + hHi (k + 1)) 16 : ℕ) : ℝ) / SCALE := by
      calc ∫ u in knot k..knot (k + 1), hExp u
          ≤ (1 / 16 : ℝ) * (hExp (knot k) + hExp (knot (k + 1))) := htrap
        _ ≤ (1 / 16 : ℝ) * ((hHi k : ℝ) / SCALE + (hHi (k + 1) : ℝ) / SCALE) := by
            gcongr; exact hHi_spec k; exact hHi_spec (k + 1)
        _ = (((hHi k : ℝ) + (hHi (k + 1) : ℝ)) / 16) / SCALE := by ring
        _ ≤ ((ceilDiv (hHi k + hHi (k + 1)) 16 : ℕ) : ℝ) / SCALE := by gcongr
    rw [← hsplit]
    simp only [cumHi, Nat.cast_add, add_div]
    linarith

/-- Check all 66 intervals `[knot k, knot (k+1)]` (`k = 0..65`) in pure `Nat` arithmetic. -/
def checkLargeGrid : Bool :=
  (List.range 66).all fun k ↦
    let elo := expPowLo (64 + k)
    let aDivE := ceilDiv ((64 + k) * SCALE * SCALE) (8 * elo)
    let term1 := ceilDiv (aDivE * (cumHi k + ceilDiv (hHi k) 16)) SCALE
    let term2 := ceilDiv SCALE (2 * (65 + k))
    let ratio := term1 + term2
    let ubPos := 810000000 + ceilDiv (81 * ratio) 100 + ceilDiv (48 * aDivE) 100
    let ubNeg := 800000000 + ceilDiv (80 * ratio) 100
    0 < elo && ubPos < SCALE && ubNeg < SCALE

set_option maxRecDepth 8192 in
theorem checkLargeGrid_eq_true : checkLargeGrid = true := by rfl

/-- On `[knot k, knot (k+1)]`, `(u / exp(u/2)) * ∫_{knot 0}^{u} hExp` and both signed bounds
are strictly `< 1`. -/
theorem large_grid_interval {k : ℕ} (hk : k < 66) {u : ℝ}
    (hu1 : knot k ≤ u) (hu2 : u ≤ knot (k + 1)) :
    let I := ∫ s in knot 0..u, hExp s
    0.81 + 0.81 * (u / exp (u / 2)) * I + 0.48 * (u / exp (u / 2)) < 1 ∧
    0.80 + 0.80 * (u / exp (u / 2)) * I < 1 := by
  intro I
  have hchk := checkLargeGrid_eq_true
  simp only [checkLargeGrid, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at hchk
  obtain ⟨⟨helo_pos, hubPos_lt⟩, hubNeg_lt⟩ := hchk k hk
  have hS := SCALE_pos
  have hk0 : 0 < knot 0 := by norm_num [knot]
  have h0k : knot 0 ≤ knot k := by
    unfold knot
    exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 64 + 0 ≤ 64 + k)) (by norm_num)
  have hku_pos : 0 < knot k := lt_of_lt_of_le hk0 h0k
  have hu_pos : 0 < u := lt_of_lt_of_le hku_pos hu1
  have hknot_ge2 : (2 : ℝ) ≤ knot k := by
    unfold knot
    have : (16 : ℝ) ≤ (64 + k : ℕ) := by exact_mod_cast (by omega : 16 ≤ 64 + k)
    linarith
  -- Bound u / exp(u/2) ≤ knot k / exp(knot k / 2) ≤ aDivE / SCALE
  set elo := expPowLo (64 + k)
  set aDivE := ceilDiv ((64 + k) * SCALE * SCALE) (8 * elo)
  have haDivE : u / exp (u / 2) ≤ (aDivE : ℝ) / SCALE := by
    have hanti := div_exp_half_antitone hknot_ge2 (hknot_ge2.trans hu1) hu1
    have helo_r : (0 : ℝ) < elo := by exact_mod_cast helo_pos
    have hexp_lo : (elo : ℝ) / SCALE ≤ exp (knot k / 2) := by
      have : knot k / 2 = ((64 + k : ℕ) : ℝ) / 16 := by unfold knot; ring
      rw [this]; exact (expPow_spec (64 + k)).1
    have hc := real_le_ceilDiv ((64 + k) * SCALE * SCALE) (8 * elo) (by positivity)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hc
    calc u / exp (u / 2) ≤ knot k / exp (knot k / 2) := hanti
      _ ≤ knot k / ((elo : ℝ) / SCALE) := by gcongr
      _ = (((64 + k : ℕ) : ℝ) * SCALE * SCALE / (8 * elo)) / SCALE := by
          unfold knot; field_simp [hS.ne', helo_r.ne']
      _ ≤ (aDivE : ℝ) / SCALE := by gcongr
  -- Bound I = ∫_{knot 0}^u hExp ≤ cumHi k / SCALE + (1/16) * (hHi k / SCALE + hExp u)
  have hI_le : I ≤ (cumHi k : ℝ) / SCALE + (1 / 16 : ℝ) * ((hHi k : ℝ) / SCALE) +
      (1 / 16 : ℝ) * hExp u := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_hExp hk0 h0k) (intervalIntegrable_hExp hku_pos hu1)
    have htrap := integral_hExp_le_trapezoid hku_pos hu1
    have hdiff_le : (u - knot k) / 2 ≤ 1 / 16 := by
      have hlen : knot (k + 1) - knot k = 1 / 8 := by unfold knot; push_cast; ring
      linarith
    have hh_nn : 0 ≤ hExp (knot k) + hExp u := by unfold hExp; positivity
    have hsub : ∫ s in knot k..u, hExp s ≤ (1 / 16 : ℝ) * ((hHi k : ℝ) / SCALE + hExp u) := by
      calc ∫ s in knot k..u, hExp s
          ≤ (u - knot k) / 2 * (hExp (knot k) + hExp u) := htrap
        _ ≤ (1 / 16 : ℝ) * (hExp (knot k) + hExp u) := by gcongr
        _ ≤ (1 / 16 : ℝ) * ((hHi k : ℝ) / SCALE + hExp u) := by gcongr; exact hHi_spec k
    have hcum := cumHi_spec k
    change ∫ s in knot 0..u, hExp s ≤ _
    rw [← hsplit]
    linarith
  -- Multiply by u / exp(u/2): note (u / exp(u/2)) * hExp u = 1 / u ≤ 1 / knot k? Wait: even simpler!
  -- Actually (u / exp(u/2)) * ((u - knot k)/2 * hExp u) = (u - knot k)/(2 u) = 1/2 - knot k / (2 u)
  -- ≤ (knot (k+1) - knot k) / (2 * knot (k+1)) = 1 / (2 * (65 + k))!!
  -- Let's use the exact tighter step (u - knot k) / (2 * u) ≤ 1 / (2 * (65 + k))!
  set term1 := ceilDiv (aDivE * (cumHi k + ceilDiv (hHi k) 16)) SCALE
  set term2 := ceilDiv SCALE (2 * (65 + k))
  set ratio := term1 + term2
  have hprod_le : (u / exp (u / 2)) * I ≤ (ratio : ℝ) / SCALE := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_hExp hk0 h0k) (intervalIntegrable_hExp hku_pos hu1)
    have htrap := integral_hExp_le_trapezoid hku_pos hu1
    have hdiff_le : (u - knot k) / 2 ≤ 1 / 16 := by
      have hlen : knot (k + 1) - knot k = 1 / 8 := by unfold knot; push_cast; ring
      linarith
    have hpart1 : (u / exp (u / 2)) *
        ((∫ s in knot 0..knot k, hExp s) + (u - knot k) / 2 * hExp (knot k)) ≤
        (term1 : ℝ) / SCALE := by
      have h1 : (∫ s in knot 0..knot k, hExp s) + (u - knot k) / 2 * hExp (knot k) ≤
          ((cumHi k + ceilDiv (hHi k) 16 : ℕ) : ℝ) / SCALE := by
        have hcum := cumHi_spec k
        have hh := hHi_spec k
        have hc16 := real_le_ceilDiv (hHi k) 16 (by norm_num)
        push_cast at hc16 ⊢
        rw [add_div]
        have hmul : (u - knot k) / 2 * hExp (knot k) ≤ ((ceilDiv (hHi k) 16 : ℕ) : ℝ) / SCALE := by
          calc (u - knot k) / 2 * hExp (knot k)
              ≤ (1 / 16 : ℝ) * ((hHi k : ℝ) / SCALE) := by
                have : 0 ≤ hExp (knot k) := by unfold hExp; positivity
                exact mul_le_mul hdiff_le hh this (by norm_num)
            _ = ((hHi k : ℝ) / 16) / SCALE := by ring
            _ ≤ ((ceilDiv (hHi k) 16 : ℕ) : ℝ) / SCALE := by gcongr
        linarith
      have hnn : 0 ≤ (∫ s in knot 0..knot k, hExp s) + (u - knot k) / 2 * hExp (knot k) := by
        have h1nn : 0 ≤ ∫ s in knot 0..knot k, hExp s :=
          intervalIntegral.integral_nonneg h0k fun s _ ↦ by unfold hExp; positivity
        have h2nn : 0 ≤ (u - knot k) / 2 * hExp (knot k) := by
          have : 0 ≤ hExp (knot k) := by unfold hExp; positivity
          exact mul_nonneg (by linarith) this
        linarith
      have hc := real_le_ceilDiv (aDivE * (cumHi k + ceilDiv (hHi k) 16)) SCALE (by norm_num [SCALE])
      push_cast at hc
      calc (u / exp (u / 2)) *
              ((∫ s in knot 0..knot k, hExp s) + (u - knot k) / 2 * hExp (knot k))
          ≤ ((aDivE : ℝ) / SCALE) * (((cumHi k + ceilDiv (hHi k) 16 : ℕ) : ℝ) / SCALE) :=
            mul_le_mul haDivE h1 hnn (by positivity)
        _ = ((aDivE : ℝ) * ((cumHi k : ℝ) + (ceilDiv (hHi k) 16 : ℕ)) / SCALE) / SCALE := by
            push_cast; ring
        _ ≤ (term1 : ℝ) / SCALE := by gcongr
    have hpart2 : (u / exp (u / 2)) * ((u - knot k) / 2 * hExp u) ≤ (term2 : ℝ) / SCALE := by
      have hsimp : (u / exp (u / 2)) * ((u - knot k) / 2 * hExp u) = (u - knot k) / (2 * u) := by
        unfold hExp
        field_simp [(Real.exp_pos _).ne', hu_pos.ne']
      rw [hsimp]
      have hle_b : (u - knot k) / (2 * u) ≤ 1 / (2 * (65 + k : ℝ)) := by
        have hkn1 : knot (k + 1) = ((65 + k : ℕ) : ℝ) / 8 := by
          unfold knot; push_cast; ring
        have hkn0 : knot k = ((64 + k : ℕ) : ℝ) / 8 := by unfold knot; push_cast; ring
        have hk1_pos : 0 < knot (k + 1) := by rw [hkn1]; positivity
        have h1 : (u - knot k) / (2 * u) ≤ (knot (k + 1) - knot k) / (2 * knot (k + 1)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have h2 : (knot (k + 1) - knot k) / (2 * knot (k + 1)) = 1 / (2 * ((65 + k : ℕ) : ℝ)) := by
          rw [hkn1, hkn0]; push_cast; field_simp; ring
        push_cast at h2
        linarith
      have hc := real_le_ceilDiv SCALE (2 * (65 + k)) (by positivity)
      push_cast at hc
      calc (u - knot k) / (2 * u) ≤ 1 / (2 * (65 + (k : ℝ))) := hle_b
        _ = ((SCALE : ℝ) / (2 * (65 + (k : ℝ)))) / SCALE := by field_simp [hS.ne']
        _ ≤ (term2 : ℝ) / SCALE := by gcongr
    have hI_split : I ≤ ((∫ s in knot 0..knot k, hExp s) + (u - knot k) / 2 * hExp (knot k)) +
        (u - knot k) / 2 * hExp u := by
      change ∫ s in knot 0..u, hExp s ≤ _
      rw [← hsplit]
      linarith
    calc (u / exp (u / 2)) * I
        ≤ (u / exp (u / 2)) *
            (((∫ s in knot 0..knot k, hExp s) + (u - knot k) / 2 * hExp (knot k)) +
              (u - knot k) / 2 * hExp u) :=
          mul_le_mul_of_nonneg_left hI_split (by positivity)
      _ = (u / exp (u / 2)) *
            ((∫ s in knot 0..knot k, hExp s) + (u - knot k) / 2 * hExp (knot k)) +
          (u / exp (u / 2)) * ((u - knot k) / 2 * hExp u) := by ring
      _ ≤ (term1 : ℝ) / SCALE + (term2 : ℝ) / SCALE := add_le_add hpart1 hpart2
      _ = (ratio : ℝ) / SCALE := by simp [ratio, add_div]
  have hc81 := real_le_ceilDiv (81 * ratio) 100 (by norm_num)
  have hc48 := real_le_ceilDiv (48 * aDivE) 100 (by norm_num)
  have hc80 := real_le_ceilDiv (80 * ratio) 100 (by norm_num)
  push_cast at hc81 hc48 hc80
  constructor
  · have hlt : ((810000000 + ceilDiv (81 * ratio) 100 + ceilDiv (48 * aDivE) 100 : ℕ) : ℝ) < SCALE := by
      exact_mod_cast hubPos_lt
    push_cast at hlt
    have h1 : 0.81 * ((u / exp (u / 2)) * I) ≤ ((ceilDiv (81 * ratio) 100 : ℕ) : ℝ) / SCALE := by
      calc 0.81 * ((u / exp (u / 2)) * I) ≤ 0.81 * ((ratio : ℝ) / SCALE) := by gcongr
        _ = (81 * (ratio : ℝ) / 100) / SCALE := by ring
        _ ≤ ((ceilDiv (81 * ratio) 100 : ℕ) : ℝ) / SCALE := by gcongr
    have h2 : 0.48 * (u / exp (u / 2)) ≤ ((ceilDiv (48 * aDivE) 100 : ℕ) : ℝ) / SCALE := by
      calc 0.48 * (u / exp (u / 2)) ≤ 0.48 * ((aDivE : ℝ) / SCALE) := by gcongr
        _ = (48 * (aDivE : ℝ) / 100) / SCALE := by ring
        _ ≤ ((ceilDiv (48 * aDivE) 100 : ℕ) : ℝ) / SCALE := by gcongr
    have h081 : (0.81 : ℝ) = 810000000 / SCALE := by norm_num [SCALE]
    have hlt' : (810000000 : ℝ) / SCALE + ((ceilDiv (81 * ratio) 100 : ℕ) : ℝ) / SCALE +
        ((ceilDiv (48 * aDivE) 100 : ℕ) : ℝ) / SCALE < 1 := by
      rw [← add_div, ← add_div, div_lt_one hS]; linarith
    linarith
  · have hlt : ((800000000 + ceilDiv (80 * ratio) 100 : ℕ) : ℝ) < SCALE := by
      exact_mod_cast hubNeg_lt
    push_cast at hlt
    have h1 : 0.80 * ((u / exp (u / 2)) * I) ≤ ((ceilDiv (80 * ratio) 100 : ℕ) : ℝ) / SCALE := by
      calc 0.80 * ((u / exp (u / 2)) * I) ≤ 0.80 * ((ratio : ℝ) / SCALE) := by gcongr
        _ = (80 * (ratio : ℝ) / 100) / SCALE := by ring
        _ ≤ ((ceilDiv (80 * ratio) 100 : ℕ) : ℝ) / SCALE := by gcongr
    have h080 : (0.80 : ℝ) = 800000000 / SCALE := by norm_num [SCALE]
    have hlt' : (800000000 : ℝ) / SCALE + ((ceilDiv (80 * ratio) 100 : ℕ) : ℝ) / SCALE < 1 := by
      rw [← add_div, div_lt_one hS]; linarith
    linarith

theorem log_3000_ge_eight : (8 : ℝ) ≤ log 3000 := by
  have h := (logRat_spec (a := 3000) (b := 1) (by norm_num) (by norm_num) (by norm_num)).1
  have hval : 8 * SCALE ≤ (logRat 3000 1).1 := by decide
  have hval' : (8 : ℝ) ≤ ((logRat 3000 1).1 : ℝ) / SCALE := by
    rw [le_div_iff₀ SCALE_pos]; exact_mod_cast hval
  simpa using hval'.trans h

theorem log_1e7_lt_knot66 : log ((10 : ℝ) ^ (7 : ℕ)) < knot 66 := by
  have h10 := (logRat_spec (a := 10) (b := 1) (by norm_num) (by norm_num) (by norm_num)).2
  have hval : (logRat 10 1).2 ≤ 2303000000 := by decide
  have hlog10 : log 10 ≤ 2.303 := by
    have h1 : ((logRat 10 1).2 : ℝ) / SCALE ≤ 2.303 := by
      rw [div_le_iff₀ SCALE_pos]; norm_num [SCALE]; exact_mod_cast hval
    simpa using h10.trans h1
  rw [Real.log_pow]
  unfold knot
  norm_num
  linarith

/-- Main large-range theorem: `|li(x) - π*(x)| < √x / log x` for all `3000 ≤ x ≤ 10⁷`. -/
theorem large_range_bound
    (heq62 : ButheNumerics.v1.eq_6_2)
    (hC_lo : 0 ≤ IEANTN.li 3000 - IEANTN.riemannPrimeCounting 3000 -
      (3000 - Chebyshev.psi 3000) / log 3000)
    (hC_hi : IEANTN.li 3000 - IEANTN.riemannPrimeCounting 3000 -
      (3000 - Chebyshev.psi 3000) / log 3000 ≤ 0.48) :
    ∀ x : ℝ, 3000 ≤ x → x ≤ 10 ^ (7 : ℕ) →
      |IEANTN.li x - IEANTN.riemannPrimeCounting x| < √x / log x := by
  intro x hx1 hx2
  have hx_pos : 0 < x := by linarith
  have hlogx : 0 < log x := log_pos (by linarith)
  have hsqx : 0 < √x := Real.sqrt_pos.mpr hx_pos
  have hscale_pos : 0 < √x / log x := div_pos hsqx hlogx
  have hst := li_sub_riemannPrimeCounting_eq (a := 3000) (x := x) (by norm_num) hx1
  set C := IEANTN.li 3000 - IEANTN.riemannPrimeCounting 3000 -
    (3000 - Chebyshev.psi 3000) / log 3000
  change 0 ≤ C at hC_lo
  change C ≤ 0.48 at hC_hi
  -- Pointwise eq_6_2 bounds at x and on [3000, x]
  have heq_x := heq62 x (by linarith) (by norm_num at hx2 ⊢; linarith)
  have hpsi_upper : x - Chebyshev.psi x ≤ 0.81 * √x := (div_le_iff₀ hsqx).mp heq_x.2
  have hpsi_lower : -0.80 * √x ≤ x - Chebyshev.psi x := by
    have := (le_div_iff₀ hsqx).mp heq_x.1; linarith
  have hint_pos_bound : IntervalIntegrable (fun t : ℝ ↦ 1 / (√t * log t ^ 2)) volume 3000 x := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [uIcc_of_le hx1] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hl : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
    exact (continuousAt_const.div
      (Real.continuous_sqrt.continuousAt.mul ((continuousAt_log ht0.ne').pow 2))
      (mul_ne_zero (Real.sqrt_pos.mpr ht0).ne' (pow_ne_zero 2 hl))).continuousWithinAt
  have hint_ub : ∫ t in (3000 : ℝ)..x, (t - Chebyshev.psi t) / (t * log t ^ 2) ≤
      0.81 * ∫ t in (3000 : ℝ)..x, 1 / (√t * log t ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hx1
      (intervalIntegrable_t_sub_psi_div (by norm_num) hx1)
      (hint_pos_bound.const_mul 0.81) fun t ht ↦ ?_
    have ht0 : 0 < t := by linarith [ht.1]
    have hst' : 0 < √t := Real.sqrt_pos.mpr ht0
    have hlt' : 0 < log t := log_pos (by linarith [ht.1])
    have heq_t := heq62 t (by linarith [ht.1]) (by norm_num at hx2 ⊢; linarith [ht.2])
    have htu : t - Chebyshev.psi t ≤ 0.81 * √t := (div_le_iff₀ hst').mp heq_t.2
    have hmul_sq : √t * √t = t := Real.mul_self_sqrt ht0.le
    calc (t - Chebyshev.psi t) / (t * log t ^ 2)
        ≤ (0.81 * √t) / (t * log t ^ 2) := by gcongr
      _ = 0.81 * (1 / (√t * log t ^ 2)) := by
          field_simp [ht0.ne', hst'.ne', hlt'.ne']
          linarith [hmul_sq]
  have hint_lb : -(0.80 * ∫ t in (3000 : ℝ)..x, 1 / (√t * log t ^ 2)) ≤
      ∫ t in (3000 : ℝ)..x, (t - Chebyshev.psi t) / (t * log t ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on hx1
      ((hint_pos_bound.const_mul 0.80).neg)
      (intervalIntegrable_t_sub_psi_div (by norm_num) hx1) fun t ht ↦ ?_
    have ht0 : 0 < t := by linarith [ht.1]
    have hst' : 0 < √t := Real.sqrt_pos.mpr ht0
    have hlt' : 0 < log t := log_pos (by linarith [ht.1])
    have heq_t := heq62 t (by linarith [ht.1]) (by norm_num at hx2 ⊢; linarith [ht.2])
    have htl : -(0.80 * √t) ≤ t - Chebyshev.psi t := by
      have := (le_div_iff₀ hst').mp heq_t.1; linarith
    have hmul_sq : √t * √t = t := Real.mul_self_sqrt ht0.le
    calc -(0.80 * (1 / (√t * log t ^ 2)))
        = (-(0.80 * √t)) / (t * log t ^ 2) := by
          field_simp [ht0.ne', hst'.ne', hlt'.ne']
          linarith [hmul_sq]
      _ ≤ (t - Chebyshev.psi t) / (t * log t ^ 2) := by gcongr
  -- Relate integral from 3000..x to ∫_{knot 0}^{log x} hExp
  set u := log x
  have hu_ge8 : knot 0 ≤ u := by
    have h1 : knot 0 = 8 := by norm_num [knot]
    rw [h1]
    exact log_3000_ge_eight.trans (log_le_log (by norm_num) hx1)
  have hu_lt66 : u < knot 66 :=
    (log_le_log hx_pos hx2).trans_lt log_1e7_lt_knot66
  have hint_le_u : ∫ t in (3000 : ℝ)..x, 1 / (√t * log t ^ 2) ≤ ∫ s in knot 0..u, hExp s := by
    rw [integral_inv_sqrt_log_sq_eq (by norm_num) hx1]
    have h0_le : knot 0 ≤ log 3000 := by
      have h1 : knot 0 = 8 := by norm_num [knot]
      rw [h1]; exact log_3000_ge_eight
    have h3000_le_u : log 3000 ≤ u := log_le_log (by norm_num) hx1
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_hExp (by norm_num [knot]) h0_le)
      (intervalIntegrable_hExp (by linarith [log_3000_ge_eight]) h3000_le_u)
    have hnn : 0 ≤ ∫ s in knot 0..log 3000, hExp s :=
      intervalIntegral.integral_nonneg h0_le fun s _ ↦ by unfold hExp; positivity
    linarith
  -- Locate k ∈ {0..65} such that knot k ≤ u ≤ knot (k + 1)
  set k := ⌊8 * (u - 8)⌋₊
  have hu8_nn : 0 ≤ 8 * (u - 8) := by
    have : knot 0 = 8 := by norm_num [knot]
    linarith
  have hk_lt : k < 66 := by
    rw [Nat.floor_lt hu8_nn]
    have : knot 66 = 130 / 8 := by norm_num [knot]
    norm_num
    linarith
  have hu_ge_k : knot k ≤ u := by
    have hfl : (k : ℝ) ≤ 8 * (u - 8) := Nat.floor_le hu8_nn
    unfold knot; push_cast; linarith
  have hu_le_k1 : u ≤ knot (k + 1) := by
    have hfl : 8 * (u - 8) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    unfold knot; push_cast; linarith
  have ⟨hpos_lt, hneg_lt⟩ := large_grid_interval hk_lt hu_ge_k hu_le_k1
  set I := ∫ s in knot 0..u, hExp s
  have hsq_eq : √x = exp (u / 2) := by
    rw [← sqrt_exp_eq u, Real.exp_log hx_pos]
  have hlog_div_sq : log x / √x = u / exp (u / 2) := by rw [hsq_eq]
  have hlogx' : log x ≠ 0 := hlogx.ne'
  rw [abs_lt]
  constructor
  · -- Lower bound: -(√x / log x) < li x - π*(x)
    have h1 : -(0.80 * (√x / log x) + 0.80 * I) ≤
        IEANTN.li x - IEANTN.riemannPrimeCounting x := by
      have hdiv : -(0.80 * (√x / log x)) ≤ (x - Chebyshev.psi x) / u := by
        dsimp only [u]
        rw [show -(0.80 * (√x / log x)) = (-0.80 * √x) / log x by ring]
        gcongr
      linarith
    have h2 : 0.80 * (√x / log x) + 0.80 * I < √x / log x := by
      have hmul := mul_lt_mul_of_pos_right hneg_lt hscale_pos
      have heq : (0.80 + 0.80 * (u / exp (u / 2)) * I) * (√x / log x) =
          0.80 * (√x / log x) + 0.80 * I := by
        rw [← hlog_div_sq]; field_simp [hsqx.ne', hlogx']
      linarith
    linarith
  · -- Upper bound: li x - π*(x) < √x / log x
    have h1 : IEANTN.li x - IEANTN.riemannPrimeCounting x ≤
        0.81 * (√x / log x) + 0.81 * I + 0.48 := by
      have hdiv : (x - Chebyshev.psi x) / u ≤ 0.81 * (√x / log x) := by
        dsimp only [u]
        rw [show 0.81 * (√x / log x) = (0.81 * √x) / log x by ring]
        gcongr
      linarith
    have h2 : 0.81 * (√x / log x) + 0.81 * I + 0.48 < √x / log x := by
      have hmul := mul_lt_mul_of_pos_right hpos_lt hscale_pos
      have heq : (0.81 + 0.81 * (u / exp (u / 2)) * I +
          0.48 * (u / exp (u / 2))) * (√x / log x) =
          0.81 * (√x / log x) + 0.81 * I + 0.48 := by
        rw [← hlog_div_sq]; field_simp [hsqx.ne', hlogx']
      linarith
    linarith

end ButheNumericsRiemannPi.v1.Dev
