/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Nodes.Buthe.v1.Conclusions
import IEANTN.Nodes.ButheNumerics.v1.Conclusions
import IEANTN.Nodes.ButheTheorem2RiemannPi.v1.Conclusions
import Stieltjes
import BasepointCert

/-!
# Solution: `ButheTheorem2RiemannPi.v1`

Proves `ButheTheorem2RiemannPi.v1.challenge_theorem_2_li_minus_riemann_pi`, establishing Jan Büthe's
Theorem 2 equation (1.8) (`|li x - riemannPrimeCounting x| < √x / log x` for `2 ≤ x ≤ 10¹⁹`) from
`ButheNumerics.v1.li_minus_riemann_pi_below_1e7`, `ButheNumerics.v1.eq_6_2`, and
`Buthe.v1.table_1_interval_bounds`.

On `[2, 10⁷]` the conclusion is direct from `li_minus_riemann_pi_below_1e7`.
On `[10⁷, 10¹⁹]`, we apply the exact Stieltjes identity at basepoint `a = 100` (`Stieltjes`), the
certified basepoint bound `|C_100| ≤ 1` and antiderivative bound `∫_{100}^x dt/(√t log² t) ≤ G₃(x)`
(`BasepointCert`), and five piecewise regimes across `eq_6_2` and `Buthe.v1.table_1`:
1. `[10⁷, 5 · 10¹⁰]`: `eq_6_2` (`-0.80 ≤ R_ψ ≤ 0.81`).
2. `[5 · 10¹⁰, 3.2 · 10¹³]`: `eq_6_2` + `table_1` rows `4·10¹⁰`..`16·10¹²` (`-0.88 ≤ R_ψ ≤ 0.86`).
3. `[3.2 · 10¹³, 6.4 · 10¹³]`: `table_1` row `32·10¹²` (`-0.67 ≤ R_ψ(x) ≤ 0.93`) with a single
   integral split at `3.2 · 10¹³` and `G₃(3.2 · 10¹³) ≥ 0.70 · G₃(x)`.
4. `[6.4 · 10¹³, 6.4 · 10¹⁷]`: `table_1` rows `64·10¹²`..`32·10¹⁶` (`-0.88 ≤ R_ψ(x) ≤ 0.92`,
   `-0.88 ≤ R_ψ(t) ≤ 0.93` on `[100, x]`).
5. `[6.4 · 10¹⁷, 10¹⁹]`: `table_1` rows `64·10¹⁶`..`512·10¹⁶` (`-0.94 ≤ R_ψ ≤ 0.94`).
-/

namespace ButheTheorem2RiemannPiSol

open Real MeasureTheory Set Filter Topology IEANTN

/-! ### Analytic helpers for `G₃`, `log x / √x`, and Stieltjes integral bounds -/

private lemma integral_inv_sqrt_log_sq_le_G3_Icc {a x : ℝ}
    (ha : Real.exp 16 ≤ a) (hax : a ≤ x) :
    ∫ t in a..x, 1 / (Real.sqrt t * (Real.log t) ^ 2) ≤ G3 x - G3 a := by
  have he16_gt1 : (1 : ℝ) < Real.exp 16 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
  have ha_gt1 : (1 : ℝ) < a := lt_of_lt_of_le he16_gt1 ha
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ => 1 / (Real.sqrt t * (Real.log t) ^ 2) *
        (1 + 24 / (Real.log t) ^ 2 - 384 / (Real.log t) ^ 3)) volume a x := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hax]
    refine (contOn_inv_sqrt_log_sq ha_gt1 hax).mono (by rw [uIcc_of_le hax]) |>.mul ?_
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le ha_gt1 ht.1
    have hlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have hc1 : ContinuousAt (fun s : ℝ => 1 + 24 / (Real.log s) ^ 2) t :=
      continuousAt_const.add (continuousAt_const.div ((continuousAt_log (by linarith)).pow 2)
        (pow_ne_zero 2 hlog))
    have hc2 : ContinuousAt (fun s : ℝ => 384 / (Real.log s) ^ 3) t :=
      continuousAt_const.div ((continuousAt_log (by linarith)).pow 3) (pow_ne_zero 3 hlog)
    exact (hc1.sub hc2).continuousWithinAt
  have hFTC : ∫ t in a..x,
      1 / (Real.sqrt t * (Real.log t) ^ 2) *
        (1 + 24 / (Real.log t) ^ 2 - 384 / (Real.log t) ^ 3) = G3 x - G3 a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) hint_rhs
    rw [uIcc_of_le hax] at ht
    exact hasDerivAt_G3 (lt_of_lt_of_le ha_gt1 ht.1)
  rw [← hFTC]
  refine intervalIntegral.integral_mono_on hax
    (contOn_inv_sqrt_log_sq ha_gt1 hax).intervalIntegrable hint_rhs fun t ht ↦ ?_
  have hlog16 : (16 : ℝ) ≤ Real.log t := by
    have := Real.log_le_log (Real.exp_pos 16) (ha.trans ht.1)
    rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log t := by linarith
  have hfac : (1 : ℝ) ≤ 1 + 24 / (Real.log t) ^ 2 - 384 / (Real.log t) ^ 3 := by
    have hdiff : 24 / (Real.log t) ^ 2 - 384 / (Real.log t) ^ 3 =
        24 * (Real.log t - 16) / (Real.log t) ^ 3 := by
      field_simp; ring
    have hnn : 0 ≤ 24 * (Real.log t - 16) / (Real.log t) ^ 3 :=
      div_nonneg (by linarith) (pow_nonneg hlog_pos.le 3)
    linarith
  have hbase : 0 ≤ 1 / (Real.sqrt t * (Real.log t) ^ 2) := by positivity
  nlinarith

private lemma log_ge_of_exp_split {x c : ℝ} (n : ℕ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hc : c = (n : ℝ) + r)
    (hx : (2.7182818286 : ℝ) ^ n *
      (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 100) ≤ x) :
    c ≤ Real.log x := by
  have hexp : Real.exp c ≤ x := exp_split_le n hr0 hr1 hc hx
  have hlog := Real.log_le_log (Real.exp_pos c) hexp
  rwa [Real.log_exp] at hlog

private lemma log_div_sqrt_le {x u_lo c_eps : ℝ} (n : ℕ)
    (hx : 0 < x) (hu : 2 ≤ u_lo) (hlog : u_lo ≤ Real.log x)
    (hn : (n : ℝ) ≤ u_lo / 2) (hc : u_lo / (2.7182818283 : ℝ) ^ n ≤ c_eps) :
    Real.log x / Real.sqrt x ≤ c_eps := by
  let φ : ℝ → ℝ := fun u => u * Real.exp (-(u / 2))
  have hderiv : ∀ u : ℝ, HasDerivAt φ ((1 - u / 2) * Real.exp (-(u / 2))) u := by
    intro u
    have he : HasDerivAt (fun v : ℝ => Real.exp (-(v / 2)))
        (Real.exp (-(u / 2)) * (-(1 / 2))) u := by
      have hlin : HasDerivAt (fun v : ℝ => -(v / 2)) (-(1 / 2)) u :=
        ((hasDerivAt_id u).div_const 2).neg
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-(u / 2))).comp u hlin
    refine ((hasDerivAt_id u).mul he).congr_deriv ?_
    simp only [id_eq]; ring
  have hanti : AntitoneOn φ (Ici 2) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 2) ?_ ?_ ?_
    · intro u _; exact (hderiv u).continuousAt.continuousWithinAt
    · intro u _; exact (hderiv u).differentiableAt.differentiableWithinAt
    · intro u hu_mem
      have hu2 : 2 ≤ u := mem_Ici.mp (interior_subset hu_mem)
      rw [(hderiv u).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have hsqrt : Real.sqrt x = Real.exp (Real.log x / 2) := by
    rw [Real.sqrt_eq_iff_eq_sq hx.le (Real.exp_pos _).le, sq, ← Real.exp_add]
    have hadd : Real.log x / 2 + Real.log x / 2 = Real.log x := by ring
    rw [hadd, Real.exp_log hx]
  have hphi_x : Real.log x / Real.sqrt x = φ (Real.log x) := by
    simp only [φ, hsqrt, Real.exp_neg, div_eq_mul_inv]
  have hphi_le : φ (Real.log x) ≤ φ u_lo :=
    hanti (mem_Ici.mpr hu) (mem_Ici.mpr (hu.trans hlog)) hlog
  have hexp_ge : (2.7182818283 : ℝ) ^ n ≤ Real.exp (u_lo / 2) :=
    (exp_ge_pow_nat n).trans (Real.exp_le_exp.mpr hn)
  have hphi_u : φ u_lo = u_lo / Real.exp (u_lo / 2) := by
    simp only [φ, Real.exp_neg, div_eq_mul_inv]
  calc Real.log x / Real.sqrt x
      = φ (Real.log x) := hphi_x
    _ ≤ φ u_lo := hphi_le
    _ = u_lo / Real.exp (u_lo / 2) := hphi_u
    _ ≤ u_lo / (2.7182818283 : ℝ) ^ n :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) hexp_ge
    _ ≤ c_eps := hc

private lemma integral_psi_bounds_on {a b c_lo c_hi : ℝ}
    (ha : 1 < a) (hab : a ≤ b)
    (hR : ∀ t ∈ Icc a b,
      -c_lo ≤ (t - Chebyshev.psi t) / Real.sqrt t ∧
      (t - Chebyshev.psi t) / Real.sqrt t ≤ c_hi) :
    -c_lo * (∫ t in a..b, 1 / (Real.sqrt t * (Real.log t) ^ 2)) ≤
      ∫ t in a..b, (t - Chebyshev.psi t) / (t * (Real.log t) ^ 2) ∧
    ∫ t in a..b, (t - Chebyshev.psi t) / (t * (Real.log t) ^ 2) ≤
      c_hi * (∫ t in a..b, 1 / (Real.sqrt t * (Real.log t) ^ 2)) := by
  have hint_psi := intervalIntegrable_sub_psi_div ha hab
  have hint_w : IntervalIntegrable (fun t : ℝ => 1 / (Real.sqrt t * (Real.log t) ^ 2)) volume a b :=
    (contOn_inv_sqrt_log_sq ha hab).intervalIntegrable
  have hrew : ∀ t ∈ Icc a b,
      (t - Chebyshev.psi t) / (t * (Real.log t) ^ 2) =
        ((t - Chebyshev.psi t) / Real.sqrt t) * (1 / (Real.sqrt t * (Real.log t) ^ 2)) := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
    have hsq0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
    have hl0 : Real.log t ≠ 0 := (Real.log_pos (lt_of_lt_of_le ha ht.1)).ne'
    have htne : t ≠ 0 := ht0.ne'
    calc (t - Chebyshev.psi t) / (t * (Real.log t) ^ 2)
        = (t - Chebyshev.psi t) / ((Real.sqrt t * Real.sqrt t) * (Real.log t) ^ 2) := by rw [hsq]
      _ = ((t - Chebyshev.psi t) / Real.sqrt t) * (1 / (Real.sqrt t * (Real.log t) ^ 2)) := by
          field_simp
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab (hint_w.const_mul (-c_lo)) hint_psi fun t ht => ?_
    rw [hrew t ht]
    exact mul_le_mul_of_nonneg_right (hR t ht).1 (by positivity)
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab hint_psi (hint_w.const_mul c_hi) fun t ht => ?_
    rw [hrew t ht]
    exact mul_le_mul_of_nonneg_right (hR t ht).2 (by positivity)

private lemma G3_lower_of_le_two_mul {a x : ℝ}
    (ha : 1 < a) (hax : a ≤ x) (hx2a : x ≤ 2 * a) :
    0.70 * G3 x ≤ G3 a := by
  have ha0 : 0 < a := by linarith
  have hx0 : 0 < x := by linarith
  have hsqrt_le : 0.70 * Real.sqrt x ≤ Real.sqrt a := by
    have hsq : (0.70 * Real.sqrt x) ^ 2 ≤ (Real.sqrt a) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hx0.le, Real.sq_sqrt ha0.le]
      nlinarith
    have hsum : 0 < 0.70 * Real.sqrt x + Real.sqrt a := by positivity
    nlinarith
  have hla : 0 < Real.log a := Real.log_pos ha
  have hlx : 0 < Real.log x := Real.log_pos (lt_of_lt_of_le ha hax)
  have hlog_le : Real.log a ≤ Real.log x := Real.log_le_log ha0 hax
  have hpoly : 2 / (Real.log x) ^ 2 + 8 / (Real.log x) ^ 3 + 96 / (Real.log x) ^ 4 ≤
      2 / (Real.log a) ^ 2 + 8 / (Real.log a) ^ 3 + 96 / (Real.log a) ^ 4 := by
    have h2 : 2 / (Real.log x) ^ 2 ≤ 2 / (Real.log a) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos hla 2) (pow_le_pow_left₀ hla.le hlog_le 2)
    have h3 : 8 / (Real.log x) ^ 3 ≤ 8 / (Real.log a) ^ 3 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos hla 3) (pow_le_pow_left₀ hla.le hlog_le 3)
    have h4 : 96 / (Real.log x) ^ 4 ≤ 96 / (Real.log a) ^ 4 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos hla 4) (pow_le_pow_left₀ hla.le hlog_le 4)
    linarith
  have hG_eq : ∀ t : ℝ, G3 t =
      Real.sqrt t * (2 / (Real.log t) ^ 2 + 8 / (Real.log t) ^ 3 + 96 / (Real.log t) ^ 4) := by
    intro t; unfold G3; ring
  rw [hG_eq x, hG_eq a, ← mul_assoc]
  exact mul_le_mul hsqrt_le hpoly (by positivity) (Real.sqrt_nonneg a)

private lemma bound_from_integral_G3
    {x d_lo d_hi k_lo k_hi u_lo c_eps : ℝ}
    (hx_e16 : Real.exp 16 ≤ x)
    (hu_pos : 0 < u_lo) (hlog_ge : u_lo ≤ Real.log x)
    (hceps : Real.log x / Real.sqrt x ≤ c_eps)
    (hk_lo_nn : 0 ≤ k_lo) (hk_hi_nn : 0 ≤ k_hi)
    (hR_x : -d_lo ≤ (x - Chebyshev.psi x) / Real.sqrt x ∧
            (x - Chebyshev.psi x) / Real.sqrt x ≤ d_hi)
    (hint_lo : -k_lo * G3 x ≤ ∫ t in (100 : ℝ)..x, (t - Chebyshev.psi t) / (t * (Real.log t) ^ 2))
    (hint_hi : ∫ t in (100 : ℝ)..x, (t - Chebyshev.psi t) / (t * (Real.log t) ^ 2) ≤ k_hi * G3 x)
    (hup : d_hi + k_hi * (2 / u_lo + 8 / u_lo ^ 2 + 96 / u_lo ^ 3) + c_eps < 1)
    (hdn : d_lo + k_lo * (2 / u_lo + 8 / u_lo ^ 2 + 96 / u_lo ^ 3) + c_eps < 1) :
    |li x - riemannPrimeCounting x| < Real.sqrt x / Real.log x := by
  have h100_le_e16 : (100 : ℝ) ≤ Real.exp 16 := by
    have he16 := exp_ge_pow_nat 16
    have hnum : (100 : ℝ) ≤ (2.7182818283 : ℝ) ^ 16 := by norm_num
    exact hnum.trans (by simpa using he16)
  have h100_x : (100 : ℝ) ≤ x := h100_le_e16.trans hx_e16
  have hx0 : 0 < x := by linarith
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hlog_pos : 0 < Real.log x := lt_of_lt_of_le hu_pos hlog_ge
  set S := Real.sqrt x / Real.log x with hS_def
  have hS_pos : 0 < S := div_pos hsq_pos hlog_pos
  -- Identity at basepoint a = 100
  have hid := li_sub_riemannPi_eq (a := 100) (by norm_num) h100_x
  have hC := abs_le.mp abs_C100_le_one
  -- Scale basepoint constant `1` into units of `S = √x / log x`
  have h1_le : (1 : ℝ) ≤ c_eps * S := by
    have hprod : (Real.log x / Real.sqrt x) * S = 1 := by
      rw [hS_def]; field_simp
    have hmul : (Real.log x / Real.sqrt x) * S ≤ c_eps * S :=
      mul_le_mul_of_nonneg_right hceps hS_pos.le
    linarith
  -- Bound `(x - ψ(x)) / log x` in units of `S`
  have hmain_eq : (x - Chebyshev.psi x) / Real.log x =
      ((x - Chebyshev.psi x) / Real.sqrt x) * S := by
    rw [hS_def]; field_simp
  have hmain_hi : (x - Chebyshev.psi x) / Real.log x ≤ d_hi * S := by
    rw [hmain_eq]; exact mul_le_mul_of_nonneg_right hR_x.2 hS_pos.le
  have hmain_lo : -d_lo * S ≤ (x - Chebyshev.psi x) / Real.log x := by
    rw [hmain_eq]; exact mul_le_mul_of_nonneg_right hR_x.1 hS_pos.le
  -- Bound `G3 x` in units of `S`
  have hG3_eq : G3 x = S * (2 / Real.log x + 8 / (Real.log x) ^ 2 + 96 / (Real.log x) ^ 3) := by
    unfold G3; rw [hS_def]; ring
  have hrat_le : 2 / Real.log x + 8 / (Real.log x) ^ 2 + 96 / (Real.log x) ^ 3 ≤
      2 / u_lo + 8 / u_lo ^ 2 + 96 / u_lo ^ 3 := by
    have h1 : 2 / Real.log x ≤ 2 / u_lo := div_le_div_of_nonneg_left (by norm_num) hu_pos hlog_ge
    have h2 : 8 / (Real.log x) ^ 2 ≤ 8 / u_lo ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos hu_pos 2) (pow_le_pow_left₀ hu_pos.le hlog_ge 2)
    have h3 : 96 / (Real.log x) ^ 3 ≤ 96 / u_lo ^ 3 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos hu_pos 3) (pow_le_pow_left₀ hu_pos.le hlog_ge 3)
    linarith
  have hG3_le : G3 x ≤ (2 / u_lo + 8 / u_lo ^ 2 + 96 / u_lo ^ 3) * S := by
    rw [hG3_eq, mul_comm]
    exact mul_le_mul_of_nonneg_right hrat_le hS_pos.le
  have hG3_hi : k_hi * G3 x ≤ k_hi * (2 / u_lo + 8 / u_lo ^ 2 + 96 / u_lo ^ 3) * S := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hG3_le hk_hi_nn
  have hG3_lo : -(k_lo * (2 / u_lo + 8 / u_lo ^ 2 + 96 / u_lo ^ 3) * S) ≤ -k_lo * G3 x := by
    have h := mul_le_mul_of_nonneg_left hG3_le hk_lo_nn
    linarith
  -- Combine all three terms
  rw [abs_lt, hid]
  constructor
  · have hlt : (d_lo + k_lo * (2 / u_lo + 8 / u_lo ^ 2 + 96 / u_lo ^ 3) + c_eps) * S < 1 * S :=
      mul_lt_mul_of_pos_right hdn hS_pos
    linarith [hC.1, h1_le, hmain_lo, hint_lo, hG3_lo]
  · have hlt : (d_hi + k_hi * (2 / u_lo + 8 / u_lo ^ 2 + 96 / u_lo ^ 3) + c_eps) * S < 1 * S :=
      mul_lt_mul_of_pos_right hup hS_pos
    linarith [hC.2, h1_le, hmain_hi, hint_hi, hG3_hi]

/-! ### Piecewise `R_ψ` table chaining across `eq_6_2` and `Buthe.v1.table_1` -/

private lemma cover_step (hT : Buthe.v1.table_1_interval_bounds)
    {A B a mlo mhi lo hi : ℝ}
    (hprev : ∀ t : ℝ, A ≤ t → t ≤ B →
      lo ≤ (t - Chebyshev.psi t) / Real.sqrt t ∧ (t - Chebyshev.psi t) / Real.sqrt t ≤ hi)
    (hmem : (a, mlo, mhi) ∈ Buthe.v1.table_1)
    (haB : a ≤ B) (hlo : lo ≤ mlo) (hhi : mhi ≤ hi) :
    ∀ t : ℝ, A ≤ t → t ≤ 2 * a →
      lo ≤ (t - Chebyshev.psi t) / Real.sqrt t ∧ (t - Chebyshev.psi t) / Real.sqrt t ≤ hi := by
  intro t htA ht2a
  rcases le_or_gt t B with hle | hgt
  · exact hprev t htA hle
  · have h := hT (a, mlo, mhi) hmem t (by linarith) ht2a
    exact ⟨hlo.trans h.1, h.2.trans hhi⟩

private lemma R_psi_on_reg2 (h62 : ButheNumerics.v1.eq_6_2)
    (hT : Buthe.v1.table_1_interval_bounds) :
    ∀ t : ℝ, 100 ≤ t → t ≤ 32 * 10 ^ (12 : ℕ) →
      -0.88 ≤ (t - Chebyshev.psi t) / Real.sqrt t ∧
      (t - Chebyshev.psi t) / Real.sqrt t ≤ 0.86 := by
  have h0 : ∀ t : ℝ, 100 ≤ t → t ≤ 5 * 10 ^ (10 : ℕ) →
      -0.88 ≤ (t - Chebyshev.psi t) / Real.sqrt t ∧
      (t - Chebyshev.psi t) / Real.sqrt t ≤ 0.86 := by
    intro t ht1 ht2
    have h := h62 t ht1 ht2
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have h1 := cover_step hT h0
    (show (4 * 10 ^ 10, -0.73, 0.80) ∈ Buthe.v1.table_1 by simp [Buthe.v1.table_1])
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := cover_step hT h1
    (show (8 * 10 ^ 10, -0.80, 0.86) ∈ Buthe.v1.table_1 by simp [Buthe.v1.table_1])
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := cover_step hT h2
    (show (16 * 10 ^ 10, -0.88, 0.68) ∈ Buthe.v1.table_1 by simp [Buthe.v1.table_1])
    (by norm_num) (by norm_num) (by norm_num)
  have h4 := cover_step hT h3
    (show (32 * 10 ^ 10, -0.88, 0.78) ∈ Buthe.v1.table_1 by simp [Buthe.v1.table_1])
    (by norm_num) (by norm_num) (by norm_num)
  have h5 := cover_step hT h4
    (show (64 * 10 ^ 10, -0.66, 0.74) ∈ Buthe.v1.table_1 by simp [Buthe.v1.table_1])
    (by norm_num) (by norm_num) (by norm_num)
  have h6 := cover_step hT h5
    (show (10 ^ 12, -0.80, 0.81) ∈ Buthe.v1.table_1 by simp [Buthe.v1.table_1])
    (by norm_num) (by norm_num) (by norm_num)
  have h7 := cover_step hT h6
    (show (2 * 10 ^ 12, -0.79, 0.76) ∈ Buthe.v1.table_1 by simp [Buthe.v1.table_1])
    (by norm_num) (by norm_num) (by norm_num)
  have h8 := cover_step hT h7
    (show (4 * 10 ^ 12, -0.73, 0.73) ∈ Buthe.v1.table_1 by simp [Buthe.v1.table_1])
    (by norm_num) (by norm_num) (by norm_num)
  have h9 := cover_step hT h8
    (show (8 * 10 ^ 12, -0.80, 0.76) ∈ Buthe.v1.table_1 by simp [Buthe.v1.table_1])
    (by norm_num) (by norm_num) (by norm_num)
  have h10 := cover_step hT h9
    (show (16 * 10 ^ 12, -0.80, 0.68) ∈ Buthe.v1.table_1 by simp [Buthe.v1.table_1])
    (by norm_num) (by norm_num) (by norm_num)
  intro t ht1 ht2
  exact h10 t ht1 (by linarith)

private lemma R_psi_on_reg4_local (hT : Buthe.v1.table_1_interval_bounds) :
    ∀ t : ℝ, 64 * 10 ^ (12 : ℕ) ≤ t → t ≤ 64 * 10 ^ (16 : ℕ) →
      -0.88 ≤ (t - Chebyshev.psi t) / Real.sqrt t ∧
      (t - Chebyshev.psi t) / Real.sqrt t ≤ 0.92 := by
  have h0 : ∀ t : ℝ, 64 * 10 ^ (12 : ℕ) ≤ t → t ≤ 2 * (64 * 10 ^ (12 : ℕ)) →
      -0.88 ≤ (t - Chebyshev.psi t) / Real.sqrt t ∧
      (t - Chebyshev.psi t) / Real.sqrt t ≤ 0.92 := by
    intro t ht1 ht2
    have h := hT (64 * 10 ^ 12, -0.78, 0.77) (by simp [Buthe.v1.table_1]) t ht1 ht2
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have h1 := cover_step hT h0
    (show (10 ^ 14, -0.79, 0.72) ∈ Buthe.v1.table_1 by simp [Buthe.v1.table_1])
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := cover_step hT h1
    (show (2 * 10 ^ 14, -0.60, 0.76) ∈ Buthe.v1.table_1 by simp [Buthe.v1.table_1])
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := cover_step hT h2
    (show (4 * 10 ^ 14, -0.65, 0.73) ∈ Buthe.v1.table_1 by simp [Buthe.v1.table_1])
    (by norm_num) (by norm_num) (by norm_num)
  have h4 := cover_step hT h3
    (show (8 * 10 ^ 14, -0.81, 0.88) ∈ Buthe.v1.table_1 by simp [Buthe.v1.table_1])
    (by norm_num) (by norm_num) (by norm_num)
  have h5 := cover_step hT h4
    (show (16 * 10 ^ 14, -0.66, 0.86) ∈ Buthe.v1.table_1 by simp [Buthe.v1.table_1])
    (by norm_num) (by norm_num) (by norm_num)
  have h6 := cover_step hT h5
    (show (32 * 10 ^ 14, -0.74, 0.86) ∈ Buthe.v1.table_1 by simp [Buthe.v1.table_1])
    (by norm_num) (by norm_num) (by norm_num)
  have h7 := cover_step hT h6
    (show (64 * 10 ^ 14, -0.73, 0.66) ∈ Buthe.v1.table_1 by simp [Buthe.v1.table_1])
    (by norm_num) (by norm_num) (by norm_num)
  have h8 := cover_step hT h7
    (show (10 ^ 16, -0.88, 0.74) ∈ Buthe.v1.table_1 by simp [Buthe.v1.table_1])
    (by norm_num) (by norm_num) (by norm_num)
  have h9 := cover_step hT h8
    (show (2 * 10 ^ 16, -0.87, 0.70) ∈ Buthe.v1.table_1 by simp [Buthe.v1.table_1])
    (by norm_num) (by norm_num) (by norm_num)
  have h10 := cover_step hT h9
    (show (4 * 10 ^ 16, -0.65, 0.73) ∈ Buthe.v1.table_1 by simp [Buthe.v1.table_1])
    (by norm_num) (by norm_num) (by norm_num)
  have h11 := cover_step hT h10
    (show (8 * 10 ^ 16, -0.82, 0.77) ∈ Buthe.v1.table_1 by simp [Buthe.v1.table_1])
    (by norm_num) (by norm_num) (by norm_num)
  have h12 := cover_step hT h11
    (show (16 * 10 ^ 16, -0.71, 0.92) ∈ Buthe.v1.table_1 by simp [Buthe.v1.table_1])
    (by norm_num) (by norm_num) (by norm_num)
  have h13 := cover_step hT h12
    (show (32 * 10 ^ 16, -0.78, 0.71) ∈ Buthe.v1.table_1 by simp [Buthe.v1.table_1])
    (by norm_num) (by norm_num) (by norm_num)
  intro t ht1 ht2
  exact h13 t ht1 (by linarith)

private lemma R_psi_on_reg4_all (h62 : ButheNumerics.v1.eq_6_2)
    (hT : Buthe.v1.table_1_interval_bounds) :
    ∀ t : ℝ, 100 ≤ t → t ≤ 64 * 10 ^ (16 : ℕ) →
      -0.88 ≤ (t - Chebyshev.psi t) / Real.sqrt t ∧
      (t - Chebyshev.psi t) / Real.sqrt t ≤ 0.93 := by
  have hr2 := R_psi_on_reg2 h62 hT
  have hr4 := R_psi_on_reg4_local hT
  intro t ht1 ht2
  rcases le_or_gt t (32 * 10 ^ (12 : ℕ)) with h1 | h1
  · have h := hr2 t ht1 h1
    exact ⟨h.1, by linarith [h.2]⟩
  · rcases le_or_gt t (64 * 10 ^ (12 : ℕ)) with h2 | h2
    · have h := hT (32 * 10 ^ 12, -0.67, 0.93) (by simp [Buthe.v1.table_1]) t
        (by linarith) (by linarith)
      exact ⟨by linarith [h.1], h.2⟩
    · have h := hr4 t h2.le ht2
      exact ⟨h.1, by linarith [h.2]⟩

private lemma R_psi_on_reg5_all (h62 : ButheNumerics.v1.eq_6_2)
    (hT : Buthe.v1.table_1_interval_bounds) :
    ∀ t : ℝ, 100 ≤ t → t ≤ 10 ^ (19 : ℕ) →
      -0.94 ≤ (t - Chebyshev.psi t) / Real.sqrt t ∧
      (t - Chebyshev.psi t) / Real.sqrt t ≤ 0.94 := by
  have hr4 := R_psi_on_reg4_all h62 hT
  have h0 : ∀ t : ℝ, 100 ≤ t → t ≤ 64 * 10 ^ (16 : ℕ) →
      -0.94 ≤ (t - Chebyshev.psi t) / Real.sqrt t ∧
      (t - Chebyshev.psi t) / Real.sqrt t ≤ 0.94 := by
    intro t ht1 ht2
    have h := hr4 t ht1 ht2
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have h1 := cover_step hT h0
    (show (64 * 10 ^ 16, -0.94, 0.82) ∈ Buthe.v1.table_1 by simp [Buthe.v1.table_1])
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := cover_step hT h1
    (show (128 * 10 ^ 16, -0.94, 0.75) ∈ Buthe.v1.table_1 by simp [Buthe.v1.table_1])
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := cover_step hT h2
    (show (256 * 10 ^ 16, -0.82, 0.86) ∈ Buthe.v1.table_1 by simp [Buthe.v1.table_1])
    (by norm_num) (by norm_num) (by norm_num)
  have h4 := cover_step hT h3
    (show (512 * 10 ^ 16, -0.83, 0.94) ∈ Buthe.v1.table_1 by simp [Buthe.v1.table_1])
    (by norm_num) (by norm_num) (by norm_num)
  intro t ht1 ht2
  exact h4 t ht1 (by linarith)

/-! ### Helper for uniform-bound regimes -/

private lemma bound_from_uniform
    {x d_lo d_hi c_lo c_hi u_lo c_eps : ℝ}
    (hx_e16 : Real.exp 16 ≤ x)
    (hu_pos : 0 < u_lo) (hlog_ge : u_lo ≤ Real.log x)
    (hceps : Real.log x / Real.sqrt x ≤ c_eps)
    (hc_lo_nn : 0 ≤ c_lo) (hc_hi_nn : 0 ≤ c_hi)
    (hR_x : -d_lo ≤ (x - Chebyshev.psi x) / Real.sqrt x ∧
            (x - Chebyshev.psi x) / Real.sqrt x ≤ d_hi)
    (hR_int : ∀ t ∈ Icc (100 : ℝ) x,
            -c_lo ≤ (t - Chebyshev.psi t) / Real.sqrt t ∧
            (t - Chebyshev.psi t) / Real.sqrt t ≤ c_hi)
    (hup : d_hi + c_hi * (2 / u_lo + 8 / u_lo ^ 2 + 96 / u_lo ^ 3) + c_eps < 1)
    (hdn : d_lo + c_lo * (2 / u_lo + 8 / u_lo ^ 2 + 96 / u_lo ^ 3) + c_eps < 1) :
    |li x - riemannPrimeCounting x| < Real.sqrt x / Real.log x := by
  have h100_le_e16 : (100 : ℝ) ≤ Real.exp 16 := by
    have he16 := exp_ge_pow_nat 16
    have hnum : (100 : ℝ) ≤ (2.7182818283 : ℝ) ^ 16 := by norm_num
    exact hnum.trans (by simpa using he16)
  have h100_x : (100 : ℝ) ≤ x := h100_le_e16.trans hx_e16
  have hint := integral_psi_bounds_on (a := 100) (b := x) (by norm_num) h100_x hR_int
  have hG := integral_100_le_G3 hx_e16
  have hint_hi : ∫ t in (100 : ℝ)..x, (t - Chebyshev.psi t) / (t * (Real.log t) ^ 2) ≤ c_hi * G3 x :=
    hint.2.trans (mul_le_mul_of_nonneg_left hG hc_hi_nn)
  have hint_lo : -c_lo * G3 x ≤ ∫ t in (100 : ℝ)..x, (t - Chebyshev.psi t) / (t * (Real.log t) ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hG hc_lo_nn
    linarith [hint.1]
  exact bound_from_integral_G3 hx_e16 hu_pos hlog_ge hceps hc_lo_nn hc_hi_nn hR_x hint_lo hint_hi hup hdn

end ButheTheorem2RiemannPiSol

open ButheTheorem2RiemannPiSol

theorem ButheTheorem2RiemannPi.v1.challenge_theorem_2_li_minus_riemann_pi
    (buthenumerics_v1_li_minus_riemann_pi_below_1e7 : ButheNumerics.v1.li_minus_riemann_pi_below_1e7)
    (buthenumerics_v1_eq_6_2 : ButheNumerics.v1.eq_6_2)
    (buthe_v1_table_1_interval_bounds : Buthe.v1.table_1_interval_bounds) :
    ButheTheorem2RiemannPi.v1.theorem_2_li_minus_riemann_pi := by
  intro x hx2 hx_le
  -- Range 0: [2, 10^7] directly from `ButheNumerics.v1.li_minus_riemann_pi_below_1e7`
  rcases le_or_gt x (10 ^ (7 : ℕ)) with h_low | h_high
  · simpa [IEANTN.margin] using buthenumerics_v1_li_minus_riemann_pi_below_1e7 x hx2 h_low
  -- Common base lower bound `exp 16 ≤ 10^7 < x`
  have he16_le_1e7 : Real.exp 16 ≤ (10 : ℝ) ^ (7 : ℕ) := by
    have h := exp_le_pow_nat 16
    have hnum : (2.7182818286 : ℝ) ^ 16 ≤ (10 : ℝ) ^ (7 : ℕ) := by norm_num
    exact (by simpa using h : Real.exp 16 ≤ (2.7182818286 : ℝ) ^ 16).trans hnum
  have hx_e16 : Real.exp 16 ≤ x := he16_le_1e7.trans h_high.le
  have hx0 : 0 < x := by linarith
  -- Regime 1: (10^7, 5 * 10^10]
  rcases le_or_gt x (5 * 10 ^ (10 : ℕ)) with h1 | h1
  · have hlog : (16.118 : ℝ) ≤ Real.log x :=
      (log_ge_of_exp_split 16 (r := 0.118) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
        (Real.log_le_log (by norm_num) h_high.le)
    have hceps : Real.log x / Real.sqrt x ≤ 0.0055 :=
      log_div_sqrt_le 8 hx0 (by norm_num) hlog (by norm_num) (by norm_num)
    exact bound_from_uniform (d_lo := 0.8) (d_hi := 0.81) (c_lo := 0.8) (c_hi := 0.81)
      (u_lo := 16.118) (c_eps := 0.0055)
      hx_e16 (by norm_num) hlog hceps (by norm_num) (by norm_num)
      (buthenumerics_v1_eq_6_2 x (by linarith) h1)
      (fun t ht => buthenumerics_v1_eq_6_2 t ht.1 (ht.2.trans h1))
      (by norm_num) (by norm_num)
  -- Regime 2: (5 * 10^10, 32 * 10^12]
  rcases le_or_gt x (32 * 10 ^ (12 : ℕ)) with h2 | h2
  · have hr2 := R_psi_on_reg2 buthenumerics_v1_eq_6_2 buthe_v1_table_1_interval_bounds
    have hlog : (24.63 : ℝ) ≤ Real.log x :=
      (log_ge_of_exp_split 24 (r := 0.63) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
        (Real.log_le_log (by norm_num) h1.le)
    have hceps : Real.log x / Real.sqrt x ≤ 0.0002 :=
      log_div_sqrt_le 12 hx0 (by norm_num) hlog (by norm_num) (by norm_num)
    exact bound_from_uniform (d_lo := 0.88) (d_hi := 0.86) (c_lo := 0.88) (c_hi := 0.86)
      (u_lo := 24.63) (c_eps := 0.0002)
      hx_e16 (by norm_num) hlog hceps (by norm_num) (by norm_num)
      (hr2 x (by linarith) h2)
      (fun t ht => hr2 t ht.1 (ht.2.trans h2))
      (by norm_num) (by norm_num)
  -- Regime 3: (32 * 10^12, 64 * 10^12] with a single split at a = 32 * 10^12
  rcases le_or_gt x (64 * 10 ^ (12 : ℕ)) with h3 | h3
  · set a : ℝ := 32 * 10 ^ (12 : ℕ) with ha_def
    have hr2 := R_psi_on_reg2 buthenumerics_v1_eq_6_2 buthe_v1_table_1_interval_bounds
    have hr3 : ∀ t : ℝ, a ≤ t → t ≤ 2 * a →
        -0.67 ≤ (t - Chebyshev.psi t) / Real.sqrt t ∧
        (t - Chebyshev.psi t) / Real.sqrt t ≤ 0.93 := by
      intro t ht1 ht2
      exact buthe_v1_table_1_interval_bounds (32 * 10 ^ 12, -0.67, 0.93)
        (by simp [Buthe.v1.table_1]) t ht1 ht2
    have hR_x : -0.67 ≤ (x - Chebyshev.psi x) / Real.sqrt x ∧
        (x - Chebyshev.psi x) / Real.sqrt x ≤ 0.93 :=
      hr3 x h2.le (by linarith)
    have ha_e16 : Real.exp 16 ≤ a := he16_le_1e7.trans (by norm_num [ha_def])
    have h100_a : (100 : ℝ) ≤ a := by norm_num [ha_def]
    have ha_x : a ≤ x := h2.le
    -- Split integral at `a = 32 * 10^12`
    have hsplit : ∫ t in (100 : ℝ)..x, (t - Chebyshev.psi t) / (t * (Real.log t) ^ 2) =
        (∫ t in (100 : ℝ)..a, (t - Chebyshev.psi t) / (t * (Real.log t) ^ 2)) +
        ∫ t in a..x, (t - Chebyshev.psi t) / (t * (Real.log t) ^ 2) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sub_psi_div (by norm_num) h100_a)
        (intervalIntegrable_sub_psi_div (by norm_num [ha_def]) ha_x)).symm
    -- Upper bound: 0.86 * G3 a + 0.93 * (G3 x - G3 a) = 0.93 * G3 x - 0.07 * G3 a ≤ 0.881 * G3 x
    have hint_100_a := integral_psi_bounds_on (a := 100) (b := a) (by norm_num) h100_a
      (fun t ht => hr2 t ht.1 ht.2)
    have hint_a_x := integral_psi_bounds_on (a := a) (b := x) (by norm_num [ha_def]) ha_x
      (fun t ht => hr3 t ht.1 (by linarith [ht.2]))
    have hG_a : ∫ t in (100 : ℝ)..a, 1 / (Real.sqrt t * (Real.log t) ^ 2) ≤ G3 a :=
      integral_100_le_G3 ha_e16
    have hG_ax : ∫ t in a..x, 1 / (Real.sqrt t * (Real.log t) ^ 2) ≤ G3 x - G3 a :=
      integral_inv_sqrt_log_sq_le_G3_Icc ha_e16 ha_x
    have hG_ratio : 0.70 * G3 x ≤ G3 a :=
      G3_lower_of_le_two_mul (by norm_num [ha_def]) ha_x (by linarith)
    have hint_hi : ∫ t in (100 : ℝ)..x, (t - Chebyshev.psi t) / (t * (Real.log t) ^ 2) ≤
        0.881 * G3 x := by
      have hpart1 : ∫ t in (100 : ℝ)..a, (t - Chebyshev.psi t) / (t * (Real.log t) ^ 2) ≤ 0.86 * G3 a :=
        hint_100_a.2.trans (mul_le_mul_of_nonneg_left hG_a (by norm_num))
      have hpart2 : ∫ t in a..x, (t - Chebyshev.psi t) / (t * (Real.log t) ^ 2) ≤ 0.93 * (G3 x - G3 a) :=
        hint_a_x.2.trans (mul_le_mul_of_nonneg_left hG_ax (by norm_num))
      linarith
    -- Lower bound: -0.88 on [100, x]
    have hint_lo : -0.88 * G3 x ≤
        ∫ t in (100 : ℝ)..x, (t - Chebyshev.psi t) / (t * (Real.log t) ^ 2) := by
      have hall := integral_psi_bounds_on (a := 100) (b := x) (by norm_num) (by linarith)
        (c_lo := 0.88) (c_hi := 0.93) fun t ht => by
          rcases le_or_gt t a with hta | hta
          · have h := hr2 t ht.1 hta; exact ⟨h.1, by linarith [h.2]⟩
          · have h := hr3 t hta.le (by linarith [ht.2]); exact ⟨by linarith [h.1], h.2⟩
      have hGx := integral_100_le_G3 hx_e16
      linarith [hall.1]
    have hlog : (31.09 : ℝ) ≤ Real.log x :=
      (log_ge_of_exp_split 31 (r := 0.09) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
        (Real.log_le_log (by norm_num) h2.le)
    have hceps : Real.log x / Real.sqrt x ≤ 0.0001 :=
      log_div_sqrt_le 15 hx0 (by norm_num) hlog (by norm_num) (by norm_num)
    exact bound_from_integral_G3 (d_lo := 0.67) (d_hi := 0.93) (k_lo := 0.88) (k_hi := 0.881)
      (u_lo := 31.09) (c_eps := 0.0001)
      hx_e16 (by norm_num) hlog hceps (by norm_num) (by norm_num)
      hR_x hint_lo hint_hi (by norm_num) (by norm_num)
  -- Regime 4: (64 * 10^12, 64 * 10^16]
  rcases le_or_gt x (64 * 10 ^ (16 : ℕ)) with h4 | h4
  · have hr4_loc := R_psi_on_reg4_local buthe_v1_table_1_interval_bounds
    have hr4_all := R_psi_on_reg4_all buthenumerics_v1_eq_6_2 buthe_v1_table_1_interval_bounds
    have hlog : (31.78 : ℝ) ≤ Real.log x :=
      (log_ge_of_exp_split 31 (r := 0.78) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
        (Real.log_le_log (by norm_num) h3.le)
    have hceps : Real.log x / Real.sqrt x ≤ 0.0001 :=
      log_div_sqrt_le 15 hx0 (by norm_num) hlog (by norm_num) (by norm_num)
    exact bound_from_uniform (d_lo := 0.88) (d_hi := 0.92) (c_lo := 0.88) (c_hi := 0.93)
      (u_lo := 31.78) (c_eps := 0.0001)
      hx_e16 (by norm_num) hlog hceps (by norm_num) (by norm_num)
      (hr4_loc x h3.le h4)
      (fun t ht => hr4_all t ht.1 (ht.2.trans h4))
      (by norm_num) (by norm_num)
  -- Regime 5: (64 * 10^16, 10^19]
  · have hr5 := R_psi_on_reg5_all buthenumerics_v1_eq_6_2 buthe_v1_table_1_interval_bounds
    have hlog : (40.99 : ℝ) ≤ Real.log x :=
      (log_ge_of_exp_split 40 (r := 0.99) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
        (Real.log_le_log (by norm_num) h4.le)
    have hceps : Real.log x / Real.sqrt x ≤ 0.0001 :=
      log_div_sqrt_le 20 hx0 (by norm_num) hlog (by norm_num) (by norm_num)
    exact bound_from_uniform (d_lo := 0.94) (d_hi := 0.94) (c_lo := 0.94) (c_hi := 0.94)
      (u_lo := 40.99) (c_eps := 0.0001)
      hx_e16 (by norm_num) hlog hceps (by norm_num) (by norm_num)
      (hr5 x (by linarith) hx_le)
      (fun t ht => hr5 t ht.1 (ht.2.trans hx_le))
      (by norm_num) (by norm_num)
