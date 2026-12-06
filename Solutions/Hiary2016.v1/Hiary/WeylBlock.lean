/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenzhuo Zhao
-/
import Hiary.WeylA
import Hiary.ChengGraham3
import Hiary.Basic

/-!
# Dyadic Weyl block bound via `weyl_A_process` and `cheng_graham_lemma_3_proved`

Proves the uniform dyadic block bound on `∑ n ∈ Finset.Icc (M + 1) (M + L), n ^ (-1/2 - i * t)`
using Abel summation, Weyl A-differencing (`weyl_A_process`), and the corrected Cheng–Graham
second-derivative test (`cheng_graham_lemma_3_proved`).
-/

namespace Hiary

open Complex Real
open scoped BigOperators

private noncomputable def phaseLog (t x : ℝ) : ℝ :=
  -(t / (2 * Real.pi)) * Real.log x

private lemma contDiffOn_phaseLog_diff (t : ℝ) (h : ℕ) (M L' : ℕ) :
    ContDiffOn ℝ 2 (fun x => phaseLog t (x + (h : ℝ)) - phaseLog t x)
      (Set.Icc ((M + 1 : ℕ) : ℝ) ((M + L' : ℕ) : ℝ)) := by
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
  have hxh0 : 0 < x + (h : ℝ) := by positivity
  have h1 : ContDiffAt ℝ 2 (fun y => Real.log (y + (h : ℝ))) x :=
    (contDiffAt_id.add contDiffAt_const).log hxh0.ne'
  have h2 : ContDiffAt ℝ 2 Real.log x := contDiffAt_id.log hx0.ne'
  have hsub : ContDiffAt ℝ 2 (fun y => phaseLog t (y + (h : ℝ)) - phaseLog t y) x := by
    have hfun : (fun y => phaseLog t (y + (h : ℝ)) - phaseLog t y) =
        fun y => -(t / (2 * Real.pi)) * (Real.log (y + (h : ℝ)) - Real.log y) := by
      ext y; simp [phaseLog]; ring
    rw [hfun]
    exact contDiffAt_const.mul (h1.sub h2)
  exact hsub.contDiffWithinAt

private lemma hasDerivAt_phaseLog_diff (t : ℝ) (h : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => phaseLog t (y + (h : ℝ)) - phaseLog t y)
      ((t / (2 * Real.pi)) * (h : ℝ) / (x * (x + (h : ℝ)))) x := by
  have hxh : 0 < x + (h : ℝ) := by positivity
  have h1 : HasDerivAt (fun y => Real.log (y + (h : ℝ))) (1 / (x + (h : ℝ))) x :=
    ((hasDerivAt_id' x).add_const (h : ℝ)).log hxh.ne'
  have h2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have hsub := (h1.sub h2).const_mul (-(t / (2 * Real.pi)))
  have hfun : (fun y => phaseLog t (y + (h : ℝ)) - phaseLog t y) =
      fun y => -(t / (2 * Real.pi)) * (Real.log (y + (h : ℝ)) - Real.log y) := by
    funext y; simp only [phaseLog]; ring
  rw [hfun]
  refine hsub.congr_deriv ?_
  field_simp
  ring

private lemma iteratedDeriv_phaseLog_diff (t : ℝ) (h : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 (fun y => phaseLog t (y + (h : ℝ)) - phaseLog t y) x =
      -(t / (2 * Real.pi)) * (h : ℝ) * (2 * x + (h : ℝ)) /
        (x ^ 2 * (x + (h : ℝ)) ^ 2) := by
  let g : ℝ → ℝ := fun y => phaseLog t (y + (h : ℝ)) - phaseLog t y
  let g1 : ℝ → ℝ := fun y => (t / (2 * Real.pi)) * (h : ℝ) / (y * (y + (h : ℝ)))
  have hev : deriv g =ᶠ[nhds x] g1 := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact (hasDerivAt_phaseLog_diff t h hy).deriv
  have hxh : 0 < x + (h : ℝ) := by positivity
  have hden : HasDerivAt (fun y => y * (y + (h : ℝ))) (1 * (x + (h : ℝ)) + x * 1) x :=
    (hasDerivAt_id' x).mul ((hasDerivAt_id' x).add_const (h : ℝ))
  have hg1 : HasDerivAt g1
      ((0 * (x * (x + (h : ℝ))) -
        (t / (2 * Real.pi)) * (h : ℝ) * (1 * (x + (h : ℝ)) + x * 1)) /
          (x * (x + (h : ℝ))) ^ 2) x :=
    (hasDerivAt_const x ((t / (2 * Real.pi)) * (h : ℝ))).div hden (mul_pos hx hxh).ne'
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [hev.deriv_eq, hg1.deriv]
  field_simp [hx.ne', hxh.ne']
  ring

private lemma weyl_inner_sum_le {t : ℝ} (ht : 0 < t) {M L L' h : ℕ} (hh : 1 ≤ h)
    (hL' : L' ≤ L) (hW : t * (h : ℝ) < Real.pi * ((M + 1 : ℕ) : ℝ) ^ 3) :
    ‖∑ n ∈ Finset.Icc (M + 1) (M + L' - h),
        Complex.exp (2 * Real.pi * Complex.I *
          (phaseLog t ((n + h : ℕ) : ℝ) - phaseLog t (n : ℝ)))‖ ≤
      2 * ((L : ℝ) * t * (h : ℝ) / (Real.pi * ((M + 1 : ℕ) : ℝ) ^ 3) + 2) *
        (2 * (((M + L + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) /
          (Real.sqrt t * (h : ℝ) ^ ((1 : ℝ) / 2))) + 1) := by
  have h_rhs_ge : (1 : ℝ) ≤
      2 * ((L : ℝ) * t * (h : ℝ) / (Real.pi * ((M + 1 : ℕ) : ℝ) ^ 3) + 2) *
        (2 * (((M + L + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) /
          (Real.sqrt t * (h : ℝ) ^ ((1 : ℝ) / 2))) + 1) := by
    have h1 : (0 : ℝ) ≤ (L : ℝ) * t * (h : ℝ) / (Real.pi * ((M + 1 : ℕ) : ℝ) ^ 3) := by positivity
    have h2 : (0 : ℝ) ≤ ((M + L + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) /
        (Real.sqrt t * (h : ℝ) ^ ((1 : ℝ) / 2)) := by positivity
    nlinarith
  by_cases hL0 : L' ≤ h
  · have hempty : Finset.Icc (M + 1) (M + L' - h) = ∅ := by
      ext n; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty, norm_zero]
    linarith
  have h_hL' : h < L' := Nat.lt_of_not_ge hL0
  have hL_pos : 1 ≤ L := by omega
  let V : ℝ := Real.pi * ((M + 1 : ℕ) : ℝ) ^ 3 / (t * (h : ℝ))
  let W : ℝ := Real.pi * ((M + L + 1 : ℕ) : ℝ) ^ 3 / (t * (h : ℝ))
  have hM1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hML1 : ((M + 1 : ℕ) : ℝ) < ((M + L + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : M + 1 < M + L + 1)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
  have hV_pos : 0 < V := by dsimp [V]; positivity
  have hW_gt1 : 1 < W := by
    dsimp [W]
    rw [one_lt_div (mul_pos ht hh_pos)]
    exact hW.trans (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hML1 hM1.le (by norm_num))
      Real.pi_pos)
  have hVW : V < W := by
    dsimp [V, W]
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hML1 hM1.le (by norm_num)) Real.pi_pos)
      (mul_pos ht hh_pos)
  have hsqrtW : Real.sqrt (W / Real.pi) =
      ((M + L + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) / (Real.sqrt t * (h : ℝ) ^ ((1 : ℝ) / 2)) := by
    have hWpi : W / Real.pi = ((M + L + 1 : ℕ) : ℝ) ^ 3 / (t * (h : ℝ)) := by
      dsimp [W]; field_simp [Real.pi_ne_zero]
    rw [hWpi, Real.sqrt_div (by positivity), Real.sqrt_mul ht.le]
    simp only [Real.sqrt_eq_rpow]
    rw [← Real.rpow_natCast (((M + L + 1 : ℕ) : ℝ)) 3, ← Real.rpow_mul (by positivity)]
    norm_num
  let L2 : ℕ := L' - h
  have hsub_eq : M + L' - h = M + L2 := by dsimp [L2]; omega
  let fh : ℝ → ℝ := fun x => phaseLog t (x + (h : ℝ)) - phaseLog t x
  have hsum_eq : ∑ n ∈ Finset.Icc (M + 1) (M + L' - h),
        Complex.exp (2 * Real.pi * Complex.I *
          (phaseLog t ((n + h : ℕ) : ℝ) - phaseLog t (n : ℝ))) =
      ∑ n ∈ Finset.Icc (M + 1) (M + L2),
        Complex.exp (2 * Real.pi * Complex.I * fh (n : ℝ)) := by
    rw [hsub_eq]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp [fh]; push_cast; ring
  rw [hsum_eq]
  by_cases hL2 : 2 ≤ L2
  · have hcg : ‖∑ n ∈ Finset.Icc (M + 1) (M + L2),
        Complex.exp (2 * Real.pi * Complex.I * fh n)‖ ≤
        2 * ((L2 : ℝ) / V + 2) * (2 * Real.sqrt (W / Real.pi) + 1) := by
      apply cheng_graham_lemma_3_proved fh M L2 V W hV_pos hVW hW_gt1
      · exact contDiffOn_phaseLog_diff t h M L2
      · intro x hx
        have hlt : ((M + 1 : ℕ) : ℝ) < ((M + L2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : M + 1 < M + L2)
        have hU : UniqueDiffOn ℝ (Set.Icc ((M + 1 : ℕ) : ℝ) ((M + L2 : ℕ) : ℝ)) :=
          uniqueDiffOn_Icc hlt
        have hx0 : 0 < x := lt_of_lt_of_le hM1 hx.1
        have hxh0 : 0 < x + (h : ℝ) := by positivity
        have hcd : ContDiffAt ℝ 2 fh x := by
          have h1 : ContDiffAt ℝ 2 (fun y => Real.log (y + (h : ℝ))) x :=
            (contDiffAt_id.add contDiffAt_const).log hxh0.ne'
          have h2 : ContDiffAt ℝ 2 Real.log x := contDiffAt_id.log hx0.ne'
          have hfun : fh =
              fun y => -(t / (2 * Real.pi)) * (Real.log (y + (h : ℝ)) - Real.log y) := by
            ext y; simp [fh, phaseLog]; ring
          rw [hfun]
          exact contDiffAt_const.mul (h1.sub h2)
        rw [iteratedDerivWithin_eq_iteratedDeriv hU hcd hx, iteratedDeriv_phaseLog_diff t h hx0]
        have h_abs : |-(t / (2 * Real.pi)) * (h : ℝ) * (2 * x + (h : ℝ)) /
            (x ^ 2 * (x + (h : ℝ)) ^ 2)| =
            (t / (2 * Real.pi)) * (h : ℝ) * (2 * x + (h : ℝ)) / (x ^ 2 * (x + (h : ℝ)) ^ 2) := by
          rw [abs_of_nonpos]
          · ring
          · refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
            have : 0 ≤ (t / (2 * Real.pi)) * (h : ℝ) * (2 * x + (h : ℝ)) :=
              mul_nonneg (mul_nonneg (div_nonneg ht.le (by positivity)) (Nat.cast_nonneg _))
                (by linarith)
            linarith
        rw [h_abs]
        have hx_lo : ((M + 1 : ℕ) : ℝ) ≤ x := hx.1
        have hxh_hi : x + (h : ℝ) ≤ ((M + L + 1 : ℕ) : ℝ) := by
          have h1 : x ≤ ((M + L2 : ℕ) : ℝ) := hx.2
          have h2 : ((M + L2 : ℕ) : ℝ) + (h : ℝ) ≤ ((M + L + 1 : ℕ) : ℝ) := by
            dsimp [L2]; exact_mod_cast (by omega : M + (L' - h) + h ≤ M + L + 1)
          linarith
        have hlow_rat :
            2 / (x + (h : ℝ)) ^ 3 ≤ (2 * x + (h : ℝ)) / (x ^ 2 * (x + (h : ℝ)) ^ 2) := by
          rw [div_le_div_iff₀ (pow_pos hxh0 3) (mul_pos (pow_pos hx0 2) (pow_pos hxh0 2))]
          have key : (2 * x + (h : ℝ)) * (x + (h : ℝ)) ^ 3 - 2 * (x ^ 2 * (x + (h : ℝ)) ^ 2) =
              (x + (h : ℝ)) ^ 2 * (3 * x * (h : ℝ) + (h : ℝ) ^ 2) := by ring
          have hnn : 0 ≤ (x + (h : ℝ)) ^ 2 * (3 * x * (h : ℝ) + (h : ℝ) ^ 2) :=
            mul_nonneg (sq_nonneg _) (by nlinarith [mul_nonneg hx0.le hh_pos.le, sq_nonneg (h : ℝ)])
          linarith
        have hup_rat : (2 * x + (h : ℝ)) / (x ^ 2 * (x + (h : ℝ)) ^ 2) ≤ 2 / x ^ 3 := by
          rw [div_le_div_iff₀ (mul_pos (pow_pos hx0 2) (pow_pos hxh0 2)) (pow_pos hx0 3)]
          have key : 2 * (x ^ 2 * (x + (h : ℝ)) ^ 2) - (2 * x + (h : ℝ)) * x ^ 3 =
              x ^ 2 * (h : ℝ) * (3 * x + 2 * (h : ℝ)) := by ring
          have hnn : 0 ≤ x ^ 2 * (h : ℝ) * (3 * x + 2 * (h : ℝ)) :=
            mul_nonneg (mul_nonneg (sq_nonneg x) hh_pos.le) (by linarith)
          linarith
        have hcoef : 0 < (t / (2 * Real.pi)) * (h : ℝ) := by positivity
        constructor
        · have hW_inv : W⁻¹ = (t / (2 * Real.pi)) * (h : ℝ) * (2 / ((M + L + 1 : ℕ) : ℝ) ^ 3) := by
            dsimp [W]; field_simp [Real.pi_ne_zero]
          rw [hW_inv]
          have hpow : (x + (h : ℝ)) ^ 3 ≤ ((M + L + 1 : ℕ) : ℝ) ^ 3 :=
            pow_le_pow_left₀ hxh0.le hxh_hi 3
          have hdiv : 2 / ((M + L + 1 : ℕ) : ℝ) ^ 3 ≤ 2 / (x + (h : ℝ)) ^ 3 :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
          calc (t / (2 * Real.pi)) * (h : ℝ) * (2 / ((M + L + 1 : ℕ) : ℝ) ^ 3)
              ≤ (t / (2 * Real.pi)) * (h : ℝ) *
                  ((2 * x + (h : ℝ)) / (x ^ 2 * (x + (h : ℝ)) ^ 2)) :=
                mul_le_mul_of_nonneg_left (hdiv.trans hlow_rat) hcoef.le
            _ = (t / (2 * Real.pi)) * (h : ℝ) * (2 * x + (h : ℝ)) /
                  (x ^ 2 * (x + (h : ℝ)) ^ 2) := by
                ring
        · have hV_inv : V⁻¹ = (t / (2 * Real.pi)) * (h : ℝ) * (2 / ((M + 1 : ℕ) : ℝ) ^ 3) := by
            dsimp [V]; field_simp [Real.pi_ne_zero]
          rw [hV_inv]
          have hpow : ((M + 1 : ℕ) : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hM1.le hx_lo 3
          have hdiv : 2 / x ^ 3 ≤ 2 / ((M + 1 : ℕ) : ℝ) ^ 3 :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
          calc (t / (2 * Real.pi)) * (h : ℝ) * (2 * x + (h : ℝ)) / (x ^ 2 * (x + (h : ℝ)) ^ 2)
              = (t / (2 * Real.pi)) * (h : ℝ) *
                  ((2 * x + (h : ℝ)) / (x ^ 2 * (x + (h : ℝ)) ^ 2)) := by
                ring
            _ ≤ (t / (2 * Real.pi)) * (h : ℝ) * (2 / ((M + 1 : ℕ) : ℝ) ^ 3) :=
                mul_le_mul_of_nonneg_left (hup_rat.trans hdiv) hcoef.le
    refine hcg.trans ?_
    rw [hsqrtW]
    have hL2_le : (L2 : ℝ) ≤ (L : ℝ) := by dsimp [L2]; exact_mod_cast (by omega : L' - h ≤ L)
    have hdivL : (L2 : ℝ) / V ≤ (L : ℝ) * t * (h : ℝ) / (Real.pi * ((M + 1 : ℕ) : ℝ) ^ 3) := by
      rw [show (L : ℝ) * t * (h : ℝ) / (Real.pi * ((M + 1 : ℕ) : ℝ) ^ 3) = (L : ℝ) / V by
        dsimp [V]; field_simp [Real.pi_ne_zero]]
      exact div_le_div_of_nonneg_right hL2_le hV_pos.le
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hcard : ((Finset.Icc (M + 1) (M + L2)).card : ℝ) ≤ 1 := by
      have hc : (Finset.Icc (M + 1) (M + L2)).card ≤ 1 := by
        rw [Nat.card_Icc]; omega
      exact_mod_cast hc
    exact (norm_sum_cexp_le_card (Finset.Icc (M + 1) (M + L2)) (fun n : ℕ => fh n)).trans
      (hcard.trans h_rhs_ge)

/-- Raw Weyl A + Cheng–Graham k=3 block bound on `Finset.Icc (M + 1) (M + L)`. -/
theorem weyl_block_raw {t : ℝ} (ht : 0 < t) {M L H : ℕ} (hH : 1 ≤ H)
    (hW : t * (H : ℝ) < Real.pi * ((M + 1 : ℕ) : ℝ) ^ 3) :
    ‖∑ n ∈ Finset.Icc (M + 1) (M + L),
        (n : ℂ) ^ (-(1 / 2 : ℂ) - t * Complex.I)‖ ≤
      Real.sqrt (((L + H : ℝ) / H) *
        ((L : ℝ) +
          (4 * (L : ℝ) * Real.sqrt t * ((M + L + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) /
            (Real.pi * ((M + 1 : ℕ) : ℝ) ^ 3)) * (H : ℝ) ^ ((3 : ℝ) / 2) +
          (2 * (L : ℝ) * t / (Real.pi * ((M + 1 : ℕ) : ℝ) ^ 3)) * (H : ℝ) ^ 2 +
          ((64 / 3 : ℝ) * ((M + L + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt t) *
            (H : ℝ) ^ ((1 : ℝ) / 2) +
          4 * (H : ℝ))) /
        Real.sqrt ((M + 1 : ℕ) : ℝ) := by
  let z : ℕ → ℂ := fun n => Complex.exp (2 * Real.pi * Complex.I * phaseLog t (n : ℝ))
  have h_eq : ∑ n ∈ Finset.Icc (M + 1) (M + L), (n : ℂ) ^ (-(1 / 2 : ℂ) - t * Complex.I) =
      ∑ n ∈ Finset.Icc (M + 1) (M + L), z n / (Real.sqrt (n : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : 0 < n := by rw [Finset.mem_Icc] at hn; omega
    have hcp := cexp_neg_mul_log_half_eq_cpow hn0 t
    rw [show -(1 / 2 : ℂ) - (t : ℂ) * Complex.I = -((1 / 2 : ℂ) + (t : ℂ) * Complex.I) by ring,
      ← hcp]
    simp [z, phaseLog]
  rw [h_eq]
  let A : ℝ := 4 * (L : ℝ) * Real.sqrt t * ((M + L + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) /
    (Real.pi * ((M + 1 : ℕ) : ℝ) ^ 3)
  let B : ℝ := 2 * (L : ℝ) * t / (Real.pi * ((M + 1 : ℕ) : ℝ) ^ 3)
  let C : ℝ := 8 * ((M + L + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt t
  let S2 : ℝ := ((L + H : ℝ) / H) *
    ((L : ℝ) + A * (H : ℝ) ^ ((3 : ℝ) / 2) + B * (H : ℝ) ^ 2 +
      (8 / 3 : ℝ) * C * (H : ℝ) ^ ((1 : ℝ) / 2) + 4 * (H : ℝ))
  have hS2_eq : S2 = ((L + H : ℝ) / H) *
      ((L : ℝ) +
        (4 * (L : ℝ) * Real.sqrt t * ((M + L + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) /
          (Real.pi * ((M + 1 : ℕ) : ℝ) ^ 3)) * (H : ℝ) ^ ((3 : ℝ) / 2) +
        (2 * (L : ℝ) * t / (Real.pi * ((M + 1 : ℕ) : ℝ) ^ 3)) * (H : ℝ) ^ 2 +
        ((64 / 3 : ℝ) * ((M + L + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt t) *
          (H : ℝ) ^ ((1 : ℝ) / 2) +
        4 * (H : ℝ)) := by
    dsimp [S2, A, B, C]; ring
  rw [← hS2_eq]
  refine abel_summation_inv_sqrt_bound (Real.sqrt_nonneg S2) fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  let L' : ℕ := k - M
  have hk_eq : k = M + L' := by dsimp [L']; omega
  have hL'_le : L' ≤ L := by dsimp [L']; omega
  rw [hk_eq]
  refine Real.le_sqrt_of_sq_le ?_
  have hW_A := weyl_A_process (phaseLog t) M L' H hH
  have hsum_le : ∑ h ∈ Finset.Icc 1 (H - 1), (1 - (h : ℝ) / H) *
      ‖∑ n ∈ Finset.Icc (M + 1) (M + L' - h),
        Complex.exp (2 * Real.pi * Complex.I *
          (phaseLog t ((n + h : ℕ) : ℝ) - phaseLog t (n : ℝ)))‖ ≤
      ∑ h ∈ Finset.Icc 1 (H - 1), (1 - (h : ℝ) / H) *
        (A * (h : ℝ) ^ ((1 : ℝ) / 2) + B * (h : ℝ) +
          C * (h : ℝ) ^ (-(1 / 2 : ℝ)) + 4) := by
    refine Finset.sum_le_sum fun h hh => ?_
    rw [Finset.mem_Icc] at hh
    have hw_nn : 0 ≤ 1 - (h : ℝ) / H := by
      have : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : h ≤ H)
      rw [sub_nonneg, div_le_one (by positivity)]; exact this
    refine mul_le_mul_of_nonneg_left ?_ hw_nn
    have hWh : t * (h : ℝ) < Real.pi * ((M + 1 : ℕ) : ℝ) ^ 3 := by
      have hhH : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : h ≤ H)
      exact (mul_le_mul_of_nonneg_left hhH ht.le).trans_lt hW
    refine (weyl_inner_sum_le ht hh.1 hL'_le hWh).trans_eq ?_
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    have h_mul_sqrt : (h : ℝ) * (h : ℝ) ^ (-(1 / 2 : ℝ)) = (h : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_one_add' hh_pos.le (by norm_num)]; norm_num
    have h_inv_sqrt : ((h : ℝ) ^ ((1 : ℝ) / 2))⁻¹ = (h : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hh_pos.le]
    have h_sq_t : t / Real.sqrt t = Real.sqrt t := by
      rw [div_eq_iff (Real.sqrt_pos.mpr ht).ne', Real.mul_self_sqrt ht.le]
    dsimp [A, B, C]
    calc 2 * ((L : ℝ) * t * (h : ℝ) / (Real.pi * ((M + 1 : ℕ) : ℝ) ^ 3) + 2) *
          (2 * (((M + L + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) /
            (Real.sqrt t * (h : ℝ) ^ ((1 : ℝ) / 2))) + 1)
        = (4 * (L : ℝ) * (t / Real.sqrt t) * ((M + L + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) /
            (Real.pi * ((M + 1 : ℕ) : ℝ) ^ 3)) *
            ((h : ℝ) * ((h : ℝ) ^ ((1 : ℝ) / 2))⁻¹) +
          (2 * (L : ℝ) * t / (Real.pi * ((M + 1 : ℕ) : ℝ) ^ 3)) * (h : ℝ) +
          (8 * ((M + L + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt t) *
            ((h : ℝ) ^ ((1 : ℝ) / 2))⁻¹ + 4 := by
          field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr ht).ne', hh_pos.ne']
          ring
      _ = (4 * (L : ℝ) * Real.sqrt t * ((M + L + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) /
            (Real.pi * ((M + 1 : ℕ) : ℝ) ^ 3)) * (h : ℝ) ^ ((1 : ℝ) / 2) +
          (2 * (L : ℝ) * t / (Real.pi * ((M + 1 : ℕ) : ℝ) ^ 3)) * (h : ℝ) +
          (8 * ((M + L + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt t) *
            (h : ℝ) ^ (-(1 / 2 : ℝ)) + 4 := by
          rw [h_sq_t, h_inv_sqrt, h_mul_sqrt]
  have h12 : 2 * ∑ h ∈ Finset.Icc 1 (H - 1), (1 - (h : ℝ) / H) * (h : ℝ) ^ ((1 : ℝ) / 2) ≤
      (H : ℝ) ^ ((3 : ℝ) / 2) := by
    have hr := sum_one_sub_div_mul_rpow_le hH (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
    refine hr.trans_eq ?_
    norm_num
  have h1 : 2 * ∑ h ∈ Finset.Icc 1 (H - 1), (1 - (h : ℝ) / H) * (h : ℝ) ≤ (H : ℝ) ^ 2 := by
    have hr := sum_one_sub_div_mul_rpow_le hH (by norm_num : (0 : ℝ) ≤ 1)
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hr
  have hneg : 2 * ∑ h ∈ Finset.Icc 1 (H - 1), (1 - (h : ℝ) / H) * (h : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (8 / 3 : ℝ) * (H : ℝ) ^ ((1 : ℝ) / 2) := by
    have hr := sum_one_sub_div_mul_neg_rpow_le hH (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)
      (by norm_num : (1 : ℝ) / 2 < 1)
    have hr' : ∑ h ∈ Finset.Icc 1 (H - 1), (1 - (h : ℝ) / H) * (h : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        (4 / 3 : ℝ) * (H : ℝ) ^ ((1 : ℝ) / 2) := by
      refine hr.trans_eq ?_
      norm_num; ring
    linarith
  have h0 : 2 * ∑ h ∈ Finset.Icc 1 (H - 1), (1 - (h : ℝ) / H) * (1 : ℝ) ≤ (H : ℝ) := by
    have hr := sum_one_sub_div_mul_rpow_le hH (by norm_num : (0 : ℝ) ≤ 0)
    simpa using hr
  have hsum_split : 2 * ∑ h ∈ Finset.Icc 1 (H - 1), (1 - (h : ℝ) / H) *
      (A * (h : ℝ) ^ ((1 : ℝ) / 2) + B * (h : ℝ) + C * (h : ℝ) ^ (-(1 / 2 : ℝ)) + 4) =
      A * (2 * ∑ h ∈ Finset.Icc 1 (H - 1), (1 - (h : ℝ) / H) * (h : ℝ) ^ ((1 : ℝ) / 2)) +
      B * (2 * ∑ h ∈ Finset.Icc 1 (H - 1), (1 - (h : ℝ) / H) * (h : ℝ)) +
      C * (2 * ∑ h ∈ Finset.Icc 1 (H - 1), (1 - (h : ℝ) / H) * (h : ℝ) ^ (-(1 / 2 : ℝ))) +
      4 * (2 * ∑ h ∈ Finset.Icc 1 (H - 1), (1 - (h : ℝ) / H) * (1 : ℝ)) := by
    have hpull : ∀ h : ℕ, (1 - (h : ℝ) / H) *
        (A * (h : ℝ) ^ ((1 : ℝ) / 2) + B * (h : ℝ) + C * (h : ℝ) ^ (-(1 / 2 : ℝ)) + 4) =
        A * ((1 - (h : ℝ) / H) * (h : ℝ) ^ ((1 : ℝ) / 2)) +
        B * ((1 - (h : ℝ) / H) * (h : ℝ)) +
        C * ((1 - (h : ℝ) / H) * (h : ℝ) ^ (-(1 / 2 : ℝ))) +
        4 * ((1 - (h : ℝ) / H) * (1 : ℝ)) := fun _ => by ring
    simp_rw [hpull, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have h2sum : 2 * ∑ h ∈ Finset.Icc 1 (H - 1), (1 - (h : ℝ) / H) *
      ‖∑ n ∈ Finset.Icc (M + 1) (M + L' - h),
        Complex.exp (2 * Real.pi * Complex.I *
          (phaseLog t ((n + h : ℕ) : ℝ) - phaseLog t (n : ℝ)))‖ ≤
      A * (H : ℝ) ^ ((3 : ℝ) / 2) + B * (H : ℝ) ^ 2 +
        (8 / 3 : ℝ) * C * (H : ℝ) ^ ((1 : ℝ) / 2) + 4 * (H : ℝ) := by
    refine (mul_le_mul_of_nonneg_left hsum_le (by norm_num)).trans ?_
    rw [hsum_split]
    have t1 := mul_le_mul_of_nonneg_left h12 hA_nn
    have t2 := mul_le_mul_of_nonneg_left h1 hB_nn
    have t3 := mul_le_mul_of_nonneg_left hneg hC_nn
    have t4 := mul_le_mul_of_nonneg_left h0 (by norm_num : (0 : ℝ) ≤ 4)
    linarith
  have hL'_real : (L' : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL'_le
  have hpref : ((L' + H : ℝ) / H) ≤ ((L + H : ℝ) / H) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hS2_le : ((L' + H : ℝ) / H) *
      ((L' : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 (H - 1), (1 - (h : ℝ) / H) *
        ‖∑ n ∈ Finset.Icc (M + 1) (M + L' - h),
          Complex.exp (2 * Real.pi * Complex.I *
            (phaseLog t ((n + h : ℕ) : ℝ) - phaseLog t (n : ℝ)))‖) ≤ S2 := by
    have h_nn : 0 ≤ (L' : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 (H - 1), (1 - (h : ℝ) / H) *
        ‖∑ n ∈ Finset.Icc (M + 1) (M + L' - h),
          Complex.exp (2 * Real.pi * Complex.I *
            (phaseLog t ((n + h : ℕ) : ℝ) - phaseLog t (n : ℝ)))‖ := by
      refine add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) ?_)
      refine Finset.sum_nonneg fun h hh => mul_nonneg ?_ (norm_nonneg _)
      rw [Finset.mem_Icc] at hh
      have : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : h ≤ H)
      rw [sub_nonneg, div_le_one (by positivity)]
      exact this
    dsimp [S2]
    refine mul_le_mul hpref (by linarith) h_nn (by positivity)
  refine hW_A.trans hS2_le

private lemma rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
    Real.rpow_add' hx (by norm_num), Real.rpow_one]

private lemma sqrt_le_mul_sqrt {x y c : ℝ} (hc : 0 ≤ c) (h : x ≤ c ^ 2 * y) :
    Real.sqrt x ≤ c * Real.sqrt y := by
  calc Real.sqrt x ≤ Real.sqrt (c ^ 2 * y) := Real.sqrt_le_sqrt h
    _ = c * Real.sqrt y := by rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma dyadic_termA {s M1 L a b m : ℝ} (hs : 0 < s) (hM1 : 0 < M1) (_hL0 : 0 ≤ L)
    (hL : 5 * L ≤ M1) (ha0 : 0 ≤ a) (ha : a ≤ 132 / 100 * m) (hb0 : 0 ≤ b)
    (hb : s ^ 3 * b ≤ 121 / 100 * m) (hm : m * m = M1 ^ 3) :
    4 * L * s ^ 3 * a / (Real.pi * M1 ^ 3) * b ≤ 407 / 1000 * M1 := by
  have hm0 : 0 ≤ m := by linarith
  have hM3 : 0 < M1 ^ 3 := pow_pos hM1 3
  have h2 : 4 * L * a ≤ 4 * (M1 / 5) * (132 / 100 * m) :=
    mul_le_mul (by linarith) ha ha0 (by linarith)
  have h3 : 4 * L * a * (s ^ 3 * b) ≤ 4 * (M1 / 5) * (132 / 100 * m) * (121 / 100 * m) :=
    mul_le_mul h2 hb (mul_nonneg (pow_pos hs 3).le hb0)
      (mul_nonneg (by linarith) (by linarith))
  have hX : 0 < M1 * M1 ^ 3 := mul_pos hM1 hM3
  have hpX := mul_lt_mul_of_pos_right Real.pi_gt_d4 hX
  have e : 4 * (M1 / 5) * (132 / 100 * m) * (121 / 100 * m) =
      4 / 5 * (132 / 100) * (121 / 100) * (M1 * (m * m)) := by ring
  rw [hm] at e
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos Real.pi_pos hM3)]
  linarith

private lemma dyadic_termB {s M1 L H : ℝ} (hM1 : 0 < M1) (hsM : 4 * s ^ 2 ≤ M1)
    (_hL0 : 0 ≤ L) (hL : 5 * L ≤ M1) (hH0 : 0 ≤ H) (hH : s ^ 2 * H ≤ 113 / 100 * M1) :
    2 * L * s ^ 6 / (Real.pi * M1 ^ 3) * H ^ 2 ≤ 41 / 1000 * M1 := by
  have hM3 : 0 < M1 ^ 3 := pow_pos hM1 3
  have hsH : (s ^ 2 * H) ^ 2 ≤ (113 / 100 * M1) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (sq_nonneg s) hH0) hH 2
  have h1 : L * s ^ 2 ≤ M1 / 5 * (M1 / 4) :=
    mul_le_mul (by linarith) (by linarith) (sq_nonneg s) (by linarith)
  have h2 : L * s ^ 2 * (s ^ 2 * H) ^ 2 ≤ M1 / 5 * (M1 / 4) * (113 / 100 * M1) ^ 2 :=
    mul_le_mul h1 hsH (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
  have hX : 0 < M1 * M1 ^ 3 := mul_pos hM1 hM3
  have hpX := mul_lt_mul_of_pos_right Real.pi_gt_d4 hX
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos Real.pi_pos hM3)]
  linarith

private lemma dyadic_termC {s v M1 a c m n : ℝ} (hs : 0 < s) (hv : s ^ 2 * v = M1)
    (ha0 : 0 ≤ a) (ha : a ≤ 132 / 100 * m) (hc0 : 0 ≤ c) (hc : s * c ≤ 107 / 100 * n)
    (hn0 : 0 ≤ n) (hmn : m * n = M1 ^ 2) :
    64 / 3 * a / s ^ 3 * c ≤ 3014 / 100 * v ^ 2 := by
  have hm0 : 0 ≤ m := by linarith
  have h1 : a * (s * c) ≤ 132 / 100 * m * (107 / 100 * n) :=
    mul_le_mul ha hc (mul_nonneg hs.le hc0) (mul_nonneg (by norm_num) hm0)
  have e : s ^ 4 * (64 / 3 * a / s ^ 3 * c) = 64 / 3 * (a * (s * c)) := by
    calc s ^ 4 * (64 / 3 * a / s ^ 3 * c) = 64 / 3 * (a * (s * c)) * (s ^ 3 / s ^ 3) := by
          ring
      _ = 64 / 3 * (a * (s * c)) := by rw [div_self (pow_pos hs 3).ne', mul_one]
  have e2 : s ^ 4 * (3014 / 100 * v ^ 2) = 3014 / 100 * M1 ^ 2 := by rw [← hv]; ring
  refine le_of_mul_le_mul_left ?_ (pow_pos hs 4)
  rw [e, e2, ← hmn]
  have := mul_nonneg hm0 hn0
  linarith

private lemma dyadic_combine {s v M1 L H TA TB TC : ℝ} (hs : 31 ≤ s) (hv : s ^ 2 * v = M1)
    (hv4 : 4 ≤ v) (hL0 : 0 ≤ L) (hL : 5 * L ≤ M1) (hHlo : 904 / 1000 * v ≤ H)
    (hHhi : H ≤ 113 / 100 * v) (hA : TA ≤ 407 / 1000 * M1) (hB : TB ≤ 41 / 1000 * M1)
    (hC : TC ≤ 3014 / 100 * v ^ 2) :
    Real.sqrt ((L + H) / H * (L + TA + TB + TC + 4 * H)) / Real.sqrt M1 ≤
      382 / 1000 * s + 9 * (v / s) := by
  have hs0 : 0 < s := by linarith
  have hv0 : 0 < v := by linarith
  have hH0 : 0 < H := by linarith
  have hM1 : 0 < M1 := hv ▸ mul_pos (pow_pos hs0 2) hv0
  have h961 : 961 ≤ s ^ 2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hHlo (sq_nonneg s)
  have h2 := mul_le_mul_of_nonneg_right h961 hH0.le
  have h3 := mul_le_mul_of_nonneg_right h961 hv0.le
  have hPb : (L + H) / H ≤ 2233 / 10000 * s ^ 2 := by
    rw [div_le_iff₀ hH0]; linarith
  have hI : L + TA + TB + TC + 4 * H ≤ 653 / 1000 * M1 + 3014 / 100 * v ^ 2 := by linarith
  have hIb0 : 0 ≤ 653 / 1000 * M1 + 3014 / 100 * v ^ 2 := add_nonneg (by linarith) (by positivity)
  have hw : s * (v / s) = v := by rw [mul_comm, div_mul_cancel₀ v hs0.ne']
  have hkey : (L + H) / H * (L + TA + TB + TC + 4 * H) ≤
      (382 / 1000 * s + 9 * (v / s)) ^ 2 * M1 := by
    refine (mul_le_mul_of_nonneg_left hI (div_nonneg (by linarith) hH0.le)).trans ?_
    refine (mul_le_mul_of_nonneg_right hPb hIb0).trans ?_
    have e : (382 / 1000 * s + 9 * (v / s)) ^ 2 * M1 = (382 / 1000) ^ 2 * s ^ 2 * M1 +
        2 * (382 / 1000) * 9 * (s * (v / s)) * M1 + 81 * (v / s) ^ 2 * M1 := by ring
    rw [e, hw, ← hv]
    have k1 := mul_nonneg (pow_nonneg hs0.le 4) hv0.le
    have k2 := mul_nonneg (sq_nonneg s) (sq_nonneg v)
    have k3 := mul_nonneg (sq_nonneg (v / s)) (mul_nonneg (sq_nonneg s) hv0.le)
    linarith
  have hR0 : 0 ≤ 382 / 1000 * s + 9 * (v / s) :=
    add_nonneg (by linarith) (mul_nonneg (by norm_num) (div_nonneg hv0.le hs0.le))
  rw [div_le_iff₀ (Real.sqrt_pos.2 hM1)]
  calc Real.sqrt ((L + H) / H * (L + TA + TB + TC + 4 * H))
      ≤ Real.sqrt ((382 / 1000 * s + 9 * (v / s)) ^ 2 * M1) := Real.sqrt_le_sqrt hkey
    _ = (382 / 1000 * s + 9 * (v / s)) * Real.sqrt M1 := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR0]

private lemma dyadic_final {s v M1 L H P t sq : ℝ} (hs : 31 ≤ s) (hv : s ^ 2 * v = M1)
    (hv4 : 4 ≤ v) (hL0 : 0 ≤ L) (hL : 5 * L ≤ M1) (hHlo : 904 / 1000 * v ≤ H)
    (hHhi : H ≤ 113 / 100 * v) (hP0 : 0 ≤ P) (hP : 5 * P ≤ 6 * M1) (ht : t = s ^ 6)
    (hsq : sq = s ^ 3) :
    Real.sqrt ((L + H) / H *
        (L + 4 * L * sq * P ^ ((3 : ℝ) / 2) / (Real.pi * M1 ^ 3) * H ^ ((3 : ℝ) / 2) +
          2 * L * t / (Real.pi * M1 ^ 3) * H ^ 2 +
          64 / 3 * P ^ ((3 : ℝ) / 2) / sq * H ^ ((1 : ℝ) / 2) + 4 * H)) / Real.sqrt M1 ≤
      382 / 1000 * s + 9 * (v / s) := by
  subst ht hsq
  have hs0 : 0 < s := by linarith
  have hv0 : 0 < v := by linarith
  have hM1 : 0 < M1 := hv ▸ mul_pos (pow_pos hs0 2) hv0
  have hH0 : 0 < H := by linarith
  have hsM := Real.sqrt_nonneg M1
  have hsqM : s * Real.sqrt v = Real.sqrt M1 := by
    rw [← hv, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs0.le]
  have hsqH : Real.sqrt H ≤ 107 / 100 * Real.sqrt v := sqrt_le_mul_sqrt (by norm_num) (by linarith)
  have hsqP : Real.sqrt P ≤ 11 / 10 * Real.sqrt M1 :=
    sqrt_le_mul_sqrt (by norm_num) (by linarith)
  have hsH : s ^ 2 * H ≤ 113 / 100 * M1 := by
    have := mul_le_mul_of_nonneg_left hHhi (sq_nonneg s); linarith
  have hcH : s * Real.sqrt H ≤ 107 / 100 * Real.sqrt M1 := by
    have := mul_le_mul_of_nonneg_left hsqH hs0.le; linarith
  have ha : P * Real.sqrt P ≤ 132 / 100 * (M1 * Real.sqrt M1) := by
    have := mul_le_mul (by linarith : P ≤ 6 / 5 * M1) hsqP (Real.sqrt_nonneg _) (by linarith)
    linarith
  have hm0 := mul_nonneg hM1.le hsM
  have hb : s ^ 3 * (H * Real.sqrt H) ≤ 121 / 100 * (M1 * Real.sqrt M1) := by
    have := mul_le_mul hsH hcH (mul_nonneg hs0.le (Real.sqrt_nonneg _)) (by linarith)
    linarith
  have hss := Real.mul_self_sqrt hM1.le
  have hm : (M1 * Real.sqrt M1) * (M1 * Real.sqrt M1) = M1 ^ 3 := by
    calc _ = M1 ^ 2 * (Real.sqrt M1 * Real.sqrt M1) := by ring
      _ = M1 ^ 3 := by rw [hss]; ring
  have hmn : (M1 * Real.sqrt M1) * Real.sqrt M1 = M1 ^ 2 := by
    calc _ = M1 * (Real.sqrt M1 * Real.sqrt M1) := by ring
      _ = M1 ^ 2 := by rw [hss]; ring
  have hsM4 : 4 * s ^ 2 ≤ M1 := by rw [← hv]; nlinarith [sq_nonneg s]
  have haP := mul_nonneg hP0 (Real.sqrt_nonneg P)
  rw [rpow_three_halves hP0, rpow_three_halves hH0.le, ← Real.sqrt_eq_rpow]
  exact dyadic_combine hs hv hv4 hL0 hL hHlo hHhi
    (dyadic_termA hs0 hM1 hL0 hL haP ha (mul_nonneg hH0.le (Real.sqrt_nonneg _)) hb hm)
    (dyadic_termB hM1 hsM4 hL0 hL hH0.le hsH)
    (dyadic_termC hs0 hv haP ha (Real.sqrt_nonneg _) hcH hsM hmn)

/-- Closed-form dyadic Weyl block bound for `t ≥ 10^9`, `M + 1 ≥ 4 t^(1/3)`, `5 L ≤ M + 1`. -/
theorem weyl_block_dyadic {t : ℝ} (ht : (10 : ℝ) ^ 9 ≤ t) {M L : ℕ}
    (hM1 : 4 * t ^ ((1 : ℝ) / 3) ≤ ((M + 1 : ℕ) : ℝ)) (hL : 5 * L ≤ M + 1) :
    ‖∑ n ∈ Finset.Icc (M + 1) (M + L),
        (n : ℂ) ^ (-(1 / 2 : ℂ) - t * Complex.I)‖ ≤
      (382 / 1000 : ℝ) * t ^ ((1 : ℝ) / 6) + 9 * ((M + 1 : ℕ) : ℝ) * t ^ (-(1 : ℝ) / 2) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, t ^ ((1 : ℝ) / 6) = s := ⟨_, rfl⟩
  have hs0 : 0 < s := hs_def ▸ Real.rpow_pos_of_pos ht0 _
  have hsk : ∀ k : ℕ, s ^ k = t ^ ((k : ℝ) / 6) := fun k => by
    rw [← hs_def, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 1; ring
  have hs6 : t = s ^ 6 := by rw [hsk]; norm_num
  have hs3 : Real.sqrt t = s ^ 3 := by rw [hsk, Real.sqrt_eq_rpow]; norm_num
  have hs2 : t ^ ((1 : ℝ) / 3) = s ^ 2 := by rw [hsk]; norm_num
  have hneg : t ^ (-(1 : ℝ) / 2) = (s ^ 3)⁻¹ := by
    rw [hsk, ← Real.rpow_neg ht0.le]; norm_num
  have hs31 : 31 ≤ s := by
    by_contra hlt
    have h6 := pow_lt_pow_left₀ (not_le.1 hlt) hs0.le (by norm_num : (6 : ℕ) ≠ 0)
    rw [← hs6] at h6
    norm_num at h6
    linarith
  obtain ⟨v, hv⟩ : ∃ v : ℝ, s ^ 2 * v = ((M + 1 : ℕ) : ℝ) :=
    ⟨((M + 1 : ℕ) : ℝ) / s ^ 2, by field_simp⟩
  have hv4 : 4 ≤ v :=
    le_of_mul_le_mul_left (by rw [hv, ← hs2]; linarith : s ^ 2 * 4 ≤ s ^ 2 * v) (pow_pos hs0 2)
  have hv0 : 0 < v := by linarith
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = ⌊(113 / 100 : ℝ) * v⌋₊ := ⟨_, rfl⟩
  have hH4 : 4 ≤ H := by rw [hH]; exact Nat.le_floor (by push_cast; linarith)
  have hH_hi : (H : ℝ) ≤ 113 / 100 * v := by rw [hH]; exact Nat.floor_le (by linarith)
  have hH_lo : 904 / 1000 * v ≤ (H : ℝ) := by
    have h1 := Nat.lt_floor_add_one ((113 / 100 : ℝ) * v)
    rw [← hH] at h1
    have h4 : (4 : ℝ) ≤ H := by exact_mod_cast hH4
    linarith
  have hW : t * (H : ℝ) < Real.pi * ((M + 1 : ℕ) : ℝ) ^ 3 := by
    rw [← hv, hs6]
    have hv2 : 3 * 16 ≤ Real.pi * v ^ 2 :=
      mul_le_mul Real.pi_gt_three.le (by nlinarith) (by norm_num) Real.pi_pos.le
    have hX := mul_pos (pow_pos hs0 6) hv0
    have hY := mul_le_mul_of_nonneg_right hv2 hX.le
    calc s ^ 6 * (H : ℝ) ≤ s ^ 6 * (113 / 100 * v) :=
          mul_le_mul_of_nonneg_left hH_hi (pow_pos hs0 6).le
      _ < (Real.pi * v ^ 2) * (s ^ 6 * v) := by linarith
      _ = Real.pi * (s ^ 2 * v) ^ 3 := by ring
  have hraw := weyl_block_raw ht0 (L := L) (by omega : 1 ≤ H) hW
  have hL5 : 5 * (L : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hL
  have hP5 : 5 * ((M + L + 1 : ℕ) : ℝ) ≤ 6 * ((M + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 5 * (M + L + 1) ≤ 6 * (M + 1))
  refine hraw.trans ((dyadic_final hs31 hv hv4 (Nat.cast_nonneg _) hL5 hH_lo hH_hi
    (Nat.cast_nonneg _) hP5 hs6 hs3).trans_eq ?_)
  rw [hs_def, hneg, ← hv]
  field_simp

end Hiary
