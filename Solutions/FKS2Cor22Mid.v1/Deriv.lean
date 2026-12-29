/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Curve

namespace Mid22
open Real IEANTN

noncomputable def G (y : ℝ) : ℝ := 128 * y * F (log y) / (log y)^2

private lemma curve_deriv {t k : ℝ} (ht : 0 < t) (hk : 0 < k) :
    HasDerivAt (fun u => (u / k) ^ ((3 : ℝ) / 2) * exp (-2 * √(u / k)))
      ((3 / (2 * t) - 1 / √(k * t)) * ((t / k) ^ ((3 : ℝ) / 2) * exp (-2 * √(t / k)))) t := by
  have hq := div_pos ht hk
  have hd := (hasDerivAt_id' t).div_const k
  have hp := hd.rpow_const (p := (3 : ℝ) / 2) (Or.inl hq.ne')
  have he := ((hd.sqrt hq.ne').const_mul (-2)).exp
  have hs : √(k * t) = k * √(t / k) := by
    rw [show k * t = k ^ 2 * (t / k) by field_simp, sqrt_mul (sq_nonneg k), sqrt_sq hk.le]
  convert! hp.mul he using 1
  rw [hs, rpow_sub_one hq.ne']
  field_simp
  ring

lemma G_deriv {y : ℝ} (hy : exp 40 ≤ y) :
    HasDerivAt G (128 * (1 - 1 / (2 * log y) - 1 / √(5.5666305 * log y)) *
      F (log y) / (log y)^2) y := by
  have hy' := lt_of_lt_of_le (exp_pos _) hy
  have ht : 0 < log y := log_pos ((one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 40)).trans_le hy)
  have hl := hasDerivAt_log hy'.ne'
  have hf : HasDerivAt F ((3 / (2 * log y) - 1 / √(5.5666305 * log y)) * F (log y)) (log y) :=
    curve_deriv ht (by norm_num)
  have hn := ((hasDerivAt_id' y).const_mul (128 : ℝ)).mul (hf.comp y hl)
  convert! hn.div (hl.pow 2) (pow_ne_zero 2 ht.ne') using 1
  simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

end Mid22
