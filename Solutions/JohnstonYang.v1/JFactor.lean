/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.BKLNW.v1.Conclusions
import IEANTN.Nodes.Buthe2016.v1.Conclusions
import IEANTN.Nodes.Hiary2016.v1.Conclusions
import IEANTN.Nodes.JohnstonYang.v1.Conclusions
import IEANTN.Nodes.MT.v1.Conclusions
import IEANTN.Nodes.PlattTrudgian.v1.Conclusions
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! A lower bound for the derivative of the classical Johnston and Yang error scale. -/
namespace JClass

open IEANTN Real

noncomputable def scale (x : ℝ) : ℝ :=
  x * log x ^ (0.515 : ℝ) * exp (-0.8274 * sqrt (log x))

private theorem weight_deriv_lower {L : ℝ} (hL : 54 ≤ L) :
    ∃ w : ℝ, HasDerivAt (fun t => exp (-0.8274 * sqrt t)) w L ∧
      -0.06 * exp (-0.8274 * sqrt L) ≤ w := by
  have hLp : 0 < L := by linarith
  have hs : 7 ≤ sqrt L := (le_sqrt (by norm_num) hLp.le).2 (by linarith)
  refine ⟨_, ((hasDerivAt_sqrt hLp.ne').const_mul (-0.8274)).exp, ?_⟩
  rw [mul_comm (-0.06)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [← mul_div_assoc, mul_one]
  exact (le_div_iff₀ (by positivity)).2 (by linarith only [hs])

theorem scale_deriv {x : ℝ} (hx : exp 54 ≤ x) :
    ∃ d : ℝ, HasDerivAt scale d x ∧ 0.94 * (scale x / x) ≤ d := by
  have hxp := lt_of_lt_of_le (exp_pos _) hx
  have hL : 54 ≤ log x := (le_log_iff_exp_le hxp).2 hx
  have hLp : 0 < log x := by linarith
  obtain ⟨w, hw, hbound⟩ := weight_deriv_lower hL
  have hlog := hasDerivAt_log hxp.ne'
  have hpow := hlog.rpow_const (p := 0.515) (Or.inl hLp.ne')
  refine ⟨_, ((hasDerivAt_id' x).mul hpow).mul (hw.comp x hlog), ?_⟩
  have hpowpos : 0 < log x ^ (0.515 : ℝ) := by positivity
  calc
    _ = 0.94 * (log x ^ (0.515 : ℝ) * exp (-0.8274 * sqrt (log x))) := by
      unfold scale
      field_simp
    _ ≤ log x ^ (0.515 : ℝ) * exp (-0.8274 * sqrt (log x)) + log x ^ (0.515 : ℝ) * w := by
      linarith only [mul_le_mul_of_nonneg_left hbound hpowpos.le]
    _ ≤ (log x ^ (0.515 : ℝ) + 0.515 * log x ^ ((0.515 : ℝ) - 1)) *
          exp (-0.8274 * sqrt (log x)) + log x ^ (0.515 : ℝ) * w := by
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    _ = _ := by
      simp only [Pi.mul_apply]
      field_simp

end JClass
