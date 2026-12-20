/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import SmallRange
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Büthe (7.1) on the closed interval `[97, 3000]`

We reuse the quadrature, prime-power counts and certificates of `ButheNumericsRiemannPi.v1`.
Its bound `√x / log x` suffices from `151` onwards, but not near `97`. On each earlier
unit cell we compare the constant `π*` with both endpoint bounds for `li`, using a lower
bound for `√x log x / (8π)` at the *left* endpoint. All checks are by kernel reduction.
-/

namespace Buthe2016Repair.v1

open Real IEANTN ButheNumericsRiemannPi.v1.Dev

/-- A shared checkpoint immediately before the jump at 97. -/
def st96 : IState :=
  ⟨4564347739, 4564348358, 29247140250, 29266467335, 89470120823, 89470614212,
    9797, 763224, true⟩

theorem st96_valid : IStateValid 96 st96 := by
  have h10 := initIState10_valid
  rw [chk_st10] at h10
  have h := runIntLoop_preserves 86 10 st10 le_rfl (by decide) h10
  rw [show runIntLoop 10 86 st10 = st96 by decide +kernel] at h
  exact h

/-- `sqLo / 1000 ≤ √n`, `logLo / SCALE ≤ log n` and `π < 22/7` give a margin of
`sqLo * logLo * 7 / (176000 * SCALE)`. Clear denominators in the two comparisons. -/
private def checkCell (n : ℕ) (s t : IState) : Bool :=
  let margin := s.sqLo * s.logLo * 7
  s.ok && t.ok && s.sqLo * s.sqLo ≤ n * 1000000 &&
    s.pistarL * SCALE * 176000 ≤ (s.liLo * 176000 + margin) * LCM11 &&
    t.liHi * LCM11 * 176000 ≤ s.pistarL * SCALE * 176000 + margin * LCM11

private theorem cell {n : ℕ} {s t : IState} (hn : 10 ≤ n) (hn' : n < 3000)
    (hs : IStateValid n s) (ht : IStateValid (n + 1) t) (hc : checkCell n s t = true)
    {x : ℝ} (hx : (n : ℝ) ≤ x) (hu : x < (n + 1 : ℕ)) :
    |riemannPrimeCounting x - li x| ≤ √x * log x / (8 * π) := by
  simp only [checkCell, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hsok, htok⟩, hsq⟩, hlo⟩, hhi⟩ := hc
  obtain ⟨hlog, _, hli, _, _, _, hp, _⟩ := hs hsok
  have hn2 : 2 ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have hli' := (ht htok).2.2.2.1
  have hlo' := hli.trans (li_mono hn2 hx)
  have hhi' := (li_mono (hn2.trans hx) hu.le).trans hli'
  rw [riemannPrimeCounting_eq_of_floor hx hu, pistarScaled_spec hn'.le, ← hp]
  refine le_trans (b := (s.sqLo : ℝ) / 1000 * (s.logLo / (SCALE : ℝ)) / (8 * (22 / 7))) ?_ ?_
  · apply abs_sub_le_iff.mpr
    constructor
    · have h : (s.pistarL : ℝ) * SCALE * 176000 ≤
          (s.liLo * 176000 + s.sqLo * (s.logLo : ℝ) * 7) * LCM11 := by exact_mod_cast hlo
      norm_num [SCALE, LCM11] at h hlo' ⊢
      linarith only [h, hlo']
    · have h : (t.liHi : ℝ) * LCM11 * 176000 ≤
          s.pistarL * (SCALE : ℝ) * 176000 + s.sqLo * (s.logLo : ℝ) * 7 * LCM11 := by
        exact_mod_cast hhi
      norm_num [SCALE, LCM11] at h hhi' ⊢
      linarith only [h, hhi']
  · refine div_le_div₀ (mul_nonneg (sqrt_nonneg x) (Real.log_nonneg (by linarith))) ?_
      (by positivity) (by linarith [Real.pi_lt_d4])
    exact mul_le_mul ((sq_scaled_le_sqrt hsq).trans (Real.sqrt_le_sqrt hx))
      (hlog.trans (Real.log_le_log (by linarith) hx)) (by positivity) (by positivity)

def checkCells (n : ℕ) : ℕ → IState → Bool
  | 0, _ => true
  | k + 1, s => forceIState (iStep n s) fun t ↦
      checkCell n s t && checkCells (n + 1) k t

theorem cells (k : ℕ) {n : ℕ} {s : IState} (hn : 10 ≤ n) (hu : n + k ≤ 3000)
    (hs : IStateValid n s) (hc : checkCells n k s = true)
    {x : ℝ} (hx : (n : ℝ) ≤ x) (hx' : x < (n + k : ℕ)) :
    |riemannPrimeCounting x - li x| ≤ √x * log x / (8 * π) := by
  induction k generalizing n s with
  | zero => exact (hx'.not_ge hx).elim
  | succ k ih =>
    simp only [checkCells, forceIState_eq, Bool.and_eq_true] at hc
    have ht := iStep_preserves hn (by omega) hs
    rcases lt_or_ge x ((n + 1 : ℕ) : ℝ) with h | h
    · exact cell hn (by omega) hs ht hc.1 hx h
    · rw [show n + k.succ = n + 1 + k by omega] at hx'
      exact ih (by omega) (by omega) ht hc.2 h hx'

private theorem log_sq {x : ℝ} (hx : 151 ≤ x) : 8 * π ≤ log x ^ 2 := by
  have h := (logRat_spec (a := 151) (b := 1) (by decide) (by decide) (by decide)).1
  rw [show (logRat 151 1).1 = 5017279823 by decide +kernel] at h
  norm_num [SCALE] at h
  have hl : 5.017 ≤ log x := le_trans (by linarith : (5.017 : ℝ) ≤ log 151)
    (Real.log_le_log (by norm_num) hx)
  nlinarith [Real.pi_lt_d4]

/-- Equation (7.1) from 97 through 3000, with no hypothesis on zeta zeros. -/
theorem interval (x : ℝ) (hx : 97 ≤ x) (hu : x ≤ 3000) :
    |riemannPrimeCounting x - li x| ≤ √x * log x / (8 * π) := by
  rcases lt_or_ge x 151 with h | h
  · have hs := iStep_preserves (by decide) (by decide) st96_valid
    have hc : checkCells 97 54 (iStep 96 st96) = true := by decide +kernel
    exact cells 54 (by decide) (by decide) hs hc (by norm_num; exact hx) (by norm_num; exact h)
  · rw [abs_sub_comm]
    refine (small_range_and_C3000.1 x (by linarith) hu).le.trans ?_
    rw [div_le_div_iff₀ (Real.log_pos (by linarith)) (by positivity), mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left (log_sq h) (Real.sqrt_nonneg x)

end Buthe2016Repair.v1
