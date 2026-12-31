/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Checker

/-! # Soundness of the prime-sum checker -/

namespace Schoenfeld1976.v3

open Real Chebyshev LogBounds Pocklington

private theorem tangent {x : ℝ} (hx : 0 < x) : log x ≤ (9531920 + x) / 760000 := by
  have h := log_le_logUbScaled (k := 19) (n := 760000) (by decide)
  have hb : logUbScaled 19 760000 ≤ 13542000 := by decide +kernel
  have ha : log 760000 ≤ (13.542 : ℝ) := by
    norm_num only [Nat.cast_ofNat] at h
    refine h.trans ?_
    rw [div_le_iff₀ (by unfold SCALE; positivity)]
    have hbr : (logUbScaled 19 760000 : ℝ) ≤ 13542000 := by exact_mod_cast hb
    exact hbr.trans (by norm_num [SCALE])
  have ht := log_le_sub_one_of_pos (show 0 < x / 760000 by positivity)
  rw [log_div hx.ne' (by norm_num)] at ht
  linarith

private theorem gap_sound {n s : ℕ} (hn : 758711 ≤ (n : ℝ)) (h : gap n s = true) :
    (n : ℝ) - 0.0239922 * n / log n < (s : ℝ) / SCALE := by
  have hn0 : 0 < (n : ℝ) := by linarith
  have hl := log_pos (show 1 < (n : ℝ) by linarith)
  refine lt_of_le_of_lt (sub_le_sub_left
    (div_le_div_of_nonneg_left (by positivity) hl (tangent hn0)) (n : ℝ)) ?_
  replace h := of_decide_eq_true h
  unfold SCALE at h
  have h' : (n : ℝ) * 1000000 * (9531920 + n) <
      (s : ℝ) * (9531920 + n) + 239922 * 76000 * n := by exact_mod_cast h
  rw [sub_lt_comm, lt_div_iff₀ (by positivity)]
  norm_num [SCALE]
  linarith

private theorem extend {n s : ℕ} (hg : n < 758711 ∨ gap n s = true)
    {x : ℝ} (hx : 758711 ≤ x) (hxn : x ≤ n) (hs : (s : ℝ) / SCALE ≤ theta x) :
    x - 0.0239922 * x / log x < theta x := by
  have hg' : gap n s = true := hg.resolve_left (not_lt.mpr (by exact_mod_cast hx.trans hxn))
  have hm := mono_sub_c_x_div_log (show (10 : ℝ) ≤ x by linarith)
    (show (10 : ℝ) ≤ n by linarith) hxn
  exact (hm.trans_lt (gap_sound (hx.trans hxn) hg')).trans_le hs

/-- At the prime 758711 the interval starts, so we use the new sum at that one point. -/
private theorem step {p s k : ℕ} (c : PrimeCert) (good : Good (p, s))
    (hlt : p < c.val) (hc : checkCert c = true) (hk : 2 ^ k ≤ c.val)
    (hg : c.val < 758711 ∨
      gap c.val (if c.val = 758711 then s + logLbScaled k c.val else s) = true) :
    Good (c.val, s + logLbScaled k c.val) := by
  have hp := prime_of_checkCert c hc
  have hsum : theta (c.val : ℝ) = log c.val + theta ((c.val - 1 : ℕ) : ℝ) := by
    rw [theta_eq_sum_primesLE_log, theta_eq_sum_primesLE_log]
    have hh := Nat.primesLE_succ (c.val - 1)
    have hh' := Nat.notMem_primesLE (c.val - 1)
    simp only [Nat.sub_add_cancel hp.one_le, hp, ↓reduceIte] at hh
    rw [Nat.sub_add_cancel hp.one_le] at hh'
    rw [hh, Finset.sum_insert hh']
  have hs : ((↑(s + logLbScaled k c.val) : ℝ) / SCALE) ≤ theta (c.val : ℝ) := by
    rw [Nat.cast_add, add_div, add_comm, hsum]
    exact add_le_add (logLbScaled_le_log hk)
      (good.1.trans (theta_mono (Nat.cast_le.mpr (Nat.le_sub_one_of_lt hlt))))
  refine ⟨hs, ?_⟩
  intro x hx hxn
  by_cases hxp : x ≤ p
  · exact good.2 x hx hxp
  apply extend hg hx hxn
  split
  · rename_i he
    exact hs.trans (theta_mono (by rw [he]; exact_mod_cast hx))
  · exact good.1.trans (theta_mono (le_of_not_ge hxp))

private theorem check_sound {a b : ℕ × ℕ} {cs : List (PrimeCert × ℕ)}
    (h : check a cs = some b) (good : Good a) : Good b := by
  induction cs generalizing a with
  | nil =>
    simp only [check, Option.some.injEq] at h
    exact h ▸ good
  | cons z zs ih =>
    obtain ⟨p, s⟩ := a
    obtain ⟨c, k⟩ := z
    rw [check] at h
    have hif {α : Type} {P : Prop} [Decidable P] {a : Option α} {b : α}
        (he : (if P then a else none) = some b) : P ∧ a = some b := by
      split at he
      · exact ⟨by assumption, he⟩
      · contradiction
    obtain ⟨hh, he⟩ := hif h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hh
    exact ih he (step c good hh.1.1.1 hh.1.1.2 hh.1.2 hh.2)

theorem Run.sound {a b : ℕ × ℕ} (h : Run a b) : Good a → Good b := by
  induction h with
  | block h => exact check_sound h
  | join _ _ h₁ h₂ => exact h₂ ∘ h₁

theorem finite_lower (h : Run (0, 0) (1299989, 1298767966695)) {x : ℝ}
    (hx : 758711 ≤ x) (hx' : x ≤ 1300000) : x - 0.0239922 * x / log x < theta x := by
  have h₀ : Good (0, 0) := by
    constructor
    · simp
    · simp only [Nat.cast_zero]
      intro y hy hy'
      linarith
  have good := h.sound h₀
  by_cases hp : x ≤ (1299989 : ℕ)
  · exact good.2 x hx hp
  refine extend (n := 1300000) (s := 1298767966695) (Or.inr ?_) hx ?_
    (good.1.trans (theta_mono (le_of_not_ge hp)))
  · decide +kernel
  · exact_mod_cast hx'

end Schoenfeld1976.v3
