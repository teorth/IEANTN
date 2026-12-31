/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard, Teddy Tennant
-/
import SmallRange
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Small arguments in Büthe's Theorem 2

Adapted from `Buthe2016Repair.v1/PsiInitial.lean` and Joshua Pinckard's
`SmallRange`. Test a whole cell `[n,n+1)` against the Schoenfeld bound at
its left endpoint, squaring to avoid computing a square root. The two walks
differ only in which jumps contribute and where to start testing.
-/

open Real ButheNumericsRiemannPi.v1.Dev
open scoped ArithmeticFunction.vonMangoldt

namespace Buthe2016.v4

private def factor (n : ℕ) : ℕ :=
  if n % 2 = 0 then 2 else minFacLoop n 3 34

private theorem factor_spec {n : ℕ} (h : 2 ≤ n) (h' : n ≤ 5000) :
    (factor n).Prime ∧ factor n ∣ n := by
  unfold factor
  split
  · exact ⟨Nat.prime_two, Nat.dvd_of_mod_eq_zero (by assumption)⟩
  · refine minFacLoop_spec 34 n 3 (by omega) (by omega) le_rfl rfl (by omega) ?_
    intro k hk hk'
    have : k = 2 := by omega
    subst k
    omega

private def lambdaBounds (n : ℕ) : ℕ × ℕ :=
  forceNat (factor n) fun p ↦
    if (divOutAux p n 0 13).2 = 1 then logRat p 1 else (0, 0)

private theorem lambdaBounds_spec {n : ℕ} (h : 2 ≤ n) (h' : n ≤ 5000) :
    ((lambdaBounds n).1 : ℝ) / SCALE ≤ Λ n ∧ Λ n ≤ ((lambdaBounds n).2 : ℝ) / SCALE := by
  simp only [lambdaBounds, forceNat_eq]
  let p := factor n
  obtain ⟨hp, hd⟩ : p.Prime ∧ p ∣ n := factor_spec h h'
  obtain ⟨_, hmul, _, hnd⟩ := divOutAux_spec 13 p n 0 hp.two_le (by omega) (by omega)
  simp only [Nat.sub_zero] at hmul
  split
  · next hr =>
      rw [show (divOutAux p n 0 13).2 = 1 from hr, mul_one] at hmul
      have hk : (divOutAux p n 0 13).1 ≠ 0 := by
        intro he
        rw [he, pow_zero] at hmul
        omega
      have hv : Λ n = log (p : ℝ) := by
        rw [← hmul, ArithmeticFunction.vonMangoldt_apply_pow hk,
          ArithmeticFunction.vonMangoldt_apply_prime hp]
      have hpn := Nat.le_of_dvd (by omega : 0 < n) hd
      rw [hv]
      simpa only [Nat.cast_one, div_one] using
        logRat_spec (a := p) (b := 1) (by decide) hp.one_lt.le (by omega)
  · next hr =>
      have hz : Λ n = 0 := by
        apply ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
        intro hpp
        have hu := isPrimePow_iff_unique_prime_dvd.mp hpp
        let r := (divOutAux p n 0 13).2
        have hd' : r ∣ n := hmul ▸ dvd_mul_left _ _
        have he : p = r.minFac := hu.unique ⟨hp, hd⟩
          ⟨Nat.minFac_prime hr, dvd_trans (Nat.minFac_dvd r) hd'⟩
        apply hnd
        change p ∣ r
        exact dvd_trans (dvd_of_eq he) (Nat.minFac_dvd r)
      simp [hz]

private noncomputable def F (theta : Bool) :=
  if theta then Chebyshev.theta else Chebyshev.psi

private def jump (theta : Bool) (n : ℕ) : ℕ × ℕ :=
  if theta then (if factor n = n then logRat n 1 else (0, 0)) else lambdaBounds n

private theorem jump_spec (theta : Bool) {n : ℕ} (hn : 1 ≤ n) (hu : n + 1 ≤ 5000) :
    let b := jump theta (n + 1)
    (b.1 : ℝ) / SCALE ≤ F theta ((n + 1 : ℕ) : ℝ) - F theta n ∧
    F theta ((n + 1 : ℕ) : ℝ) - F theta n ≤ (b.2 : ℝ) / SCALE := by
  cases theta
  · simp only [F, jump, Bool.false_eq_true, ↓reduceIte, psi_nat_succ, add_sub_cancel_left]
    exact lambdaBounds_spec (by omega) hu
  simp only [F, jump, ↓reduceIte, Chebyshev.theta_eq_sum_Icc, Finset.sum_filter,
    Nat.floor_natCast, Finset.sum_Icc_succ_top (Nat.zero_le (n + 1)), add_sub_cancel_left]
  obtain ⟨hp, hd⟩ := factor_spec (by omega) hu
  have hiff : factor (n + 1) = n + 1 ↔ (n + 1).Prime :=
    ⟨fun e ↦ e ▸ hp, fun h ↦ (Nat.prime_dvd_prime_iff_eq hp h).mp hd⟩
  simp only [hiff]
  split
  · simpa using logRat_spec (a := n + 1) (b := 1) (by decide) (by omega) (by omega)
  · simp

private def start (theta : Bool) : ℕ := if theta then 599 else 59

private def test (n lo hi : ℕ) : Bool :=
  let d := max ((n + 1) * SCALE - lo) (hi - n * SCALE)
  (d * 8 * 31416 * SCALE) ^ 2 ≤ n * ((logRat n 1).1) ^ 4 * 10000 ^ 2

private def cells (theta : Bool) (n lo hi : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    (n < start theta || test n lo hi) &&
      forceNat (n + 1) fun m ↦
        let b := jump theta m
        forceNat (lo + b.1) fun l ↦
        forceNat (hi + b.2) fun u ↦ cells theta m l u k

private theorem bound {n d : ℕ} {x : ℝ} (hn : 1 ≤ n) (hu : n ≤ 5000) (hx : (n : ℝ) ≤ x)
    (hd : (d * 8 * 31416 * SCALE) ^ 2 ≤ n * ((logRat n 1).1) ^ 4 * 10000 ^ 2) :
    (d : ℝ) / SCALE ≤ √x * log x ^ 2 / (8 * π) := by
  have hs := SCALE_pos
  have hlog : ((logRat n 1).1 : ℝ) / SCALE ≤ log x := by
    apply le_trans _ (log_le_log (by exact_mod_cast (show 0 < n by omega)) hx)
    simpa using (logRat_spec (a := n) (b := 1) (by decide) hn (by omega)).1
  have hc : ((d : ℝ) * 8 * 31416 * SCALE) ^ 2 ≤
      (n : ℝ) * ((logRat n 1).1 : ℝ) ^ 4 * 10000 ^ 2 := by exact_mod_cast hd
  have h : (d : ℝ) * 8 * 31416 * SCALE ≤ √(n : ℝ) * ((logRat n 1).1 : ℝ) ^ 2 * 10000 := by
    apply le_of_sq_le_sq _ (by positivity)
    conv_rhs => rw [mul_pow, mul_pow, sq_sqrt (by positivity)]
    exact hc.trans_eq (by ring)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (d : ℝ) / SCALE * (8 * 3.1416) := by gcongr; exact pi_lt_d4.le
    _ ≤ √(n : ℝ) * (((logRat n 1).1 : ℝ) / SCALE) ^ 2 := by
      field_simp
      linarith
    _ ≤ _ := by gcongr

private theorem cells_sound {theta : Bool} {k n lo hi : ℕ} {x : ℝ}
    (hmin : (start theta : ℝ) ≤ x) (hmax : x ≤ 5000)
    (hc : cells theta n lo hi k = true) (hn : 1 ≤ n)
    (hl : (lo : ℝ) / SCALE ≤ F theta n) (hu : F theta n ≤ (hi : ℝ) / SCALE)
    (hx : (n : ℝ) ≤ x) (hx' : x < ((n + k : ℕ) : ℝ)) :
    |F theta x - x| ≤ √x * log x ^ 2 / (8 * π) := by
  induction k generalizing n lo hi with
  | zero => simp at hx'; linarith
  | succ k ih =>
    simp only [cells, forceNat_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    obtain ⟨ht, hc⟩ := hc
    by_cases h : x < (n : ℝ) + 1
    · have he : F theta x = F theta n := by
        have hf := (Nat.floor_eq_iff' (by omega : n ≠ 0)).mpr ⟨hx, h⟩
        cases theta
        · exact (Chebyshev.psi_eq_psi_coe_floor x).trans (by rw [hf]; rfl)
        · exact (Chebyshev.theta_eq_theta_coe_floor x).trans (by rw [hf]; rfl)
      have ht' := ht.resolve_left (by
        intro hh
        have : ((n + 1 : ℕ) : ℝ) ≤ start theta := by exact_mod_cast (Nat.succ_le_of_lt hh)
        push_cast at this
        linarith)
      simp only [test, decide_eq_true_eq] at ht'
      let d := max ((n + 1) * SCALE - lo) (hi - n * SCALE)
      have hd₁ : ((n : ℝ) + 1) * SCALE ≤ d + (lo : ℝ) := by
        exact_mod_cast (Nat.sub_le_iff_le_add.mp (le_max_left _ _) : (n + 1) * SCALE ≤ d + lo)
      have hd₂ : (hi : ℝ) ≤ d + (n : ℝ) * SCALE := by
        exact_mod_cast (Nat.sub_le_iff_le_add.mp (le_max_right _ _) : hi ≤ d + n * SCALE)
      refine le_trans ?_ (bound hn (by exact_mod_cast hx.trans hmax) hx ht')
      rw [he, abs_le]
      rw [div_le_iff₀ SCALE_pos] at hl
      rw [le_div_iff₀ SCALE_pos] at hu
      change -((d : ℝ) / SCALE) ≤ _ ∧ _ ≤ (d : ℝ) / SCALE
      rw [neg_le, le_div_iff₀ SCALE_pos, le_div_iff₀ SCALE_pos]
      have hm := mul_le_mul_of_nonneg_right hx SCALE_pos.le
      have hm' := mul_le_mul_of_nonneg_right h.le SCALE_pos.le
      constructor <;> linarith
    · have hm : ((n + 1 : ℕ) : ℝ) ≤ x := by push_cast; linarith
      obtain ⟨h₁, h₂⟩ := jump_spec theta hn (by exact_mod_cast hm.trans hmax)
      refine ih hc (by omega) ?_ ?_ hm ?_
      · rw [Nat.cast_add, add_div]; linarith
      · rw [Nat.cast_add hi, add_div]; linarith
      · push_cast at hx' ⊢; linarith
set_option maxRecDepth 10000 in
private theorem psi_check : cells false 1 0 0 4999 = true := by decide +kernel

set_option maxRecDepth 3000 in
private theorem theta_check : cells true 1 0 0 1427 = true := by decide +kernel

theorem psi_initial {x : ℝ} (hx : 59 < x) (hu : x < 5000) :
    |Chebyshev.psi x - x| ≤ √x * log x ^ 2 / (8 * π) := by
  apply cells_sound (x := x) _ hu.le psi_check (by decide)
  all_goals norm_num [F, start, Chebyshev.psi_one] <;> linarith

theorem theta_initial {x : ℝ} (hx : 599 < x) (hu : x ≤ 1427) :
    |Chebyshev.theta x - x| ≤ √x * log x ^ 2 / (8 * π) := by
  apply cells_sound (x := x) _ (by linarith) theta_check (by decide)
  all_goals norm_num [F, start, Chebyshev.theta_one] <;> linarith

end Buthe2016.v4
