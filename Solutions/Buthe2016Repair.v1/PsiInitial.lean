/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard, Teddy Tennant
-/
import SmallRange
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Initial interval for the bound on Chebyshev's ψ

Starting with the certified enclosure at 3000 in Joshua Pinckard's `SmallRange`,
we bound `|x - ψ x|` by 60 on every unit cell up through 5000. The prime-power
detector and strict evaluation below adapt Pinckard's code: use two more trial
divisors (71² > 5000), and only accumulate the logarithms of the prime bases.
In particular the check includes 4096 = 2¹² without needing a weight denominator.
-/

open Real ButheNumericsRiemannPi.v1.Dev
open scoped ArithmeticFunction.vonMangoldt

namespace Buthe2016Repair.v1.Dev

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

/-- Given `lo ≤ SCALE * ψ(n) ≤ hi`, test both endpoints with ψ held constant on
`[n,n+1)`. Then add a scaled enclosure for `Λ(n+1)` and check the next cell. -/
private def cells (n lo hi : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    ((n + 1) * SCALE ≤ lo + 60 * SCALE) && (hi ≤ (n + 60) * SCALE) &&
      forceNat (n + 1) fun m ↦
        let b := lambdaBounds m
        forceNat (lo + b.1) fun l ↦
        forceNat (hi + b.2) fun u ↦ cells m l u k

-- The last cell handles x = 5000; its outgoing update is never used in `cells_sound`.
private theorem checked : cells 3000 st3000.psiLo st3000.psiHi 2001 = true := by
  decide +kernel

private theorem cells_sound {k n lo hi : ℕ} {x : ℝ}
    (hc : cells n lo hi k = true) (hn : 1 ≤ n)
    (hl : (lo : ℝ) / SCALE ≤ Chebyshev.psi n) (hu : Chebyshev.psi n ≤ (hi : ℝ) / SCALE)
    (hx : (n : ℝ) ≤ x) (hx' : x < (n : ℝ) + k) (hmax : x ≤ 5000) :
    |x - Chebyshev.psi x| ≤ 60 := by
  induction k generalizing n lo hi with
  | zero => simp at hx'; linarith
  | succ k ih =>
    simp only [cells, forceNat_eq, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨hc₁, hc₂⟩, hnext⟩
    by_cases h : x < (n : ℝ) + 1
    · rw [Chebyshev.psi_eq_psi_coe_floor,
        (Nat.floor_eq_iff' (by omega : n ≠ 0)).mpr ⟨hx, h⟩]
      have hl' : ((n : ℝ) + 1) * SCALE ≤ (lo : ℝ) + 60 * SCALE := by exact_mod_cast hc₁
      have hu' : (hi : ℝ) ≤ ((n : ℝ) + 60) * SCALE := by exact_mod_cast hc₂
      rw [div_le_iff₀ SCALE_pos] at hl
      rw [le_div_iff₀ SCALE_pos] at hu
      apply abs_le.mpr
      constructor
      · have hm := mul_le_mul_of_nonneg_right hx SCALE_pos.le
        apply le_of_mul_le_mul_right _ SCALE_pos
        linarith
      · have hm := mul_le_mul_of_nonneg_right h.le SCALE_pos.le
        apply le_of_mul_le_mul_right _ SCALE_pos
        linarith
    · have hm : ((n + 1 : ℕ) : ℝ) ≤ x := by push_cast; linarith
      have h5000 : n + 1 ≤ 5000 := by exact_mod_cast hm.trans hmax
      obtain ⟨h₁, h₂⟩ := lambdaBounds_spec (by omega) h5000
      refine ih hnext (by omega) ?_ ?_ hm ?_
      · rw [psi_nat_succ, Nat.cast_add, add_div]
        exact add_le_add hl h₁
      · rw [psi_nat_succ, Nat.cast_add, add_div]
        exact add_le_add hu h₂
      · push_cast at hx' ⊢
        linarith

/-- Unconditional initial interval for the estimate on ψ. -/
theorem psi_initial {x : ℝ} (h : 3000 ≤ x) (h' : x ≤ 5000) :
    |x - Chebyshev.psi x| ≤ √x * log x * (log x - 3) / (8 * π) := by
  obtain ⟨hlog, _, _, _, hl, hu, _⟩ := st3000_valid rfl
  refine (cells_sound checked (by decide) hl hu ?_ ?_ h').trans ?_
  · norm_num; exact h
  · norm_num; linarith
  have hxlog : 8 ≤ log x := by
    norm_num [st3000, SCALE] at hlog
    exact le_trans (by linarith : (8 : ℝ) ≤ log 3000)
      (Real.log_le_log (by norm_num) h)
  have hxsqrt : 50 ≤ √x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * π)]
  calc
    60 * (8 * π) ≤ 50 * 8 * 5 := by linarith [Real.pi_lt_four]
    _ ≤ √x * log x * (log x - 3) := by gcongr; linarith

end Buthe2016Repair.v1.Dev
