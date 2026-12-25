/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bassem Abi-Farah
-/
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import LeanCert.Tactic.LeanCert
import IEANTN.Nodes.ZetaLogDerivValues.v1.Conclusions
import ConvexTail
import PartialTH

/-!
# `ζ'/ζ(3/2) = -1.5052353558…`

## Route

1. `ζ(3/2) = Z = ∑ n^(-3/2)` and `ζ'(3/2) = -D`, `D = ∑ log n · n^(-3/2)` — `LSeries` for the
   constant sequence `1` and its derivative `LSeries_deriv`, on `re s > 1`.
2. Split both at `N = 400`. The partial sums come from `PartialTH.partial_bounds_th`
   (kernel-checked `√n` and factorisation data, LeanCert prime-log brackets).
3. The tails come from `ConvexTail.tail_g` / `tail_h`: midpoint and trapezoid rules for the convex
   summands, `-P(400) - f(400)/2 ≤ tail ≤ -P(400 + 1/2)`. `√400 = 20` exactly.
4. `Z ∈ [2.6123753096, 2.6123753682]`, `D ∈ [3.9322395290, 3.9322398416]`, hence
   `ζ'/ζ(3/2) = -D/Z` within `10⁻⁶` of `-1.505235`.

Every numeral is reproduced by `scripts/certificate_logDeriv_three_halves.py`.
-/

namespace ZetaLogDerivValues.v1.ThreeHalves

open Complex LSeries Real Filter Topology
open ZetaLogDerivValues.v1.ConvexTail ZetaLogDerivValues.v1.PartialTH

/-- `Z = ∑ n^(-3/2) = ζ(3/2)`. -/
noncomputable def Z : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))

/-- `D = ∑ log n · n^(-3/2) = -ζ'(3/2)`. -/
noncomputable def D : ℝ := ∑' n : ℕ, Real.log n * (n : ℝ) ^ (-(3 / 2 : ℝ))

/-! ### Step 1: the analytic reduction -/

lemma term_cpow (n : ℕ) :
    ((n : ℂ) ^ ((3 : ℂ) / 2))⁻¹ = (((n : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) := by
  rw [Real.rpow_neg (Nat.cast_nonneg n), Complex.ofReal_inv,
    Complex.ofReal_cpow (Nat.cast_nonneg n)]
  push_cast; ring_nf

lemma zeta_three_halves : riemannZeta (3 / 2) = (Z : ℂ) := by
  have h : (1 : ℝ) < ((3 : ℂ) / 2).re := by norm_num
  rw [← LSeries_one_eq_riemannZeta h, Z, Complex.ofReal_tsum]
  unfold LSeries
  congr 1; ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [term_of_ne_zero hn, Pi.one_apply, one_div, term_cpow n]

lemma deriv_zeta_three_halves : deriv riemannZeta (3 / 2) = -(D : ℂ) := by
  have h2 : (1 : ℝ) < ((3 : ℂ) / 2).re := by norm_num
  have hEq : deriv (LSeries 1) (3 / 2) = deriv riemannZeta (3 / 2) := by
    refine Filter.EventuallyEq.deriv_eq <| Filter.eventuallyEq_iff_exists_mem.mpr ?_
    exact ⟨{z | 1 < z.re}, (isOpen_lt continuous_const continuous_re).mem_nhds h2,
      fun _ hz ↦ LSeries_one_eq_riemannZeta hz⟩
  rw [← hEq, LSeries_deriv (by rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast h2)]
  rw [D, Complex.ofReal_tsum]
  congr 1
  unfold LSeries
  congr 1; ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [term_of_ne_zero hn]
    simp only [logMul, Pi.one_apply, mul_one]
    rw [div_eq_mul_inv, term_cpow n, Complex.ofReal_mul, Complex.ofReal_log (Nat.cast_nonneg n)]
    rfl

lemma logDeriv_three_halves_eq :
    deriv riemannZeta (3 / 2) / riemannZeta (3 / 2) = ((-D / Z : ℝ) : ℂ) := by
  rw [deriv_zeta_three_halves, zeta_three_halves]; push_cast; ring

/-! ### Steps 2–3: splitting and the tail constants -/

lemma decomp (f : ℝ → ℝ) (hs : Summable fun i : ℕ ↦ f (400 + 1 + i)) :
    ∑' n : ℕ, f n = ∑ n ∈ Finset.range 401, f n + ∑' i : ℕ, f (400 + 1 + i) := by
  have e : (fun i : ℕ ↦ f ((i + 401 : ℕ) : ℝ)) = fun i : ℕ ↦ f (400 + 1 + i) := by
    funext i; push_cast; ring_nf
  have hs' : Summable (fun n : ℕ ↦ f n) :=
    (summable_nat_add_iff 401).mp (by rw [e]; exact hs)
  rw [← hs'.sum_add_tsum_nat_add 401, e]

lemma sqrt_400 : Real.sqrt 400 = 20 := by
  rw [show (400 : ℝ) = 20 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)

lemma rpow_neg_half (x : ℝ) (hx : 0 < x) : x ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt x := by
  rw [Real.rpow_neg hx.le, Real.sqrt_eq_rpow]; exact (one_div _).symm

lemma sqrt_4005_ge : (200124960961 : ℝ) / 10000000000 ≤ Real.sqrt (400 + 1 / 2) :=
  Real.le_sqrt_of_sq_le (by norm_num)

lemma log_400_ge : (5991464547 : ℝ) / 1000000000 ≤ Real.log 400 := by
  leancert (trust := kernel)

lemma log_4005_le : Real.log (400 + 1 / 2) ≤ (5992713767 : ℝ) / 1000000000 := by
  leancert (trust := kernel)

lemma Z_bounds : (2612375309 : ℝ) / 10 ^ 9 ≤ Z ∧ Z ≤ (2612375369 : ℝ) / 10 ^ 9 := by
  obtain ⟨hs, h1, h2⟩ := tail_g 400 (by norm_num)
  obtain ⟨p1, p2, -, -⟩ := partial_bounds_th
  have hZ : Z = ∑ n ∈ Finset.range 401, g n + ∑' i : ℕ, g (400 + 1 + i) := decomp g hs
  have e1 : -Pg 400 - g 400 / 2 = 1 / 10 - 1 / 16000 := by
    simp only [Pg, g]
    rw [rpow_neg_half _ (by norm_num), rpow_three_halves_neg _ (by norm_num), sqrt_400]; norm_num
  have e2 : -Pg (400 + 1 / 2) = 2 / Real.sqrt (400 + 1 / 2) := by
    simp only [Pg]; rw [rpow_neg_half _ (by norm_num)]; ring
  have hs0 := sqrt_4005_ge
  have e3 : 2 / Real.sqrt (400 + 1 / 2) ≤ 2 / ((200124960961 : ℝ) / 10000000000) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs0
  rw [e1] at h1; rw [e2] at h2
  have p1' : (2512437809622690 : ℝ) / 10 ^ 15 ≤ ∑ n ∈ Finset.range 401, g n := p1
  have p2' : ∑ n ∈ Finset.range 401, g n ≤ (2512437809623251 : ℝ) / 10 ^ 15 := p2
  rw [hZ]; constructor <;> norm_num at * <;> linarith

lemma D_bounds : (3932239529 : ℝ) / 10 ^ 9 ≤ D ∧ D ≤ (3932239842 : ℝ) / 10 ^ 9 := by
  obtain ⟨hs, h1, h2⟩ := tail_h 400 (by norm_num)
  obtain ⟨-, -, p1, p2⟩ := partial_bounds_th
  have hD : D = ∑ n ∈ Finset.range 401, h n + ∑' i : ℕ, h (400 + 1 + i) := decomp h hs
  have e1 : -Ph 400 - h 400 / 2 = Real.log 400 * (1 / 10 - 1 / 16000) + 1 / 5 := by
    simp only [Ph, h]
    rw [rpow_neg_half _ (by norm_num), rpow_three_halves_neg _ (by norm_num), sqrt_400]; ring
  have e2 : -Ph (400 + 1 / 2) = 2 * (Real.log (400 + 1 / 2) + 2) / Real.sqrt (400 + 1 / 2) := by
    simp only [Ph]; rw [rpow_neg_half _ (by norm_num)]; ring
  have hs0 := sqrt_4005_ge
  have hl1 := log_400_ge
  have hl2 := log_4005_le
  have hlog0 : 0 ≤ Real.log (400 + 1 / 2) := Real.log_nonneg (by norm_num)
  have e3 : 2 * (Real.log (400 + 1 / 2) + 2) / Real.sqrt (400 + 1 / 2) ≤
      2 * ((5992713767 : ℝ) / 1000000000 + 2) / ((200124960961 : ℝ) / 10000000000) :=
    div_le_div₀ (by positivity) (by linarith) (by norm_num) hs0
  rw [e1] at h1; rw [e2] at h2
  have p1' : (3133467540844731 : ℝ) / 10 ^ 15 ≤ ∑ n ∈ Finset.range 401, h n := p1
  have p2' : ∑ n ∈ Finset.range 401, h n ≤ (3133467541614958 : ℝ) / 10 ^ 15 := p2
  rw [hD]; constructor <;> norm_num at * <;> linarith

/-! ### Step 4: assembly -/

/-- `ζ'/ζ(3/2) = -1.505235 ± 10⁻⁶`. -/
theorem logDeriv_three_halves : ZetaLogDerivValues.v1.logDeriv_three_halves := by
  refine ⟨-D / Z, ?_, logDeriv_three_halves_eq⟩
  obtain ⟨hZ1, hZ2⟩ := Z_bounds
  obtain ⟨hD1, hD2⟩ := D_bounds
  have hZ0 : 0 < Z := lt_of_lt_of_le (by norm_num) hZ1
  have hc : -D / Z - (-1.505235) = (1.505235 * Z - D) / Z := by field_simp; ring
  rw [IEANTN.margin, pow_zero, one_mul, hc, abs_div, abs_of_pos hZ0, div_le_iff₀ hZ0, abs_le]
  constructor <;> nlinarith

end ZetaLogDerivValues.v1.ThreeHalves
