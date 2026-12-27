/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import LogIntegral
import Primes
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import IEANTN.Nodes.Johnston.v1.Conclusions

/-!
# Johnston's `π*` lines are false at `x = 96.9`

Johnston, *Improving bounds on prime counting functions by partial verification of the Riemann
hypothesis*, Ramanujan J. 59 (2022), Theorem 3.2 and Corollary 3.3: `|π*(x) − li(x)| < √x log x /
(8π)` for `x ≥ 59`, with `(9.06 / log log x) √(x / log x) ≤ T` given the Riemann hypothesis up to
height `T` in the theorem, and for `x ≤ 1.101·10²⁶` in the corollary.

At `x = 96.9` we have `π*(x) = 413/15 ≈ 27.533`, `li(x) ≈ 29.451` and `√x log x / (8π) ≈ 1.791`,
so the bound misses by `0.126`. The range condition needs the Riemann hypothesis up to height
`27.43`; the proof takes `T = 30`.

Büthe's (7.1) fails at the same point, and the bounds are the same ones:

* `li 2 = ∫₀² g ≥ ∫₀² 3 / (5 + t) = 3 log (7/5)`, where `g t = 1 / log t − 1 / (t − 1)`, from the
  Padé bound `log t ≤ (t − 1)(t + 5) / (4t + 2)` (`log_le_pade`);
* `Li 96.9 ≥ 28.37` by the midpoint rule on 24 blocks, which is a lower bound because `1 / log` is
  convex. Every logarithm is bounded through `log 2`, from integer comparisons `p ^ k ≤ 2 ^ j q ^ k`
  checked by the kernel.

`g`, `li_eq` and `midpoint_le_integral` come from `LogIntegral`, the prime test from `Primes`.
-/

open Real MeasureTheory Set Filter Topology

namespace JohnstonCounterexamples.v1.Johnston

open ButheNumerics.v2.Dev

/-! ### `li x = li 2 + Li x` -/

theorem intervalIntegrable_inv_log {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ 1 / log t) volume a b :=
  ContinuousOn.intervalIntegrable fun t ht ↦ by
    rw [uIcc_of_le hab] at ht
    exact (continuousAt_const.div (continuousAt_log (by linarith [ht.1]))
      (log_pos (by linarith [ht.1])).ne').continuousWithinAt

/-- `li x = li 2 + Li x`, with `li 2` written as `∫₀² g`. -/
theorem li_eq_add_Li {x : ℝ} (hx : 2 ≤ x) :
    IEANTN.li x = (∫ t in Ioc 0 2, g t) + IEANTN.Li x := by
  have hpole : IntervalIntegrable (fun t : ℝ ↦ 1 / (t - 1)) volume 2 x := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [uIcc_of_le hx] at ht
    exact (continuousAt_const.div (by fun_prop) (by linarith [ht.1])).continuousWithinAt
  have h2x : ∫ t in (2 : ℝ)..x, g t = IEANTN.Li x - log (x - 1) := by
    rw [IEANTN.Li]
    simp only [g]
    rw [intervalIntegral.integral_sub (intervalIntegrable_inv_log (by norm_num) hx) hpole,
      intervalIntegral.integral_comp_sub_right (fun t ↦ 1 / t), integral_one_div]
    · norm_num
    · rw [mem_uIcc]; rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> linarith
  have hg02 : IntervalIntegrable g volume 0 2 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr (integrableOn_g 2)
  have hg2x : IntervalIntegrable g volume 2 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
      ((integrableOn_g x).mono_set (Ioc_subset_Ioc_left (by norm_num)))
  rw [li_eq hx, ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ x),
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
    ← intervalIntegral.integral_add_adjacent_intervals hg02 hg2x, h2x]
  ring

/-! ### Logarithms through `log 2` -/

/-- `log (p / q) ≤ (j / k) log 2` from `p ^ k ≤ 2 ^ j q ^ k`. -/
theorem log_le_of_pow {p q k j : ℕ} (h : 0 < p ∧ 0 < q ∧ 0 < k ∧ p ^ k ≤ 2 ^ j * q ^ k) :
    log ((p : ℝ) / q) ≤ j / k * log 2 := by
  obtain ⟨hp, hq, hk, h⟩ := h
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hpow : ((p : ℝ) / q) ^ k ≤ 2 ^ j := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast h
  have := log_le_log (by positivity) hpow
  rw [log_pow, log_pow] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ hk']
  linarith

/-- `(j / k) log 2 ≤ log (p / q)` from `2 ^ j q ^ k ≤ p ^ k`. -/
theorem le_log_of_pow {p q k j : ℕ} (h : 0 < q ∧ 0 < k ∧ 2 ^ j * q ^ k ≤ p ^ k) :
    j / k * log 2 ≤ log ((p : ℝ) / q) := by
  obtain ⟨hq, hk, h⟩ := h
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hpow : (2 : ℝ) ^ j ≤ ((p : ℝ) / q) ^ k := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast h
  have := log_le_log (by positivity) hpow
  rw [log_pow, log_pow] at this
  rw [div_mul_eq_mul_div, div_le_iff₀ hk']
  linarith

/-! ### `Li 96.9`, by the midpoint rule -/

/-- One midpoint block `[a, b]`, with `(a + b) / 2 = p / q` and `log (p / q) ≤ (j / k) log 2`,
followed by the rest of the integral up to `c`. -/
theorem block {a b c v : ℝ} {p q k j : ℕ} (ha : 1 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hm : (a + b) / 2 = p / q) (h : 0 < p ∧ 0 < q ∧ 0 < k ∧ p ^ k ≤ 2 ^ j * q ^ k)
    (hrest : v ≤ ∫ t in b..c, 1 / log t) :
    (b - a) / (j / k * 0.6931471808) + v ≤ ∫ t in a..c, 1 / log t := by
  have hlog : log ((a + b) / 2) ≤ j / k * 0.6931471808 := by
    rw [hm]
    refine (log_le_of_pow h).trans ?_
    gcongr
    exact log_two_lt_d9.le
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_inv_log ha hab)
    (intervalIntegrable_inv_log (by linarith) hbc)]
  linarith [midpoint_le_integral ha hab hlog]

/-- `Li 96.9 ≥ 28.37`; the true value is `28.4055…`. -/
theorem Li_ge : (28.37 : ℝ) ≤ IEANTN.Li 96.9 := by
  have h := block (a := 2) (b := 2.5) (p := 9) (q := 4) (k := 100) (j := 117)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) <|
    block (a := 2.5) (b := 3) (p := 11) (q := 4) (k := 37) (j := 54)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) <|
    block (a := 3) (b := 3.5) (p := 13) (q := 4) (k := 137) (j := 233)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) <|
    block (a := 3.5) (b := 4) (p := 15) (q := 4) (k := 43) (j := 82)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) <|
    block (a := 4) (b := 5) (p := 9) (q := 2) (k := 47) (j := 102)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) <|
    block (a := 5) (b := 6) (p := 11) (q := 2) (k := 37) (j := 91)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) <|
    block (a := 6) (b := 7) (p := 13) (q := 2) (k := 107) (j := 289)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) <|
    block (a := 7) (b := 8) (p := 15) (q := 2) (k := 43) (j := 125)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) <|
    block (a := 8) (b := 10) (p := 9) (q := 1) (k := 47) (j := 149)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) <|
    block (a := 10) (b := 12) (p := 11) (q := 1) (k := 37) (j := 128)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) <|
    block (a := 12) (b := 14) (p := 13) (q := 1) (k := 87) (j := 322)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) <|
    block (a := 14) (b := 16) (p := 15) (q := 1) (k := 43) (j := 168)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) <|
    block (a := 16) (b := 20) (p := 18) (q := 1) (k := 41) (j := 171)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) <|
    block (a := 20) (b := 24) (p := 22) (q := 1) (k := 37) (j := 165)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) <|
    block (a := 24) (b := 28) (p := 26) (q := 1) (k := 77) (j := 362)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) <|
    block (a := 28) (b := 32) (p := 30) (q := 1) (k := 43) (j := 211)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) <|
    block (a := 32) (b := 40) (p := 36) (q := 1) (k := 41) (j := 212)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) <|
    block (a := 40) (b := 48) (p := 44) (q := 1) (k := 37) (j := 202)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) <|
    block (a := 48) (b := 56) (p := 52) (q := 1) (k := 67) (j := 382)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) <|
    block (a := 56) (b := 64) (p := 60) (q := 1) (k := 43) (j := 254)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) <|
    block (a := 64) (b := 72) (p := 68) (q := 1) (k := 34) (j := 207)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) <|
    block (a := 72) (b := 80) (p := 76) (q := 1) (k := 121) (j := 756)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) <|
    block (a := 80) (b := 88) (p := 84) (q := 1) (k := 28) (j := 179)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) <|
    block (a := 88) (b := 96.9) (p := 1849) (q := 20) (k := 32) (j := 209)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (le_of_eq (intervalIntegral.integral_same).symm)
  rw [IEANTN.Li]
  norm_num at h ⊢
  linarith

/-! ### `li 2`, from a Padé bound for `log` -/

/-- The gap in `log t ≤ (t - 1)(t + 5) / (4t + 2)`. -/
noncomputable def pade (t : ℝ) : ℝ := (t - 1) * (t + 5) / (4 * t + 2) - log t

theorem hasDerivAt_pade {t : ℝ} (ht : 0 < t) :
    HasDerivAt pade (4 * (t - 1) ^ 3 / ((4 * t + 2) ^ 2 * t)) t := by
  have hne : 4 * t + 2 ≠ 0 := by positivity
  have h := ((((hasDerivAt_id t).sub_const 1).mul ((hasDerivAt_id t).add_const 5)).div
    (((hasDerivAt_id t).const_mul 4).add_const 2) hne).sub (hasDerivAt_log ht.ne')
  have h2 : HasDerivAt pade _ t := h
  refine h2.congr_deriv ?_
  simp only [id, Pi.mul_apply]
  field_simp
  ring

/-- `log t ≤ (t - 1)(t + 5) / (4t + 2)` for `t > 0`: the gap has derivative
`4 (t - 1)³ / ((4t + 2)² t)`, so it is smallest at `t = 1`, where it is zero. -/
theorem log_le_pade {t : ℝ} (ht : 0 < t) : log t ≤ (t - 1) * (t + 5) / (4 * t + 2) := by
  have hcont : ∀ s : Set ℝ, s ⊆ Ioi 0 → ContinuousOn pade s := fun s hs x hx ↦
    (hasDerivAt_pade (hs hx)).continuousAt.continuousWithinAt
  have hdiff : ∀ s : Set ℝ, s ⊆ Ioi 0 → DifferentiableOn ℝ pade s := fun s hs x hx ↦
    (hasDerivAt_pade (hs hx)).differentiableAt.differentiableWithinAt
  have h1 : pade 1 = 0 := by norm_num [pade]
  suffices 0 ≤ pade t by unfold pade at this; linarith
  rcases le_total 1 t with h | h
  · have hmono : MonotoneOn pade (Ici 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
        (hcont _ fun x hx ↦ mem_Ioi.mpr (lt_of_lt_of_le one_pos hx))
        (hdiff _ fun x hx ↦ by rw [interior_Ici] at hx; exact mem_Ioi.mpr (lt_trans one_pos hx)) ?_
      intro x hx
      rw [interior_Ici] at hx
      have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
      rw [(hasDerivAt_pade hx0).deriv]
      exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith [mem_Ioi.mp hx]) 3))
        (by positivity)
    rw [← h1]
    exact hmono (mem_Ici.mpr le_rfl) h h
  · have hanti : AntitoneOn pade (Ioc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) (hcont _ fun x hx ↦ hx.1)
        (hdiff _ fun x hx ↦ by rw [interior_Ioc] at hx; exact hx.1) ?_
      intro x hx
      rw [interior_Ioc] at hx
      rw [(hasDerivAt_pade hx.1).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
          ((Odd.pow_nonpos_iff ⟨1, rfl⟩).mpr (by linarith [hx.2])))
        (by have := hx.1; positivity)
    rw [← h1]
    exact hanti ⟨ht, h⟩ ⟨one_pos, le_rfl⟩ h

/-- `g t ≥ 3 / (5 + t)` away from the pole. -/
theorem g_ge {t : ℝ} (ht : 0 < t) (h1 : t ≠ 1) : 3 * (5 + t)⁻¹ ≤ g t := by
  have hP := log_le_pade ht
  have hD : 0 < 4 * t + 2 := by positivity
  have hsub : t - 1 ≠ 0 := sub_ne_zero.mpr h1
  have key : (4 * t + 2) / ((t - 1) * (t + 5)) ≤ 1 / log t := by
    rw [← one_div_div]
    rcases lt_or_gt_of_ne h1 with h | h
    · have hR : (t - 1) * (t + 5) / (4 * t + 2) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) hD
      exact (one_div_le_one_div_of_neg hR (log_neg ht h)).mpr hP
    · exact one_div_le_one_div_of_le (log_pos h) hP
  have e : (4 * t + 2) / ((t - 1) * (t + 5)) = 1 / (t - 1) + 3 * (5 + t)⁻¹ := by
    have : t + 5 ≠ 0 := by positivity
    have : 5 + t ≠ 0 := by positivity
    field_simp
    ring
  unfold g
  linarith

/-- `li 2 = ∫₀² g ≥ 3 log (7/5) ≈ 1.0094`; the true value is `1.0451…`. -/
theorem li_two_ge : 3 * log (7 / 5) ≤ ∫ t in Ioc 0 2, g t := by
  have hint : ∫ t in Ioc 0 2, 3 * (5 + t)⁻¹ = 3 * log (7 / 5) := by
    rw [← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_left (fun t ↦ t⁻¹) 5,
      integral_inv_of_pos (by norm_num) (by norm_num)]
    norm_num
  rw [← hint]
  refine integral_mono_ae ?_ (integrableOn_g 2) ?_
  · refine (ContinuousOn.integrableOn_compact isCompact_Icc ?_).mono_set Ioc_subset_Icc_self
    exact continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop)
      fun t ht ↦ (by linarith [ht.1] : (0 : ℝ) < 5 + t).ne')
  · filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))),
      ae_restrict_mem measurableSet_Ioc] with t h1 ht
    exact g_ge ht.1 h1

/-! ### `π*(96.9) ≤ 413/15` -/

theorem primeCounting_eq (N v : ℕ) (h : ((Finset.range (N + 1)).filter
    (isPrime · = true)).card = v) : Nat.primeCounting N = v := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range,
    filter_prime, h]

/-- The `k`-th term of `π*(96.9)` is at most `π(N) / (k + 1)` when `96.9 < (N + 1) ^ (k + 1)`. -/
theorem term_le (k N : ℕ) (P d : ℝ) (hd : (k : ℝ) + 1 = d) (hP : (Nat.primeCounting N : ℝ) ≤ P)
    (hx : (96.9 : ℝ) < ((N : ℝ) + 1) ^ (k + 1)) :
    IEANTN.primeCounting ((96.9 : ℝ) ^ (1 / ((k : ℝ) + 1))) / ((k : ℝ) + 1) ≤ P / d := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hy0 : 0 ≤ (96.9 : ℝ) ^ (1 / ((k : ℝ) + 1)) := by positivity
  have hy : (96.9 : ℝ) ^ (1 / ((k : ℝ) + 1)) < (N : ℝ) + 1 := by
    rw [one_div, rpow_inv_lt_iff_of_pos (by norm_num) (by positivity) hk,
      show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, rpow_natCast]
    exact hx
  have hfl : ⌊(96.9 : ℝ) ^ (1 / ((k : ℝ) + 1))⌋₊ ≤ N :=
    Nat.lt_succ_iff.mp ((Nat.floor_lt hy0).mpr (by push_cast; exact hy))
  rw [← hd, IEANTN.primeCounting]
  gcongr
  exact (Nat.cast_le.mpr (Nat.monotone_primeCounting hfl)).trans hP

theorem riemannPrimeCounting_le : IEANTN.riemannPrimeCounting 96.9 ≤ 413 / 15 := by
  have p96 := primeCounting_eq 96 24 (by decide +kernel)
  have p9 := primeCounting_eq 9 4 (by decide +kernel)
  have p4 := primeCounting_eq 4 2 (by decide +kernel)
  have p3 := primeCounting_eq 3 2 (by decide +kernel)
  have p2 := primeCounting_eq 2 1 (by decide +kernel)
  have p1 := primeCounting_eq 1 0 (by decide +kernel)
  rw [IEANTN.riemannPrimeCounting, tsum_eq_sum (s := Finset.range 6)]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h0 := term_le 0 96 24 1 (by norm_num) (by rw [p96]; norm_num) (by norm_num)
    have h1 := term_le 1 9 4 2 (by norm_num) (by rw [p9]; norm_num) (by norm_num)
    have h2 := term_le 2 4 2 3 (by norm_num) (by rw [p4]; norm_num) (by norm_num)
    have h3 := term_le 3 3 2 4 (by norm_num) (by rw [p3]; norm_num) (by norm_num)
    have h4 := term_le 4 2 1 5 (by norm_num) (by rw [p2]; norm_num) (by norm_num)
    have h5 := term_le 5 2 1 6 (by norm_num) (by rw [p2]; norm_num) (by norm_num)
    linarith
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    have hk1 : (0 : ℝ) ≤ (k : ℝ) + 1 := (Nat.cast_add_one_pos k).le
    have hpc : 0 ≤ IEANTN.primeCounting ((96.9 : ℝ) ^ (1 / ((k : ℝ) + 1))) := Nat.cast_nonneg _
    have h0 := div_nonneg hpc hk1
    refine le_antisymm ?_ h0
    have := term_le k 1 0 ((k : ℝ) + 1) rfl (by rw [p1]; norm_num) ?_
    · rwa [zero_div] at this
    · calc (96.9 : ℝ) < 2 ^ 7 := by norm_num
        _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = ((1 : ℕ) + 1 : ℝ) ^ (k + 1) := by norm_num

/-! ### The counterexample -/

theorem log_969_le : log 96.9 ≤ 4.5748 := by
  have h := log_le_of_pow (p := 969) (q := 10) (k := 10) (j := 66) (by decide +kernel)
  norm_num at h ⊢
  linarith [log_two_lt_d9]

theorem log_969_ge : 4.5 ≤ log 96.9 := by
  have h := le_log_of_pow (p := 969) (q := 10) (k := 50) (j := 325) (by decide +kernel)
  norm_num at h ⊢
  linarith [log_two_gt_d9]

theorem li_ge : 29.378 ≤ IEANTN.li 96.9 := by
  have h := le_log_of_pow (p := 7) (q := 5) (k := 33) (j := 16) (by decide +kernel)
  have h75 : 1.00821 ≤ 3 * log (7 / 5) := by
    norm_num at h ⊢
    linarith [log_two_gt_d9]
  rw [li_eq_add_Li (by norm_num)]
  linarith [li_two_ge, Li_ge]

/-- **The `π*` bound fails at `x = 96.9`.** -/
theorem li_counterexample :
    Real.sqrt 96.9 * Real.log 96.9 / (8 * Real.pi) <
      |IEANTN.riemannPrimeCounting 96.9 - IEANTN.li 96.9| := by
  have hs : Real.sqrt 96.9 ≤ 9.8438 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hl := log_969_le
  have hl0 : 0 ≤ log 96.9 := by linarith [log_969_ge]
  have hR : Real.sqrt 96.9 * Real.log 96.9 / (8 * Real.pi) ≤ 1.792 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul hs hl hl0 (by norm_num), pi_gt_d6]
  have := neg_abs_le (IEANTN.riemannPrimeCounting 96.9 - IEANTN.li 96.9)
  linarith [riemannPrimeCounting_le, li_ge]

theorem loglog_969_ge : 1.497 ≤ log (log 96.9) := by
  have h := le_log_of_pow (p := 9) (q := 2) (k := 25) (j := 54) (by decide +kernel)
  have h45 : log (9 / 2) ≤ log (log 96.9) :=
    log_le_log (by norm_num) (by linarith [log_969_ge])
  norm_num at h h45 ⊢
  linarith [log_two_gt_d9]

/-- Johnston's range condition holds at `x = 96.9` for `T = 30`: the left side is `27.43`. -/
theorem withinRange_30 : Johnston.v1.withinRange 30 96.9 := by
  have hl := log_969_ge
  have hll := loglog_969_ge
  have hs : Real.sqrt (96.9 / log 96.9) ≤ 4.65 := by
    rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by linarith)]
    nlinarith
  have hq : 9.06 / log (log 96.9) ≤ 6.06 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  unfold Johnston.v1.withinRange
  calc 9.06 / log (log 96.9) * Real.sqrt (96.9 / log 96.9)
      ≤ 6.06 * 4.65 := mul_le_mul hq hs (Real.sqrt_nonneg _) (by norm_num)
    _ ≤ 30 := by norm_num

/-- Theorem 3.2's `π*` line is false, given the Riemann hypothesis to height `30`. -/
theorem not_theorem_3_2_li_minus_riemann_pi (h : IEANTN.RiemannHypothesisUpTo 30) :
    ¬ Johnston.v1.theorem_3_2_li_minus_riemann_pi := by
  intro hn
  have := hn 30 h 96.9 (by norm_num) withinRange_30
  linarith [li_counterexample]

/-- Corollary 3.3's `π*` line is false. -/
theorem not_corollary_3_3_li_minus_riemann_pi :
    ¬ Johnston.v1.corollary_3_3_li_minus_riemann_pi := by
  intro hn
  have := hn 96.9 (by norm_num) (by norm_num)
  linarith [li_counterexample]

end JohnstonCounterexamples.v1.Johnston
