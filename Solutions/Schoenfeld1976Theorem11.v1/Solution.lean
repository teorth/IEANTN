/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Nodes.BKLNW.v2.Conclusions
import IEANTN.Nodes.Buthe.v1.Conclusions
import IEANTN.Nodes.FKS.v3.Conclusions
import IEANTN.Nodes.FKS2.v1.Conclusions
import IEANTN.Nodes.Schoenfeld1976Numerics.v1.Conclusions
import IEANTN.Nodes.Schoenfeld1976Theorem11.v1.Conclusions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Solution: `Schoenfeld1976Theorem11.v1`

Proves the three challenge declarations of `Schoenfeld1976Theorem11.v1`, corresponding to
equations `(7.2)`, `(7.3)`, and the corrigendum-corrected `(7.4)` of Lowell Schoenfeld,
*Sharper bounds for the Chebyshev functions θ(x) and ψ(x). II*, Math. Comp. **30** (1976),
337–360 (p. 342; corrigendum p. 900).

Proof outline:
1. Elementary monotonicity lemmas (no calculus): `ε₀(x)` is antitone and `√x · ε₀(x)` is monotone
   on `[17, ∞)`.
2. Kernel-checked finite ranges (via `decide`, zero `native_decide`):
   - `[1, 17)`: `10^n · lcm(1, …, n) < 27^n` (`27/10 < e`) gives `ψ(x) < x` (following issue #335,
     attributed to `ha123-png`).
   - `[17, 35)`: `2309^(n+1) < 1000^(n+1) · lcm(1, …, n)` and `lcm(1, …, n) < 3^n` give
     `|ψ(x) - x| < x ε₀(x)`.
   - `[101, 1423)`: `Buthe.v1.theorem_2_theta_lower` gives `θ(x) < x`, while a 224-prime rational
     `log p` lower-bound table (verified against `exp(q/1000) ≤ p` via `Real.exp_bound`) proves
     `x(1 - ε₀(x)) < θ(x)` on `[101, 150)`, `[150, 250)`, and `[250, 1423)`.
3. Medium range `[35, e^23]` (`ψ`) and `[1423, e^23]` (`θ`): `Buthe.v1.theorem_2_psi`,
   `Buthe.v1.theorem_2_theta`, and `Buthe.v1.theorem_2_theta_lower`, discharged in one shot by
   monotonicity of `√x · ε₀(x)`.
4. Mid-high range `[e^23, e^576]`: Comparator-verified `Schoenfeld1976Numerics.v1.psi_error_b23`
   (consuming the explicit `IEANTN.RiemannHypothesisUpTo 1894438.5122` premise) together with
   Comparator-verified `BKLNW.v2.corollary_5_1` at `b = 23`.
5. Tail range `[e^576, ∞)`: Comparator-verified `FKS.v3.psi_classical_bound` and
   `FKS2.v1.corollary_14`, discharged uniformly via monotonicity of `u³ exp(-0.5256 u)` for `u ≥ 24`.
-/

namespace Schoenfeld1976Theorem11Solution

open IEANTN Real

/-! ### Section 1: Elementary exponential and `epsilon0` bounds -/

private lemma exp_le_taylor4 {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    Real.exp r ≤ 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + 5 / 96 * r ^ 4 := by
  have h := Real.exp_bound (x := r) (by rw [abs_of_nonneg h0]; exact h1) (n := 4) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 4, r ^ m / (m.factorial : ℝ)) =
      1 + r + r ^ 2 / 2 + r ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum, abs_of_nonneg h0] at h
  have hle := (abs_sub_le_iff.mp h).1
  norm_num [Nat.factorial] at hle
  linarith

private lemma exp_half_le : Real.exp (1 / 2 : ℝ) ≤ 164873 / 100000 := by
  have h := Real.exp_bound (x := (1 / 2 : ℝ)) (by norm_num) (n := 6) (by norm_num)
  have hle := (abs_sub_le_iff.mp h).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at hle
  linarith

private lemma exp_ge_taylor4 {r : ℝ} (h0 : 0 ≤ r) :
    1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 ≤ Real.exp r := by
  have h := Real.sum_le_exp_of_nonneg h0 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  linarith

private def emTable : List ℕ :=
  [10000, 16488, 27185, 44821, 73898, 121838, 200878, 331194,
   546050, 900290, 1484336, 2447270, 4034888, 6652441, 10968080, 18083403]

private lemma emTable_step :
    ∀ m < 15, emTable.getD m 0 * 164873 ≤ emTable.getD (m + 1) 0 * 100000 := by
  decide

private lemma exp_half_nat_le :
    ∀ m : ℕ, m < 16 → Real.exp ((m : ℝ) / 2) ≤ (emTable.getD m 0 : ℝ) / 10000 := by
  intro m
  induction m with
  | zero =>
    intro _
    norm_num [emTable]
  | succ k ih =>
    intro hk
    have hk15 : k < 15 := Nat.lt_of_succ_lt_succ hk
    have hprev := ih (Nat.lt_trans hk15 (by norm_num))
    have hstep_nat := emTable_step k hk15
    have hstep : (emTable.getD k 0 : ℝ) * 164873 ≤ (emTable.getD (k + 1) 0 : ℝ) * 100000 := by
      exact_mod_cast hstep_nat
    have hexp : Real.exp (((k + 1 : ℕ) : ℝ) / 2) = Real.exp ((k : ℝ) / 2) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    have hmul : Real.exp ((k : ℝ) / 2) * Real.exp (1 / 2) ≤
        ((emTable.getD k 0 : ℝ) / 10000) * (164873 / 100000) := by
      exact mul_le_mul hprev exp_half_le (Real.exp_pos _).le (by positivity)
    linarith

private lemma exp_le_of_em_check (y : ℝ) (m : ℕ) (r : ℝ)
    (hm : m < 16) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hy : y = (m : ℝ) / 2 + r) :
    Real.exp y ≤
      ((emTable.getD m 0 : ℝ) / 10000) * (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + 5 / 96 * r ^ 4) := by
  rw [hy, Real.exp_add]
  exact mul_le_mul (exp_half_nat_le m hm) (exp_le_taylor4 hr0 hr1) (Real.exp_pos _).le (by positivity)

private lemma exp_one_gt_27182818 : (27182818 / 10000000 : ℝ) < Real.exp 1 := by
  have h := Real.exp_one_gt_d9
  linarith

private lemma exp_nat_ge (n : ℕ) : ((27182818 / 10000000 : ℝ) ^ n) ≤ Real.exp (n : ℝ) := by
  have h1 : (27182818 / 10000000 : ℝ) ≤ Real.exp 1 := exp_one_gt_27182818.le
  calc (27182818 / 10000000 : ℝ) ^ n ≤ (Real.exp 1) ^ n := by gcongr
    _ = Real.exp ((n : ℝ) * 1) := by rw [Real.exp_nat_mul]
    _ = Real.exp (n : ℝ) := by ring_nf

private lemma sqrt_const_gt : (387 / 1000 : ℝ) < Real.sqrt (8 / (17 * Real.pi)) := by
  rw [Real.lt_sqrt (by norm_num)]
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h1 : (387 / 1000 : ℝ) ^ 2 * (17 * Real.pi) < 8 := by nlinarith
  exact (lt_div_iff₀ (by positivity)).2 h1

private lemma X_ge_half {x : ℝ} (hx : 17 ≤ x) : (1 / 2 : ℝ) ≤ Schoenfeld1976.v1.X x := by
  unfold Schoenfeld1976.v1.X
  rw [Real.le_sqrt (by norm_num) (by
    have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    positivity)]
  have hexp : Real.exp (5 / 2 : ℝ) ≤ 17 := by
    have h := exp_le_of_em_check (5 / 2) 5 0 (by norm_num) le_rfl (by norm_num) (by norm_num)
    norm_num [emTable] at h
    linarith
  have hlog : (5 / 2 : ℝ) ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith
  rw [le_div_iff₀ (by norm_num)]
  norm_num
  linarith

private lemma g_antitone {t₁ t₂ : ℝ} (ht₁ : (1 / 2 : ℝ) ≤ t₁) (hle : t₁ ≤ t₂) :
    Real.sqrt t₂ * Real.exp (-t₂) ≤ Real.sqrt t₁ * Real.exp (-t₁) := by
  have ht₁_pos : 0 < t₁ := by linarith
  set d := t₂ - t₁
  have hd : 0 ≤ d := by linarith
  have hsq : t₂ ≤ t₁ * Real.exp (2 * d) := by
    have h1 : 1 + 2 * d ≤ Real.exp (2 * d) := by linarith [Real.add_one_le_exp (2 * d)]
    nlinarith
  have hsqrt : Real.sqrt t₂ ≤ Real.sqrt t₁ * Real.exp d := by
    have h1 : Real.sqrt t₂ ≤ Real.sqrt (t₁ * Real.exp (2 * d)) := Real.sqrt_le_sqrt hsq
    have h2 : Real.sqrt (t₁ * Real.exp (2 * d)) = Real.sqrt t₁ * Real.exp d := by
      rw [Real.sqrt_mul ht₁_pos.le]
      congr 1
      have : Real.exp (2 * d) = Real.exp d * Real.exp d := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this, Real.sqrt_mul_self (Real.exp_pos d).le]
    linarith
  have hexp : Real.exp (-t₂) = Real.exp (-t₁) * Real.exp (-d) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  calc Real.sqrt t₂ * (Real.exp (-t₁) * Real.exp (-d))
      ≤ (Real.sqrt t₁ * Real.exp d) * (Real.exp (-t₁) * Real.exp (-d)) := by gcongr
    _ = Real.sqrt t₁ * Real.exp (-t₁) * (Real.exp d * Real.exp (-d)) := by ring
    _ = Real.sqrt t₁ * Real.exp (-t₁) := by rw [← Real.exp_add]; simp

private lemma epsilon0_antitone {x₁ x₂ : ℝ} (hx₁ : 17 ≤ x₁) (hle : x₁ ≤ x₂) :
    Schoenfeld1976.v1.epsilon0 x₂ ≤ Schoenfeld1976.v1.epsilon0 x₁ := by
  unfold Schoenfeld1976.v1.epsilon0
  have hXle : Schoenfeld1976.v1.X x₁ ≤ Schoenfeld1976.v1.X x₂ := by
    unfold Schoenfeld1976.v1.X
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hle) (by norm_num)
  have hg := g_antitone (X_ge_half hx₁) hXle
  have hc : 0 ≤ Real.sqrt (8 / (17 * Real.pi)) := Real.sqrt_nonneg _
  calc Real.sqrt (8 / (17 * Real.pi)) * Real.sqrt (Schoenfeld1976.v1.X x₂) *
        Real.exp (-Schoenfeld1976.v1.X x₂)
      = Real.sqrt (8 / (17 * Real.pi)) *
        (Real.sqrt (Schoenfeld1976.v1.X x₂) * Real.exp (-Schoenfeld1976.v1.X x₂)) := by ring
    _ ≤ Real.sqrt (8 / (17 * Real.pi)) *
        (Real.sqrt (Schoenfeld1976.v1.X x₁) * Real.exp (-Schoenfeld1976.v1.X x₁)) := by
        exact mul_le_mul_of_nonneg_left hg hc
    _ = Real.sqrt (8 / (17 * Real.pi)) * Real.sqrt (Schoenfeld1976.v1.X x₁) *
        Real.exp (-Schoenfeld1976.v1.X x₁) := by ring

private lemma sqrt_mul_epsilon0_mono {x₁ x₂ : ℝ} (hx₁ : 17 ≤ x₁) (hle : x₁ ≤ x₂) :
    Real.sqrt x₁ * Schoenfeld1976.v1.epsilon0 x₁ ≤
      Real.sqrt x₂ * Schoenfeld1976.v1.epsilon0 x₂ := by
  have hx₁_pos : 0 < x₁ := by linarith
  have hx₂_pos : 0 < x₂ := by linarith
  have hX₁ : (1 / 2 : ℝ) ≤ Schoenfeld1976.v1.X x₁ := X_ge_half hx₁
  have hXle : Schoenfeld1976.v1.X x₁ ≤ Schoenfeld1976.v1.X x₂ := by
    unfold Schoenfeld1976.v1.X
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_right (Real.log_le_log hx₁_pos hle) (by norm_num)
  have hlog_eq : ∀ y : ℝ, 1 ≤ y → Real.log y = 9.645908801 * (Schoenfeld1976.v1.X y) ^ 2 := by
    intro y hy
    unfold Schoenfeld1976.v1.X
    have hnn : 0 ≤ Real.log y / 9.645908801 := by
      have := Real.log_nonneg hy; positivity
    rw [Real.sq_sqrt hnn]
    ring
  have hsqrt_eq : ∀ y : ℝ, 0 < y → Real.sqrt y = Real.exp (Real.log y / 2) := by
    intro y hy
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]
    congr 1; ring
  have harg : Real.log x₁ / 2 - Schoenfeld1976.v1.X x₁ ≤
      Real.log x₂ / 2 - Schoenfeld1976.v1.X x₂ := by
    rw [hlog_eq x₁ (by linarith), hlog_eq x₂ (by linarith)]
    nlinarith
  unfold Schoenfeld1976.v1.epsilon0
  rw [hsqrt_eq x₁ hx₁_pos, hsqrt_eq x₂ hx₂_pos]
  have hre : ∀ a b c d : ℝ, Real.exp a * (b * c * Real.exp (-d)) =
      b * c * Real.exp (a - d) := by
    intro a b c d
    rw [show a - d = a + -d by ring, Real.exp_add]
    ring
  rw [hre, hre]
  have h1 : Real.sqrt (Schoenfeld1976.v1.X x₁) ≤ Real.sqrt (Schoenfeld1976.v1.X x₂) :=
    Real.sqrt_le_sqrt hXle
  have h2 : Real.exp (Real.log x₁ / 2 - Schoenfeld1976.v1.X x₁) ≤
      Real.exp (Real.log x₂ / 2 - Schoenfeld1976.v1.X x₂) :=
    Real.exp_le_exp.mpr harg
  gcongr

private lemma epsilon0_gt_of_X_le {x Xhi c : ℝ} (hx : 17 ≤ x)
    (hX : Schoenfeld1976.v1.X x ≤ Xhi)
    (hc : c < (387 / 1000 : ℝ) * Real.sqrt Xhi * Real.exp (-Xhi)) :
    c < Schoenfeld1976.v1.epsilon0 x := by
  have hX1 : (1 / 2 : ℝ) ≤ Schoenfeld1976.v1.X x := X_ge_half hx
  have hg := g_antitone hX1 hX
  have hconst := sqrt_const_gt
  have hXhi_pos : 0 < Xhi := by linarith
  have hterm_pos : 0 < Real.sqrt Xhi * Real.exp (-Xhi) := by positivity
  unfold Schoenfeld1976.v1.epsilon0
  calc c < (387 / 1000 : ℝ) * Real.sqrt Xhi * Real.exp (-Xhi) := hc
    _ = (387 / 1000 : ℝ) * (Real.sqrt Xhi * Real.exp (-Xhi)) := by ring
    _ < Real.sqrt (8 / (17 * Real.pi)) * (Real.sqrt Xhi * Real.exp (-Xhi)) := by
        exact mul_lt_mul_of_pos_right hconst hterm_pos
    _ ≤ Real.sqrt (8 / (17 * Real.pi)) *
        (Real.sqrt (Schoenfeld1976.v1.X x) * Real.exp (-Schoenfeld1976.v1.X x)) := by
        exact mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg _)
    _ = Real.sqrt (8 / (17 * Real.pi)) * Real.sqrt (Schoenfeld1976.v1.X x) *
        Real.exp (-Schoenfeld1976.v1.X x) := by ring

private lemma epsilon0_gt_of_params {x Lhi Xhi Ehi SqrLo c : ℝ} {m : ℕ} {r : ℝ}
    (hx : 17 ≤ x) (hlog : Real.log x ≤ Lhi) (hL : Lhi ≤ 9.645908801 * Xhi ^ 2)
    (hXhi_nn : 0 ≤ Xhi) (hm : m < 16) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hXr : Xhi = (m : ℝ) / 2 + r)
    (hE : ((emTable.getD m 0 : ℝ) / 10000) * (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + 5 / 96 * r ^ 4) ≤ Ehi)
    (hE_pos : 0 < Ehi) (hSqr_nn : 0 ≤ SqrLo) (hSqr : SqrLo ^ 2 < Xhi)
    (hc : c < (387 / 1000 : ℝ) * SqrLo * (1 / Ehi)) :
    c < Schoenfeld1976.v1.epsilon0 x := by
  have hX : Schoenfeld1976.v1.X x ≤ Xhi := by
    unfold Schoenfeld1976.v1.X
    rw [Real.sqrt_le_iff]
    refine ⟨hXhi_nn, ?_⟩
    rw [div_le_iff₀ (by norm_num)]; linarith
  apply epsilon0_gt_of_X_le hx hX
  have hexp : Real.exp Xhi ≤ Ehi := (exp_le_of_em_check Xhi m r hm hr0 hr1 hXr).trans hE
  have hsq : SqrLo < Real.sqrt Xhi := (Real.lt_sqrt hSqr_nn).mpr hSqr
  have hinv : 1 / Ehi ≤ Real.exp (-Xhi) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos _) hexp
  have h2 : (387 / 1000 : ℝ) * SqrLo * (1 / Ehi) ≤
      (387 / 1000 : ℝ) * Real.sqrt Xhi * Real.exp (-Xhi) := by gcongr
  linarith

private lemma log_le_of_nat_taylor {x r Lhi : ℝ} {n : ℕ}
    (hx : 0 < x) (hr0 : 0 ≤ r) (hL : Lhi = (n : ℝ) + r)
    (hnum : x ≤ (27182818 / 10000000 : ℝ) ^ n * (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24)) :
    Real.log x ≤ Lhi := by
  rw [Real.log_le_iff_le_exp hx, hL, Real.exp_add]
  have hmul : (27182818 / 10000000 : ℝ) ^ n * (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24) ≤
      Real.exp (n : ℝ) * Real.exp r :=
    mul_le_mul (exp_nat_ge n) (exp_ge_taylor4 hr0) (by positivity) (Real.exp_pos _).le
  linarith

private lemma epsilon0_gt_at_35 : (0.164 : ℝ) < Schoenfeld1976.v1.epsilon0 35 :=
  epsilon0_gt_of_params (Lhi := 3.556) (Xhi := 0.6072) (Ehi := 1.8355) (SqrLo := 0.7792) (m := 1)
    (r := 0.1072) (by norm_num)
    (log_le_of_nat_taylor (n := 3) (r := 0.556) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [emTable]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma epsilon0_gt_at_150 : (0.159 : ℝ) < Schoenfeld1976.v1.epsilon0 150 :=
  epsilon0_gt_of_params (Lhi := 5.011) (Xhi := 0.7208) (Ehi := 2.0565) (SqrLo := 0.8489) (m := 1)
    (r := 0.2208) (by norm_num)
    (log_le_of_nat_taylor (n := 5) (r := 0.011) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [emTable]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma epsilon0_gt_at_250 : (0.157 : ℝ) < Schoenfeld1976.v1.epsilon0 250 :=
  epsilon0_gt_of_params (Lhi := 5.522) (Xhi := 0.7567) (Ehi := 2.132) (SqrLo := 0.8698) (m := 1)
    (r := 0.2567) (by norm_num)
    (log_le_of_nat_taylor (n := 5) (r := 0.522) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [emTable]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma epsilon0_gt_at_1423 : (0.150 : ℝ) < Schoenfeld1976.v1.epsilon0 1423 :=
  epsilon0_gt_of_params (Lhi := 7.261) (Xhi := 0.8677) (Ehi := 2.382) (SqrLo := 0.9315) (m := 1)
    (r := 0.3677) (by norm_num)
    (log_le_of_nat_taylor (n := 7) (r := 0.261) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [emTable]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma epsilon0_gt_at_exp576 :
    (0.00045 : ℝ) < Schoenfeld1976.v1.epsilon0 (Real.exp 576) :=
  epsilon0_gt_of_params (Lhi := 576) (Xhi := 7.728) (Ehi := 2272) (SqrLo := 2.779) (m := 15)
    (r := 0.228) (by linarith [Real.add_one_le_exp (576 : ℝ)]) (by rw [Real.log_exp])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [emTable]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### Section 2: Kernel-checked finite ranges (`[1, 17)`, `[17, 35)`, `[101, 1423)`) -/

private def fastLcm : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.lcm (fastLcm n) (n + 1)

private lemma fastLcm_eq_lcmUpto (n : ℕ) : fastLcm n = Nat.lcmUpto n := by
  induction n with
  | zero =>
    simp [fastLcm, Nat.lcmUpto]
  | succ k ih =>
    unfold fastLcm Nat.lcmUpto
    rw [ih, Nat.lcmUpto]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.lcm_insert]
    simp only [id_eq]
    exact lcm_comm _ _

private lemma lcm_lt_27_div_10 :
    ∀ n ∈ List.range' 1 16, 10 ^ n * fastLcm n < 27 ^ n := by
  decide

private lemma psi_lt_self_of_lt_17 {x : ℝ} (hx1 : 1 ≤ x) (hx17 : x < 17) :
    Chebyshev.psi x < x := by
  set n := ⌊x⌋₊
  have hn1 : 1 ≤ n := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hx1)
  have hn17 : n < 17 := (Nat.floor_lt (by linarith)).mpr hx17
  have hmem : n ∈ List.range' 1 16 := by
    rw [List.mem_range']
    exact ⟨n - 1, by omega, by omega⟩
  have hnat := lcm_lt_27_div_10 n hmem
  rw [fastLcm_eq_lcmUpto] at hnat
  have hreal : (10 : ℝ) ^ n * (Nat.lcmUpto n : ℝ) < (27 : ℝ) ^ n := by
    exact_mod_cast hnat
  have hlcm_pos : (0 : ℝ) < (Nat.lcmUpto n : ℝ) := by
    exact_mod_cast Nat.lcmUpto_pos n
  have h27 : (Nat.lcmUpto n : ℝ) < (27 / 10 : ℝ) ^ n := by
    rw [div_pow, lt_div_iff₀ (by positivity)]
    linarith
  have he : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp : (Nat.lcmUpto n : ℝ) < Real.exp (n : ℝ) := by
    calc (Nat.lcmUpto n : ℝ) < (27 / 10 : ℝ) ^ n := h27
      _ ≤ (Real.exp 1) ^ n := by gcongr
      _ = Real.exp ((n : ℝ) * 1) := by rw [Real.exp_nat_mul]
      _ = Real.exp (n : ℝ) := by ring_nf
  have hpsi : Chebyshev.psi x < (n : ℝ) := by
    rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto,
        Real.log_lt_iff_lt_exp hlcm_pos]
    exact hexp
  have hfloor_le : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  linarith

private lemma lcm_bounds_17_34 :
    ∀ n ∈ List.range' 17 18,
      2309 ^ (n + 1) < 1000 ^ (n + 1) * fastLcm n ∧ fastLcm n < 3 ^ n := by
  decide

private lemma exp_41_div_49_lt : Real.exp (41 / 49 : ℝ) < 2309 / 1000 := by
  have h := Real.exp_bound (x := (41 / 49 : ℝ)) (by norm_num) (n := 7) (by norm_num)
  have hle := (abs_sub_le_iff.mp h).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at hle
  linarith

private lemma three_lt_exp_11_div_10 : (3 : ℝ) < Real.exp (11 / 10 : ℝ) := by
  have h1 := exp_one_gt_27182818
  have h2 : (1 + 1 / 10 + (1 / 10 : ℝ) ^ 2 / 2) ≤ Real.exp (1 / 10 : ℝ) := by
    have := exp_ge_taylor4 (r := (1 / 10 : ℝ)) (by norm_num)
    linarith
  have h3 : Real.exp (11 / 10 : ℝ) = Real.exp 1 * Real.exp (1 / 10 : ℝ) := by
    rw [← Real.exp_add]; congr 1; norm_num
  rw [h3]
  have hmul : (27182818 / 10000000 : ℝ) * (1 + 1 / 10 + (1 / 10 : ℝ) ^ 2 / 2) <
      Real.exp 1 * Real.exp (1 / 10 : ℝ) := by
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h1 h2 (by norm_num) (Real.exp_pos _)
  norm_num at hmul
  linarith

private lemma psi_abs_lt_of_17_35 {x : ℝ} (hx17 : 17 ≤ x) (hx35 : x < 35) :
    |Chebyshev.psi x - x| < x * Schoenfeld1976.v1.epsilon0 x := by
  set n := ⌊x⌋₊
  have hn17 : 17 ≤ n := (Nat.le_floor_iff (by linarith)).mpr hx17
  have hn35 : n < 35 := (Nat.floor_lt (by linarith)).mpr hx35
  have hmem : n ∈ List.range' 17 18 := by
    rw [List.mem_range']
    exact ⟨n - 17, by omega, by omega⟩
  have ⟨hlo_nat, hhi_nat⟩ := lcm_bounds_17_34 n hmem
  rw [fastLcm_eq_lcmUpto] at hlo_nat hhi_nat
  have hlcm_pos : (0 : ℝ) < (Nat.lcmUpto n : ℝ) := by
    exact_mod_cast Nat.lcmUpto_pos n
  have hfloor_le : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlt_succ : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have heps : (0.164 : ℝ) < Schoenfeld1976.v1.epsilon0 x :=
    lt_of_lt_of_le epsilon0_gt_at_35 (epsilon0_antitone hx17 hx35.le)
  have hlo : (41 / 49 : ℝ) * ((n : ℝ) + 1) < Chebyshev.psi x := by
    rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto,
        Real.lt_log_iff_exp_lt hlcm_pos]
    have hlo_r : (2309 : ℝ) ^ (n + 1) < (1000 : ℝ) ^ (n + 1) * (Nat.lcmUpto n : ℝ) := by
      exact_mod_cast hlo_nat
    have hdiv : (2309 / 1000 : ℝ) ^ (n + 1) < (Nat.lcmUpto n : ℝ) := by
      rw [div_pow, div_lt_iff₀ (by positivity)]
      linarith
    have hexp : Real.exp ((41 / 49 : ℝ) * ((n : ℝ) + 1)) < (2309 / 1000 : ℝ) ^ (n + 1) := by
      have hrewrite : (41 / 49 : ℝ) * ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) * (41 / 49 : ℝ) := by
        push_cast; ring
      rw [hrewrite, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ exp_41_div_49_lt (Real.exp_pos _).le (by omega)
    linarith
  have hhi : Chebyshev.psi x < (11 / 10 : ℝ) * (n : ℝ) := by
    rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto,
        Real.log_lt_iff_lt_exp hlcm_pos]
    have hhi_r : (Nat.lcmUpto n : ℝ) < (3 : ℝ) ^ n := by exact_mod_cast hhi_nat
    have hexp : (3 : ℝ) ^ n < Real.exp ((11 / 10 : ℝ) * (n : ℝ)) := by
      have hrewrite : (11 / 10 : ℝ) * (n : ℝ) = (n : ℝ) * (11 / 10 : ℝ) := by ring
      rw [hrewrite, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ three_lt_exp_11_div_10 (by norm_num) (by omega)
    linarith
  rw [abs_lt]
  constructor
  · have h1 : (41 / 49 : ℝ) * x < Chebyshev.psi x := by nlinarith
    nlinarith
  · have h1 : Chebyshev.psi x < (11 / 10 : ℝ) * x := by nlinarith
    nlinarith

/-! #### 224-prime lower-bound table for `θ(x)` on `[101, 1423)` -/

private def primeLogTable : List (ℕ × ℕ) := [
  (2, 693), (3, 1098), (5, 1609), (7, 1945), (11, 2397), (13, 2564), (17, 2833), (19, 2944), (23, 3135), (29, 3367), (31, 3433), (37, 3610), (41, 3713), (43, 3761), (47, 3849), (53, 3969),
  (59, 4077), (61, 4110), (67, 4204), (71, 4262), (73, 4290), (79, 4369), (83, 4418), (89, 4488), (97, 4574), (101, 4614), (103, 4634), (107, 4672), (109, 4691), (113, 4727), (127, 4843), (131, 4874),
  (137, 4919), (139, 4934), (149, 5003), (151, 5017), (157, 5056), (163, 5093), (167, 5117), (173, 5153), (179, 5187), (181, 5198), (191, 5252), (193, 5262), (197, 5283), (199, 5293), (211, 5351), (223, 5406),
  (227, 5424), (229, 5433), (233, 5450), (239, 5476), (241, 5484), (251, 5525), (257, 5548), (263, 5572), (269, 5594), (271, 5601), (277, 5623), (281, 5638), (283, 5645), (293, 5680), (307, 5726), (311, 5739),
  (313, 5746), (317, 5758), (331, 5801), (337, 5819), (347, 5849), (349, 5854), (353, 5866), (359, 5883), (367, 5905), (373, 5921), (379, 5937), (383, 5947), (389, 5963), (397, 5983), (401, 5993), (409, 6013),
  (419, 6037), (421, 6042), (431, 6065), (433, 6070), (439, 6084), (443, 6093), (449, 6106), (457, 6124), (461, 6133), (463, 6137), (467, 6146), (479, 6171), (487, 6188), (491, 6196), (499, 6212), (503, 6220),
  (509, 6232), (521, 6255), (523, 6259), (541, 6293), (547, 6304), (557, 6322), (563, 6333), (569, 6343), (571, 6347), (577, 6357), (587, 6374), (593, 6384), (599, 6394), (601, 6398), (607, 6408), (613, 6418),
  (617, 6424), (619, 6427), (631, 6446), (641, 6462), (643, 6465), (647, 6472), (653, 6481), (659, 6490), (661, 6493), (673, 6511), (677, 6517), (683, 6526), (691, 6537), (701, 6552), (709, 6563), (719, 6577),
  (727, 6588), (733, 6596), (739, 6605), (743, 6610), (751, 6621), (757, 6629), (761, 6634), (769, 6644), (773, 6650), (787, 6668), (797, 6680), (809, 6695), (811, 6698), (821, 6710), (823, 6712), (827, 6717),
  (829, 6720), (839, 6732), (853, 6748), (857, 6753), (859, 6755), (863, 6760), (877, 6776), (881, 6780), (883, 6783), (887, 6787), (907, 6809), (911, 6814), (919, 6823), (929, 6833), (937, 6842), (941, 6846),
  (947, 6853), (953, 6859), (967, 6873), (971, 6878), (977, 6884), (983, 6890), (991, 6898), (997, 6904), (1009, 6916), (1013, 6920), (1019, 6926), (1021, 6928), (1031, 6937), (1033, 6939), (1039, 6945), (1049, 6955),
  (1051, 6957), (1061, 6966), (1063, 6968), (1069, 6974), (1087, 6990), (1091, 6994), (1093, 6996), (1097, 7000), (1103, 7005), (1109, 7011), (1117, 7018), (1123, 7023), (1129, 7028), (1151, 7048), (1153, 7049), (1163, 7058),
  (1171, 7065), (1181, 7073), (1187, 7079), (1193, 7084), (1201, 7090), (1213, 7100), (1217, 7103), (1223, 7108), (1229, 7113), (1231, 7115), (1237, 7120), (1249, 7129), (1259, 7137), (1277, 7152), (1279, 7153), (1283, 7156),
  (1289, 7161), (1291, 7163), (1297, 7167), (1301, 7170), (1303, 7172), (1307, 7175), (1319, 7184), (1321, 7185), (1327, 7190), (1361, 7215), (1367, 7220), (1373, 7224), (1381, 7230), (1399, 7243), (1409, 7250), (1423, 7260)]

private def checkNoDiv (p d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => true
  | k + 1 => if d * d > p then true else if p % d == 0 then false else checkNoDiv p (d + 1) k

private lemma checkNoDiv_sound (p : ℕ) :
    ∀ fuel d, checkNoDiv p d fuel = true →
      ∀ m, d ≤ m → m < d + fuel → m * m ≤ p → ¬ m ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d _ m h1 h2 _ _; omega
  | succ k ih =>
    intro d hchk m hdm hm_lt hmsq hdiv
    unfold checkNoDiv at hchk
    by_cases hgt : d * d > p
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · simp only [hgt, ↓reduceIte] at hchk
      by_cases hmod : (p % d == 0) = true
      · simp [hmod] at hchk
      · simp only [hmod, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases hEq : m = d
        · subst hEq
          have : p % m = 0 := Nat.mod_eq_zero_of_dvd hdiv
          simp [this] at hmod
        · exact ih (d + 1) hchk m (by omega) (by omega) hmsq hdiv

private def isPrimeFast (p : ℕ) : Bool :=
  decide (2 ≤ p) && checkNoDiv p 2 40

private lemma isPrimeFast_sound {p : ℕ} (hp_le : p ≤ 1600) (h : isPrimeFast p = true) :
    Nat.Prime p := by
  unfold isPrimeFast at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_lt']
  refine ⟨h.1, fun m hm2 hmp hdiv => ?_⟩
  by_cases hsq : m * m ≤ p
  · have hm42 : m < 42 := by nlinarith
    exact checkNoDiv_sound p 40 2 h.2 m hm2 hm42 hsq hdiv
  · obtain ⟨k, hk⟩ := hdiv
    have hk2 : 2 ≤ k := by
      rcases k with _ | _ | k
      · simp at hk; omega
      · simp at hk; omega
      · omega
    have hksq : k * k ≤ p := by
      have hkm : k < m := by nlinarith
      calc k * k ≤ k * m := Nat.mul_le_mul_left k hkm.le
        _ = m * k := Nat.mul_comm k m
        _ = p := hk.symm
    have hk42 : k < 42 := by nlinarith
    exact checkNoDiv_sound p 40 2 h.2 k hk2 hk42 hksq ⟨m, by rw [hk, Nat.mul_comm]⟩

private def checkLogEntry (pq : ℕ × ℕ) : Bool :=
  let p := pq.1
  let q := pq.2
  let m := q / 500
  let rn := q % 500
  let poly := 96 * 1000 ^ 4 + 96 * 1000 ^ 3 * rn + 48 * 1000 ^ 2 * rn ^ 2 +
    16 * 1000 * rn ^ 3 + 5 * rn ^ 4
  decide (p ≤ 1600) && isPrimeFast p && decide (m < 16) &&
    decide (emTable.getD m 0 * poly ≤ p * 10000 * 96 * 1000 ^ 4)

set_option maxRecDepth 20000 in
private lemma primeLogTable_entries_valid :
    primeLogTable.all checkLogEntry = true := by
  decide

private def isStrictInc : List (ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | (p₁, _) :: (p₂, q₂) :: rest => decide (p₁ < p₂) && isStrictInc ((p₂, q₂) :: rest)

private lemma isStrictInc_sound :
    ∀ L : List (ℕ × ℕ), isStrictInc L = true → (L.map Prod.fst).Pairwise (· < ·) := by
  intro L
  induction L with
  | nil => intro _; exact List.Pairwise.nil
  | cons a rest ih =>
    cases rest with
    | nil => intro _; simp
    | cons b tail =>
      intro h
      unfold isStrictInc at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      rw [List.map_cons, List.pairwise_cons]
      refine ⟨?_, hpw⟩
      intro x hx
      rw [List.map_cons] at hx
      rcases List.mem_cons.mp hx with rfl | hx_tail
      · exact h.1
      · exact lt_trans h.1 ((List.pairwise_cons.mp hpw).1 x hx_tail)

set_option maxRecDepth 20000 in
private lemma primeLogTable_strict_inc : isStrictInc primeLogTable = true := by
  decide

private lemma primeLogTable_nodup :
    (primeLogTable.map Prod.fst).Pairwise (· < ·) :=
  isStrictInc_sound primeLogTable primeLogTable_strict_inc

private lemma log_ge_of_checkLogEntry {p q : ℕ} (h : checkLogEntry (p, q) = true) :
    Nat.Prime p ∧ (q : ℝ) / 1000 ≤ Real.log (p : ℝ) := by
  unfold checkLogEntry at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hp_le, hp_fast⟩, hm⟩, hchk⟩
  have hprime : Nat.Prime p := isPrimeFast_sound hp_le hp_fast
  refine ⟨hprime, ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
  rw [Real.le_log_iff_exp_le hp_pos]
  set m := q / 500
  set rn := q % 500
  have hq_eq : q = 500 * m + rn := (Nat.div_add_mod q 500).symm
  have hrn_lt : rn < 500 := Nat.mod_lt q (by norm_num)
  have hy : (q : ℝ) / 1000 = (m : ℝ) / 2 + (rn : ℝ) / 1000 := by
    have hq_r : (q : ℝ) = 500 * (m : ℝ) + (rn : ℝ) := by exact_mod_cast hq_eq
    linarith
  have hr0 : (0 : ℝ) ≤ (rn : ℝ) / 1000 := by positivity
  have hr1 : (rn : ℝ) / 1000 ≤ 1 := by
    have : (rn : ℝ) < 500 := by exact_mod_cast hrn_lt
    linarith
  have hexp := exp_le_of_em_check ((q : ℝ) / 1000) m ((rn : ℝ) / 1000) hm hr0 hr1 hy
  have hchk_r : (emTable.getD m 0 : ℝ) * (96 * (1000 : ℝ) ^ 4 + 96 * (1000 : ℝ) ^ 3 * (rn : ℝ) +
      48 * (1000 : ℝ) ^ 2 * (rn : ℝ) ^ 2 + 16 * (1000 : ℝ) * (rn : ℝ) ^ 3 + 5 * (rn : ℝ) ^ 4) ≤
      (p : ℝ) * 10000 * 96 * (1000 : ℝ) ^ 4 := by exact_mod_cast hchk
  have hden : (0 : ℝ) < 10000 * 96 * (1000 : ℝ) ^ 4 := by positivity
  have hpoly_eq : ((emTable.getD m 0 : ℝ) / 10000) * (1 + (rn : ℝ) / 1000 + ((rn : ℝ) / 1000) ^ 2 / 2 +
      ((rn : ℝ) / 1000) ^ 3 / 6 + 5 / 96 * ((rn : ℝ) / 1000) ^ 4) = ((emTable.getD m 0 : ℝ) *
      (96 * (1000 : ℝ) ^ 4 + 96 * (1000 : ℝ) ^ 3 * (rn : ℝ) + 48 * (1000 : ℝ) ^ 2 * (rn : ℝ) ^ 2 +
        16 * (1000 : ℝ) * (rn : ℝ) ^ 3 + 5 * (rn : ℝ) ^ 4)) / (10000 * 96 * (1000 : ℝ) ^ 4) := by ring
  rw [hpoly_eq] at hexp
  have hbound : ((emTable.getD m 0 : ℝ) * (96 * (1000 : ℝ) ^ 4 + 96 * (1000 : ℝ) ^ 3 * (rn : ℝ) +
      48 * (1000 : ℝ) ^ 2 * (rn : ℝ) ^ 2 + 16 * (1000 : ℝ) * (rn : ℝ) ^ 3 + 5 * (rn : ℝ) ^ 4)) /
      (10000 * 96 * (1000 : ℝ) ^ 4) ≤ (p : ℝ) := (div_le_iff₀ hden).mpr (by linarith)
  linarith

private def coeffFor (n : ℕ) : ℕ :=
  if n < 150 then 841 else if n < 250 then 843 else 850

private def checkPrefixStep : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _, _ => true
  | fuel + 1, n, acc, [] =>
    (decide (n < 101) || decide (coeffFor n * (n + 1) < acc)) &&
      checkPrefixStep fuel (n + 1) acc []
  | fuel + 1, n, acc, (p, q) :: rest =>
    if p ≤ n then
      (decide (n < 101) || decide (coeffFor n * (n + 1) < acc + q)) &&
        checkPrefixStep fuel (n + 1) (acc + q) rest
    else
      (decide (n < 101) || decide (coeffFor n * (n + 1) < acc)) &&
        checkPrefixStep fuel (n + 1) acc ((p, q) :: rest)

private lemma checkPrefixStep_sound :
    ∀ (fuel n acc : ℕ) (L : List (ℕ × ℕ)),
      checkPrefixStep fuel n acc L = true →
      (L.map Prod.fst).Pairwise (· < ·) →
      (∀ pq ∈ L, n ≤ pq.1) →
      ∀ k, n ≤ k → k < n + fuel → 101 ≤ k →
        coeffFor k * (k + 1) <
          acc + ((L.filter (fun pq => decide (pq.1 ≤ k))).map Prod.snd).sum := by
  intro fuel
  induction fuel with
  | zero => intro n acc L _ _ _ k h1 h2 _; omega
  | succ f ih =>
    intro n acc L hchk hpw hge k hnk hkf hk101
    cases L with
    | nil =>
      unfold checkPrefixStep at hchk
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
      by_cases hkn : k = n
      · subst hkn
        rcases hchk.1 with hlt | hok
        · omega
        · simpa using hok
      · have hres := ih (n + 1) acc [] hchk.2 List.Pairwise.nil (by simp) k (by omega) (by omega) hk101
        simpa using hres
    | cons pq rest =>
      rcases pq with ⟨p, q⟩
      unfold checkPrefixStep at hchk
      have hpw_rest : (rest.map Prod.fst).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
      have hlt_rest : ∀ x ∈ rest, p < x.1 := fun x hx =>
        (List.pairwise_cons.mp hpw).1 x.1 (List.mem_map_of_mem hx)
      by_cases hpn : p ≤ n
      · simp only [hpn, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
        have hpeq : p = n := by
          have := hge (p, q) (by simp)
          omega
        have hge_rest : ∀ x ∈ rest, n + 1 ≤ x.1 := fun x hx => by
          have := hlt_rest x hx; omega
        have hpk : p ≤ k := le_trans hpn hnk
        simp only [List.filter_cons, decide_eq_true hpk, ↓reduceIte, List.map_cons, List.sum_cons]
        by_cases hkn : k = n
        · subst hkn
          rcases hchk.1 with hlt | hok
          · omega
          · omega
        · have hres := ih (n + 1) (acc + q) rest hchk.2 hpw_rest hge_rest k (by omega) (by omega) hk101
          omega
      · simp only [hpn, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
        have hge_all : ∀ x ∈ (p, q) :: rest, n + 1 ≤ x.1 := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx_rest
          · omega
          · have := hlt_rest x hx_rest; omega
        by_cases hkn : k = n
        · subst hkn
          rcases hchk.1 with hlt | hok
          · omega
          · omega
        · exact ih (n + 1) acc ((p, q) :: rest) hchk.2 hpw hge_all k (by omega) (by omega) hk101

set_option maxRecDepth 100000 in
private lemma primeLogTable_prefix_ok :
    checkPrefixStep 1423 0 0 primeLogTable = true := by
  decide

private lemma list_map_log_sum_eq_toFinset (L : List (ℕ × ℕ))
    (hnodup : (L.map Prod.fst).Nodup) :
    (L.map (fun pq => Real.log (pq.1 : ℝ))).sum =
      ((L.map Prod.fst).toFinset).sum (fun p => Real.log (p : ℝ)) := by
  induction L with
  | nil => simp
  | cons pq rest ih =>
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons] at hnodup ⊢
    rw [List.nodup_cons] at hnodup
    rw [Finset.sum_insert (by simpa [List.mem_toFinset] using hnodup.1)]
    rw [ih hnodup.2]

private lemma list_sum_log_le_theta (n : ℕ) :
    ∀ L : List (ℕ × ℕ),
      (L.map Prod.fst).Pairwise (· < ·) →
      (∀ pq ∈ L, Nat.Prime pq.1 ∧ (pq.2 : ℝ) / 1000 ≤ Real.log (pq.1 : ℝ) ∧ pq.1 ≤ n) →
      (((L.map Prod.snd).sum : ℕ) : ℝ) / 1000 ≤ Chebyshev.theta (n : ℝ) := by
  intro L hpw hall
  rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast]
  have hnodup : (L.map Prod.fst).Nodup := hpw.imp ne_of_lt
  have hsum_le : (((L.map Prod.snd).sum : ℕ) : ℝ) / 1000 ≤
      (L.map (fun pq => Real.log (pq.1 : ℝ))).sum := by
    induction L with
    | nil => simp
    | cons pq rest ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
      have h1 := (hall pq (by simp)).2.1
      have h2 := ih (List.pairwise_cons.mp hpw).2
        (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        ((List.nodup_cons.mp hnodup).2)
      linarith
  rw [list_map_log_sum_eq_toFinset L hnodup] at hsum_le
  have hsub : (L.map Prod.fst).toFinset ⊆ (Finset.Icc 0 n).filter Nat.Prime := by
    intro p hp
    rw [List.mem_toFinset, List.mem_map] at hp
    rcases hp with ⟨pq, hpq, rfl⟩
    have ⟨hpr, _, hle⟩ := hall pq hpq
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.zero_le _, hle⟩, hpr⟩
  have hfin_le : ((L.map Prod.fst).toFinset).sum (fun p => Real.log (p : ℝ)) ≤
      ((Finset.Icc 0 n).filter Nat.Prime).sum (fun p => Real.log (p : ℝ)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p hp _
    simp only [Finset.mem_filter] at hp
    exact Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
  linarith

private lemma theta_lower_101_1423 {x : ℝ} (hx101 : 101 ≤ x) (hx1423 : x < 1423) :
    x * (1 - Schoenfeld1976.v1.epsilon0 x) < Chebyshev.theta x := by
  set n := ⌊x⌋₊
  have hn101 : 101 ≤ n := (Nat.le_floor_iff (by linarith)).mpr hx101
  have hn1423 : n < 1423 := (Nat.floor_lt (by linarith)).mpr hx1423
  have hlt_succ : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hpref_raw := checkPrefixStep_sound 1423 0 0 primeLogTable primeLogTable_prefix_ok
    primeLogTable_nodup (fun _ _ => Nat.zero_le _) n (Nat.zero_le n) (by omega) hn101
  simp only [zero_add] at hpref_raw
  have hpwL : ((primeLogTable.filter (fun pq => decide (pq.1 ≤ n))).map Prod.fst).Pairwise (· < ·) := by
    have hsub := List.filter_sublist (l := primeLogTable) (p := fun pq => decide (pq.1 ≤ n))
    exact primeLogTable_nodup.sublist (hsub.map Prod.fst)
  have hallL : ∀ pq ∈ primeLogTable.filter (fun pq => decide (pq.1 ≤ n)),
      Nat.Prime pq.1 ∧ (pq.2 : ℝ) / 1000 ≤ Real.log (pq.1 : ℝ) ∧ pq.1 ≤ n := by
    intro pq hpq
    rw [List.mem_filter] at hpq
    have hchk : checkLogEntry pq = true :=
      List.all_eq_true.mp primeLogTable_entries_valid pq hpq.1
    have ⟨hpr, hlog⟩ := log_ge_of_checkLogEntry hchk
    exact ⟨hpr, hlog, of_decide_eq_true hpq.2⟩
  have hth_ge_raw :
      ((((primeLogTable.filter (fun pq => decide (pq.1 ≤ n))).map Prod.snd).sum : ℕ) : ℝ) / 1000 ≤
        Chebyshev.theta x := by
    rw [Chebyshev.theta_eq_theta_coe_floor]
    exact list_sum_log_le_theta n _ hpwL hallL
  generalize hS : ((primeLogTable.filter (fun pq => decide (pq.1 ≤ n))).map Prod.snd).sum = S at hpref_raw hth_ge_raw
  clear hpwL hallL hS
  have hpref_r : (coeffFor n : ℝ) * ((n : ℝ) + 1) < (S : ℝ) := by
    exact_mod_cast hpref_raw
  by_cases h150 : n < 150
  · have hx150 : x ≤ 150 := by
      have : (n : ℝ) + 1 ≤ 150 := by exact_mod_cast h150
      linarith
    have heps : (0.159 : ℝ) < Schoenfeld1976.v1.epsilon0 x :=
      lt_of_lt_of_le epsilon0_gt_at_150 (epsilon0_antitone (by linarith) hx150)
    have hcf : (coeffFor n : ℝ) = 841 := by unfold coeffFor; simp [h150]
    rw [hcf] at hpref_r
    have h1 : (0.841 : ℝ) * ((n : ℝ) + 1) < Chebyshev.theta x := by linarith
    nlinarith
  · by_cases h250 : n < 250
    · have hx250 : x ≤ 250 := by
        have : (n : ℝ) + 1 ≤ 250 := by exact_mod_cast h250
        linarith
      have heps : (0.157 : ℝ) < Schoenfeld1976.v1.epsilon0 x :=
        lt_of_lt_of_le epsilon0_gt_at_250 (epsilon0_antitone (by linarith) hx250)
      have hcf : (coeffFor n : ℝ) = 843 := by unfold coeffFor; simp [h150, h250]
      rw [hcf] at hpref_r
      have h1 : (0.843 : ℝ) * ((n : ℝ) + 1) < Chebyshev.theta x := by linarith
      nlinarith
    · have heps : (0.150 : ℝ) < Schoenfeld1976.v1.epsilon0 x :=
        lt_of_lt_of_le epsilon0_gt_at_1423 (epsilon0_antitone (by linarith) hx1423.le)
      have hcf : (coeffFor n : ℝ) = 850 := by unfold coeffFor; simp [h150, h250]
      rw [hcf] at hpref_r
      have h1 : (0.850 : ℝ) * ((n : ℝ) + 1) < Chebyshev.theta x := by linarith
      nlinarith

/-! ### Section 3: Middle range (`Buthe.v1`, `Schoenfeld1976Numerics.v1`, `BKLNW.v2`) and Tail (`FKS`) -/

private lemma exp_23_le_1e19 : Real.exp 23 ≤ (10 : ℝ) ^ (19 : ℕ) := by
  have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  calc Real.exp 23 = Real.exp ((23 : ℕ) * (1 : ℝ)) := by norm_num
    _ = (Real.exp 1) ^ (23 : ℕ) := by rw [Real.exp_nat_mul]
    _ ≤ (3 : ℝ) ^ (23 : ℕ) := by gcongr
    _ ≤ (10 : ℝ) ^ (19 : ℕ) := by norm_num

private lemma sqrt_mul_eps0_gt_of {a c x : ℝ} (ha : 17 ≤ a) (hx : a ≤ x)
    (h0 : c < Real.sqrt a * Schoenfeld1976.v1.epsilon0 a) :
    c * Real.sqrt x < x * Schoenfeld1976.v1.epsilon0 x := by
  have hx_pos : 0 < x := by linarith
  calc c * Real.sqrt x
      < (Real.sqrt x * Schoenfeld1976.v1.epsilon0 x) * Real.sqrt x :=
        mul_lt_mul_of_pos_right (lt_of_lt_of_le h0 (sqrt_mul_epsilon0_mono ha hx)) (Real.sqrt_pos.mpr hx_pos)
    _ = (Real.sqrt x * Real.sqrt x) * Schoenfeld1976.v1.epsilon0 x := by ring
    _ = x * Schoenfeld1976.v1.epsilon0 x := by rw [Real.mul_self_sqrt hx_pos.le]

private lemma sqrt_mul_eps0_gt_094 {x : ℝ} (hx : 35 ≤ x) :
    (0.94 : ℝ) * Real.sqrt x < x * Schoenfeld1976.v1.epsilon0 x :=
  sqrt_mul_eps0_gt_of (a := 35) (by norm_num) hx (by
    have hsq : (5.9 : ℝ) < Real.sqrt 35 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    nlinarith [epsilon0_gt_at_35])

private lemma sqrt_mul_eps0_gt_195 {x : ℝ} (hx : 1423 ≤ x) :
    (1.95 : ℝ) * Real.sqrt x < x * Schoenfeld1976.v1.epsilon0 x :=
  sqrt_mul_eps0_gt_of (a := 1423) (by norm_num) hx (by
    have hsq : (37 : ℝ) < Real.sqrt 1423 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    nlinarith [epsilon0_gt_at_1423])

private lemma bklnw_f_le_floor {z : ℝ} (hz : 1 ≤ z) :
    BKLNW.v2.f z ≤ (⌊Real.log z / Real.log 2⌋₊ : ℝ) := by
  unfold BKLNW.v2.f
  have hterm : ∀ k ∈ Finset.Icc 3 ⌊Real.log z / Real.log 2⌋₊,
      z ^ ((1 : ℝ) / (k : ℝ) - 1 / 3) ≤ 1 := by
    intro k hk
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hexp : (1 : ℝ) / (k : ℝ) - 1 / 3 ≤ 0 := by
      have hdiv : (1 : ℝ) / (k : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hk3
      linarith
    calc z ^ ((1 : ℝ) / (k : ℝ) - 1 / 3) ≤ z ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hz hexp
      _ = 1 := Real.rpow_zero z
  calc ∑ k ∈ Finset.Icc 3 ⌊Real.log z / Real.log 2⌋₊, z ^ ((1 : ℝ) / (k : ℝ) - 1 / 3)
      ≤ ∑ _k ∈ Finset.Icc 3 ⌊Real.log z / Real.log 2⌋₊, (1 : ℝ) := Finset.sum_le_sum hterm
    _ = ((Finset.Icc 3 ⌊Real.log z / Real.log 2⌋₊).card : ℝ) := by simp
    _ ≤ (⌊Real.log z / Real.log 2⌋₊ : ℝ) := by
        rw [Nat.card_Icc]
        have hnat : ⌊Real.log z / Real.log 2⌋₊ + 1 - 3 ≤ ⌊Real.log z / Real.log 2⌋₊ := by omega
        exact_mod_cast hnat

private lemma log_two_gt_069 : (0.69 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h := exp_le_of_em_check 0.69 1 0.19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [emTable] at h
  linarith

private lemma bklnw_a2_23_le : BKLNW.v2.a₂ 23 ≤ 36 := by
  unfold BKLNW.v2.a₂
  have hlog2 : (0.69 : ℝ) < Real.log 2 := log_two_gt_069
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
  have hfl23 : ⌊(23 : ℝ) / Real.log 2⌋₊ ≤ 33 := by
    have hlt : (23 : ℝ) / Real.log 2 < 34 := by
      rw [div_lt_iff₀ hlog2_pos]; linarith
    have hle : ⌊(23 : ℝ) / Real.log 2⌋₊ < 34 :=
      (Nat.floor_lt (by positivity)).mpr hlt
    omega
  have hf1 : BKLNW.v2.f (Real.exp 23) ≤ 34 := by
    have h1 := bklnw_f_le_floor (z := Real.exp 23) (by
      have := Real.add_one_le_exp (23 : ℝ); linarith)
    rw [Real.log_exp] at h1
    have h2 : (⌊(23 : ℝ) / Real.log 2⌋₊ : ℝ) ≤ 33 := by exact_mod_cast hfl23
    linarith
  have hf2 : BKLNW.v2.f ((2 : ℝ) ^ (⌊(23 : ℝ) / Real.log 2⌋₊ + 1)) ≤ 34 := by
    set N := ⌊(23 : ℝ) / Real.log 2⌋₊ + 1
    have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    have h1 := bklnw_f_le_floor hpow_ge
    have hlog_pow : Real.log ((2 : ℝ) ^ N) / Real.log 2 = (N : ℝ) := by
      rw [Real.log_pow, mul_div_cancel_right₀ _ hlog2_pos.ne']
    rw [hlog_pow, Nat.floor_natCast] at h1
    have hN : (N : ℝ) ≤ 34 := by exact_mod_cast Nat.add_le_add_right hfl23 1
    linarith
  have hmax : max (BKLNW.v2.f (Real.exp 23))
      (BKLNW.v2.f ((2 : ℝ) ^ (⌊(23 : ℝ) / Real.log 2⌋₊ + 1))) ≤ 34 := max_le hf1 hf2
  nlinarith

private lemma psi_sub_theta_lt_of_exp23 {x : ℝ} (hx : Real.exp 23 ≤ x)
    (hcor : BKLNW.v2.corollary_5_1) : Chebyshev.psi x - Chebyshev.theta x < 0.0001 * x := by
  have hlog10 : (2 : ℝ) ≤ Real.log 10 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h := exp_le_of_em_check 2 4 0 (by norm_num) le_rfl (by norm_num) (by norm_num)
    norm_num [emTable] at h; linarith
  have hbound := hcor 23 (by norm_num) (by linarith) x hx
  have ha2 : BKLNW.v2.a₂ 23 ≤ 36 := bklnw_a2_23_le
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 23) hx
  have hxp12 : x ^ ((1 : ℝ) / 2) = x * x ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_one_add' hx_pos.le (by norm_num)]; congr 1; norm_num
  have hxp13 : x ^ ((1 : ℝ) / 3) = x * x ^ (-(2 : ℝ) / 3) := by
    rw [← Real.rpow_one_add' hx_pos.le (by norm_num)]; congr 1; norm_num
  have hpow12 : x ^ (-(1 : ℝ) / 2) ≤ Real.exp (-11.5 : ℝ) := by
    calc x ^ (-(1 : ℝ) / 2) ≤ (Real.exp 23) ^ (-(1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (Real.exp_pos 23) hx (by norm_num)
      _ = Real.exp (-11.5 : ℝ) := by rw [← Real.exp_mul]; congr 1; norm_num
  have hpow23 : x ^ (-(2 : ℝ) / 3) ≤ Real.exp (-15 : ℝ) := by
    calc x ^ (-(2 : ℝ) / 3) ≤ (Real.exp 23) ^ (-(2 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_nonpos (Real.exp_pos 23) hx (by norm_num)
      _ = Real.exp (23 * (-(2 : ℝ) / 3)) := by rw [← Real.exp_mul]
      _ ≤ Real.exp (-15 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
  have hexp115 : Real.exp (-11.5 : ℝ) ≤ 0.00002 := by
    rw [Real.exp_neg]
    have h1 : (50000 : ℝ) ≤ Real.exp 11.5 := by
      rw [show (11.5 : ℝ) = (11 : ℕ) + 0.5 by norm_num, Real.exp_add]
      have hmul := mul_le_mul (exp_nat_ge 11) (by linarith [Real.add_one_le_exp (0.5 : ℝ)] : (1.5 : ℝ) ≤ Real.exp 0.5) (by norm_num) (Real.exp_pos _).le
      norm_num at hmul; linarith
    linarith [inv_anti₀ (by norm_num) h1]
  have hexp15 : Real.exp (-15 : ℝ) ≤ 0.000001 := by
    rw [Real.exp_neg]
    have h1 : (1000000 : ℝ) ≤ Real.exp 15 := by have h15 := exp_nat_ge 15; norm_num at h15; linarith
    have := inv_anti₀ (by norm_num) h1; norm_num at this ⊢; linarith
  have hterm1 : x ^ ((1 : ℝ) / 2) ≤ 0.00002 * x := by rw [hxp12]; nlinarith
  have hterm2 : x ^ ((1 : ℝ) / 3) ≤ 0.000001 * x := by rw [hxp13]; nlinarith
  have hnn13 : 0 ≤ x ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hx_pos.le _
  nlinarith

private lemma tail_cube_exp_antitone {u₁ u₂ : ℝ} (hu₁ : 24 ≤ u₁) (hle : u₁ ≤ u₂) :
    u₂ ^ 3 * Real.exp (-0.5256 * u₂) ≤ u₁ ^ 3 * Real.exp (-0.5256 * u₁) := by
  have hu₁_pos : 0 < u₁ := by linarith
  have hu₂_pos : 0 < u₂ := by linarith
  set d := u₂ - u₁
  have hd : 0 ≤ d := by linarith
  have h1 : u₂ / u₁ ≤ Real.exp (0.1752 * d) := by
    have hadd : 1 + 0.1752 * d ≤ Real.exp (0.1752 * d) := by linarith [Real.add_one_le_exp (0.1752 * d)]
    have hdiv : u₂ / u₁ = 1 + d / u₁ := by field_simp; ring
    have hdu : d / u₁ ≤ 0.1752 * d := (div_le_iff₀ hu₁_pos).mpr (by nlinarith)
    linarith
  have h3 : (u₂ / u₁) ^ 3 ≤ Real.exp (0.5256 * d) := by
    have hpow := pow_le_pow_left₀ (div_nonneg hu₂_pos.le hu₁_pos.le) h1 3
    have hexp3 : (Real.exp (0.1752 * d)) ^ 3 = Real.exp (0.5256 * d) := by rw [← Real.exp_nat_mul]; congr 1; ring
    linarith
  have hmul : u₂ ^ 3 ≤ u₁ ^ 3 * Real.exp (0.5256 * d) := by rw [div_pow, div_le_iff₀ (by positivity)] at h3; linarith
  rw [show Real.exp (-0.5256 * u₂) = Real.exp (-0.5256 * u₁) * Real.exp (-0.5256 * d) by rw [← Real.exp_add]; congr 1; ring]
  calc u₂ ^ 3 * (Real.exp (-0.5256 * u₁) * Real.exp (-0.5256 * d))
      ≤ (u₁ ^ 3 * Real.exp (0.5256 * d)) * (Real.exp (-0.5256 * u₁) * Real.exp (-0.5256 * d)) := by gcongr
    _ = u₁ ^ 3 * Real.exp (-0.5256 * u₁) * (Real.exp (0.5256 * d) * Real.exp (-0.5256 * d)) := by ring
    _ = u₁ ^ 3 * Real.exp (-0.5256 * u₁) := by rw [← Real.exp_add]; simp

private lemma fks_bound_lt_epsilon0 {x : ℝ} (hx : Real.exp 576 ≤ x) :
    admissibleBound 121.0961 (3 / 2) 2 5.5666305 x < Schoenfeld1976.v1.epsilon0 x := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 576) hx
  have hlog : (576 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx
  set u := Real.sqrt (Real.log x)
  have hu24 : 24 ≤ u := by rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
  have hu_pos : 0 < u := by linarith
  have hu_sq : u ^ 2 = Real.log x := Real.sq_sqrt (by linarith)
  have hdiv_pos : 0 < Real.log x / 5.5666305 := by positivity
  have hsqrt_div : (Real.log x / 5.5666305) ^ ((1 : ℝ) / 2) = u / Real.sqrt 5.5666305 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by linarith)]
  have h32 : (Real.log x / 5.5666305) ^ ((3 : ℝ) / 2) = u ^ 3 / (5.5666305 * Real.sqrt 5.5666305) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hdiv_pos, Real.rpow_one, hsqrt_div, ← hu_sq]; ring
  have hsqrt_fks_lo : (2.359 : ℝ) < Real.sqrt 5.5666305 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_fks_hi : Real.sqrt 5.5666305 < (2.3596 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hcoeff_fks : 121.0961 / (5.5666305 * Real.sqrt 5.5666305) ≤ 9.222 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hexp_fks : -2 * (u / Real.sqrt 5.5666305) ≤ -0.8476 * u := by
    have h1 : (0.8476 : ℝ) ≤ 2 / Real.sqrt 5.5666305 := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
    have h2 := mul_le_mul_of_nonneg_right h1 hu_pos.le
    linarith [show 2 * (u / Real.sqrt 5.5666305) = (2 / Real.sqrt 5.5666305) * u by ring]
  have hfks_ub : admissibleBound 121.0961 (3 / 2) 2 5.5666305 x ≤ 9.222 * u ^ 3 * Real.exp (-0.8476 * u) := by
    unfold admissibleBound; rw [h32, hsqrt_div]
    have h1 : 121.0961 * (u ^ 3 / (5.5666305 * Real.sqrt 5.5666305)) ≤ 9.222 * u ^ 3 := by
      rw [show 121.0961 * (u ^ 3 / (5.5666305 * Real.sqrt 5.5666305)) =
          (121.0961 / (5.5666305 * Real.sqrt 5.5666305)) * u ^ 3 by ring]
      exact mul_le_mul_of_nonneg_right hcoeff_fks (by positivity)
    exact mul_le_mul h1 (Real.exp_le_exp.mpr hexp_fks) (Real.exp_pos _).le (by positivity)
  have hX_eq : Schoenfeld1976.v1.X x = u / Real.sqrt 9.645908801 := by unfold Schoenfeld1976.v1.X; rw [Real.sqrt_div (by linarith)]
  have hsqrt_sch_lo : (3.1057 : ℝ) < Real.sqrt 9.645908801 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_sch_hi : Real.sqrt 9.645908801 < (3.1058 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hX_ub : Schoenfeld1976.v1.X x ≤ 0.3220 * u := by rw [hX_eq, div_le_iff₀ (by positivity)]; nlinarith
  have hX_lb : 0.3219 * u ≤ Schoenfeld1976.v1.X x := by rw [hX_eq, le_div_iff₀ (by positivity)]; nlinarith
  have hsqrt_X_lb : 0.567 * Real.sqrt u ≤ Real.sqrt (Schoenfeld1976.v1.X x) := by
    have h1 : (0.567 : ℝ) ≤ Real.sqrt 0.3219 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    calc (0.567 : ℝ) * Real.sqrt u ≤ Real.sqrt 0.3219 * Real.sqrt u := by gcongr
      _ = Real.sqrt (0.3219 * u) := (Real.sqrt_mul (by norm_num) u).symm
      _ ≤ Real.sqrt (Schoenfeld1976.v1.X x) := Real.sqrt_le_sqrt hX_lb
  have hsqrt_u_ge : (4.8 : ℝ) ≤ Real.sqrt u := by rw [Real.le_sqrt (by norm_num) hu_pos.le]; linarith
  have heps_lb : (1.05 : ℝ) * Real.exp (-0.3220 * u) < Schoenfeld1976.v1.epsilon0 x := by
    unfold Schoenfeld1976.v1.epsilon0
    have hprod1 : (1.05 : ℝ) < (387 / 1000 : ℝ) * (0.567 * 4.8) := by norm_num
    have h1 : 0.567 * 4.8 ≤ Real.sqrt (Schoenfeld1976.v1.X x) := by nlinarith
    have hprod2 := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos sqrt_const_gt h1 (by norm_num) (by linarith)
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (lt_trans hprod1 hprod2)
      (Real.exp_le_exp.mpr (by linarith)) (by norm_num) (Real.exp_pos _)
  have h24 : 9.222 * ((24 : ℝ) ^ 3 * Real.exp (-0.5256 * 24)) < 1.05 := by
    have hexp12 : (200000 : ℝ) < Real.exp (0.5256 * 24) := by
      rw [show (0.5256 * 24 : ℝ) = (12 : ℕ) + 0.6144 by norm_num, Real.exp_add]
      have hmul := mul_le_mul (exp_nat_ge 12) (by linarith [Real.add_one_le_exp (0.6144 : ℝ)] : (1.6144 : ℝ) ≤ Real.exp 0.6144) (by norm_num) (Real.exp_pos _).le
      norm_num at hmul; linarith
    have hinv : Real.exp (-0.5256 * 24) < 1 / 200000 := by
      rw [show (-0.5256 * 24 : ℝ) = -(0.5256 * 24) by ring, Real.exp_neg, one_div]
      exact inv_strictAnti₀ (by norm_num) hexp12
    nlinarith
  have hu_bound : 9.222 * (u ^ 3 * Real.exp (-0.5256 * u)) < 1.05 := by
    have hle := tail_cube_exp_antitone (u₁ := 24) (u₂ := u) le_rfl hu24; nlinarith
  have hfinal : 9.222 * u ^ 3 * Real.exp (-0.8476 * u) < 1.05 * Real.exp (-0.3220 * u) := by
    rw [show Real.exp (-0.8476 * u) = Real.exp (-0.5256 * u) * Real.exp (-0.3220 * u) by rw [← Real.exp_add]; congr 1; ring]
    linarith [mul_lt_mul_of_pos_right hu_bound (Real.exp_pos (-0.3220 * u))]
  linarith

end Schoenfeld1976Theorem11Solution

/-! ### Section 4: The three challenge theorems -/

open Schoenfeld1976Theorem11Solution IEANTN Real

theorem Schoenfeld1976Theorem11.v1.challenge_psi_theorem_11
    (buthe_v1_theorem_2_psi : Buthe.v1.theorem_2_psi)
    (schoenfeld1976numerics_v1_psi_error_b23 : Schoenfeld1976Numerics.v1.psi_error_b23)
    (fks_v3_psi_classical_bound : FKS.v3.psi_classical_bound) :
    Schoenfeld1976Theorem11.v1.psi_theorem_11 := by
  intro hRH x hx17
  by_cases hx35 : x < 35
  · exact psi_abs_lt_of_17_35 hx17 hx35
  · push Not at hx35
    by_cases hx23 : x ≤ Real.exp 23
    · have hbuthe := buthe_v1_theorem_2_psi x (by linarith) (hx23.trans exp_23_le_1e19)
      rw [abs_sub_comm] at hbuthe
      exact lt_of_le_of_lt hbuthe (sqrt_mul_eps0_gt_094 hx35)
    · push Not at hx23
      by_cases hx576 : x ≤ Real.exp 576
      · have hsch := schoenfeld1976numerics_v1_psi_error_b23 hRH x hx23.le
        have heps : (0.00045 : ℝ) < Schoenfeld1976.v1.epsilon0 x :=
          lt_of_lt_of_le epsilon0_gt_at_exp576 (epsilon0_antitone hx17 hx576)
        have hx_pos : 0 < x := by linarith
        nlinarith
      · push Not at hx576
        have hx_pos : 0 < x := by linarith
        have hfks := fks_v3_psi_classical_bound x (by linarith)
        have hfks' : Eψ x ≤ admissibleBound 121.0961 (3 / 2) 2 5.5666305 x := by
          unfold admissibleBound at hfks ⊢
          have hnn : 0 ≤ (Real.log x / 5.5666305) ^ ((3 : ℝ) / 2) *
              Real.exp (-2 * (Real.log x / 5.5666305) ^ ((1 : ℝ) / 2)) := by
            have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
            positivity
          nlinarith
        have hlt := lt_of_le_of_lt hfks' (fks_bound_lt_epsilon0 hx576.le)
        unfold Eψ at hlt
        exact (div_lt_iff₀ hx_pos).mp hlt |> fun h => by linarith

theorem Schoenfeld1976Theorem11.v1.challenge_theta_theorem_11
    (buthe_v1_theorem_2_theta : Buthe.v1.theorem_2_theta)
    (buthe_v1_theorem_2_theta_lower : Buthe.v1.theorem_2_theta_lower)
    (schoenfeld1976numerics_v1_psi_error_b23 : Schoenfeld1976Numerics.v1.psi_error_b23)
    (bklnw_v2_corollary_5_1 : BKLNW.v2.corollary_5_1)
    (fks2_v1_corollary_14 : FKS2.v1.corollary_14) :
    Schoenfeld1976Theorem11.v1.theta_theorem_11 := by
  intro hRH x hx101
  by_cases hx1423 : x < 1423
  · have hup := buthe_v1_theorem_2_theta_lower x (by linarith) (by linarith [exp_23_le_1e19])
    have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    have hlo := theta_lower_101_1423 hx101 hx1423
    have heps_nn : 0 ≤ Schoenfeld1976.v1.epsilon0 x := by
      unfold Schoenfeld1976.v1.epsilon0; positivity
    rw [abs_lt]
    constructor <;> nlinarith
  · push Not at hx1423
    by_cases hx23 : x ≤ Real.exp 23
    · have hup := buthe_v1_theorem_2_theta x hx1423 (hx23.trans exp_23_le_1e19)
      have hlo := buthe_v1_theorem_2_theta_lower x (by linarith) (hx23.trans exp_23_le_1e19)
      have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
      have habs : |Chebyshev.theta x - x| ≤ 1.95 * Real.sqrt x := by
        rw [abs_le]
        constructor <;> linarith
      exact lt_of_le_of_lt habs (sqrt_mul_eps0_gt_195 hx1423)
    · push Not at hx23
      by_cases hx576 : x ≤ Real.exp 576
      · have hsch := schoenfeld1976numerics_v1_psi_error_b23 hRH x hx23.le
        have hdiff := psi_sub_theta_lt_of_exp23 hx23.le bklnw_v2_corollary_5_1
        have hth_le := Chebyshev.theta_le_psi x
        have heps : (0.00045 : ℝ) < Schoenfeld1976.v1.epsilon0 x :=
          lt_of_lt_of_le epsilon0_gt_at_exp576 (epsilon0_antitone (by linarith) hx576)
        have hx_pos : 0 < x := by linarith
        have htri : |Chebyshev.theta x - x| ≤
            |Chebyshev.psi x - x| + (Chebyshev.psi x - Chebyshev.theta x) := by
          have h1 := abs_sub_le (Chebyshev.theta x) (Chebyshev.psi x) x
          rw [abs_sub_comm (Chebyshev.theta x) (Chebyshev.psi x),
              abs_of_nonneg (sub_nonneg.mpr hth_le)] at h1
          linarith
        nlinarith
      · push Not at hx576
        have hx_pos : 0 < x := by linarith
        have hfks := fks2_v1_corollary_14 x (by linarith)
        have hlt := lt_of_le_of_lt hfks (fks_bound_lt_epsilon0 hx576.le)
        unfold Eθ at hlt
        exact (div_lt_iff₀ hx_pos).mp hlt |> fun h => by linarith

theorem Schoenfeld1976Theorem11.v1.challenge_psi_upper_theorem_11
    (buthe_v1_theorem_2_psi : Buthe.v1.theorem_2_psi)
    (schoenfeld1976numerics_v1_psi_error_b23 : Schoenfeld1976Numerics.v1.psi_error_b23)
    (fks_v3_psi_classical_bound : FKS.v3.psi_classical_bound) :
    Schoenfeld1976Theorem11.v1.psi_upper_theorem_11 := by
  intro hRH x hx1
  refine ⟨by linarith [Chebyshev.theta_le_psi x], ?_⟩
  by_cases hx17 : 17 ≤ x
  · have h := Schoenfeld1976Theorem11.v1.challenge_psi_theorem_11
      buthe_v1_theorem_2_psi schoenfeld1976numerics_v1_psi_error_b23 fks_v3_psi_classical_bound
      hRH x hx17
    exact lt_of_le_of_lt (le_abs_self _) h
  · push Not at hx17
    have hpsi := psi_lt_self_of_lt_17 hx1 hx17
    have heps_nn : 0 ≤ Schoenfeld1976.v1.epsilon0 x := by
      unfold Schoenfeld1976.v1.epsilon0; positivity
    have hprod_nn : 0 ≤ x * Schoenfeld1976.v1.epsilon0 x := by positivity
    linarith
