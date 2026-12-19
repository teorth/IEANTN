/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenzhuo Zhao
-/
import Hiary.Basic
import Hiary.EulerMaclaurin6
import Hiary.GammaIntegral
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Explicit Riemann zeta bound on `3 ≤ t ≤ 115`

Proves `Hiary.zeta_bound_range1`:
`‖riemannZeta (1 / 2 + t * I)‖ ≤ 0.77 * t ^ (1 / 6) * Real.log t` for `3 ≤ t ≤ 115`.

Strategy:
1. Low `t ∈ [3, 11]`: order-6 Euler–Maclaurin (`zeta_em6_error_one`, `zeta_em6_error`) with
   `N = 1` on `[3, 3.7]`, `N = 2` + Pythagorean cancellation on `[3.7, 5.2]`, `N = 3` + cosine
   cancellation on `[5.2, 7.35]`, and `N = 3` triangle inequality on `[7.35, 11]`.
2. Medium `t ∈ [11, 115]`: Gaussian Maximum Modulus Principle on `(0, 1) × (2, 300)` using
   uniform order-6 Euler–Maclaurin right-edge bounds (`Re s = 1`), functional equation
   `norm_riemannZeta_pure_imag_le` on the left edge (`Re s = 0`), elementary horizontal edge
   bounds at `Im s ∈ {2, 300}`, and an analytic square-completion frontier bound.
-/

open Complex Real Filter
open scoped BigOperators Topology

namespace Hiary

/-! ### Elementary numeric and analytic helpers -/

private lemma norm_ofReal_add_mul_I (a b : ℝ) :
    ‖(a : ℂ) + (b : ℂ) * I‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [sq]

private lemma norm_ofReal_add_mul_I_le {a b A B C : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B)
    (hC : 0 ≤ C) (h : A ^ 2 + B ^ 2 ≤ C ^ 2) :
    ‖(a : ℂ) + (b : ℂ) * I‖ ≤ C := by
  rw [norm_ofReal_add_mul_I]
  refine (Real.sqrt_le_iff.2 ⟨hC, ?_⟩)
  have h1 : a ^ 2 ≤ A ^ 2 := sq_le_sq.2 (by rwa [abs_of_nonneg ((abs_nonneg a).trans ha)])
  have h2 : b ^ 2 ≤ B ^ 2 := sq_le_sq.2 (by rwa [abs_of_nonneg ((abs_nonneg b).trans hb)])
  linarith

private lemma norm_cubic_le {σ y M : ℝ} (hM : 0 ≤ M)
    (h : (σ ^ 2 + y ^ 2) * ((σ + 1) ^ 2 + y ^ 2) * ((σ + 2) ^ 2 + y ^ 2) ≤ M ^ 2) :
    ‖((σ : ℂ) + y * I) * (((σ : ℂ) + y * I) + 1) * (((σ : ℂ) + y * I) + 2)‖ ≤ M := by
  have h1 : (((σ : ℂ) + y * I) + 1) = ((σ + 1 : ℝ) : ℂ) + y * I := by push_cast; ring
  have h2 : (((σ : ℂ) + y * I) + 2) = ((σ + 2 : ℝ) : ℂ) + y * I := by push_cast; ring
  rw [norm_mul, norm_mul, h1, h2, norm_ofReal_add_mul_I, norm_ofReal_add_mul_I,
    norm_ofReal_add_mul_I, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_iff.2 ⟨hM, h⟩

private lemma norm_P6_le {σ y M : ℝ} (hM : 0 ≤ M)
    (h : (σ ^ 2 + y ^ 2) * ((σ + 1) ^ 2 + y ^ 2) * ((σ + 2) ^ 2 + y ^ 2) *
      ((σ + 3) ^ 2 + y ^ 2) * ((σ + 4) ^ 2 + y ^ 2) * ((σ + 5) ^ 2 + y ^ 2) ≤ M ^ 2) :
    ‖P6 ((σ : ℂ) + y * I)‖ ≤ M := by
  have hre : ∀ k : ℝ, ((σ : ℂ) + y * I) + (k : ℂ) = ((σ + k : ℝ) : ℂ) + y * I := fun k => by
    push_cast; ring
  unfold P6
  simp only [norm_mul]
  rw [show ((σ : ℂ) + y * I) + 1 = ((σ + 1 : ℝ) : ℂ) + y * I by simpa using hre 1,
    show ((σ : ℂ) + y * I) + 2 = ((σ + 2 : ℝ) : ℂ) + y * I by simpa using hre 2,
    show ((σ : ℂ) + y * I) + 3 = ((σ + 3 : ℝ) : ℂ) + y * I by simpa using hre 3,
    show ((σ : ℂ) + y * I) + 4 = ((σ + 4 : ℝ) : ℂ) + y * I by simpa using hre 4,
    show ((σ : ℂ) + y * I) + 5 = ((σ + 5 : ℝ) : ℂ) + y * I by simpa using hre 5]
  simp only [norm_ofReal_add_mul_I]
  repeat rw [← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_iff.2 ⟨hM, h⟩

private lemma exp_le_poly6 {s M : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h : 1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 + s ^ 5 / 120 + s ^ 6 / 600 ≤ M) :
    Real.exp s ≤ M := by
  have hb := Real.exp_bound (x := s) (by rwa [abs_of_nonneg hs0]) (n := 6) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 6, s ^ m / (m.factorial : ℝ) =
      1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 + s ^ 5 / 120 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum, abs_of_nonneg hs0] at hb
  have hle := (abs_sub_le_iff.1 hb).1
  have hcoeff : ((Nat.succ 6 : ℕ) : ℝ) * ((Nat.factorial 6 : ℕ) * (6 : ℕ) : ℝ)⁻¹ ≤
      (1 : ℝ) / 600 := by
    norm_num [Nat.factorial]
  have hterm : s ^ 6 * (((Nat.succ 6 : ℕ) : ℝ) * ((Nat.factorial 6 : ℕ) * (6 : ℕ) : ℝ)⁻¹) ≤
      s ^ 6 / 600 := by
    calc s ^ 6 * (((Nat.succ 6 : ℕ) : ℝ) * ((Nat.factorial 6 : ℕ) * (6 : ℕ) : ℝ)⁻¹)
        ≤ s ^ 6 * (1 / 600) := by gcongr
      _ = s ^ 6 / 600 := by ring
  linarith

private lemma exp_neg_le_poly5 {r M : ℝ} (hr0 : 0 ≤ r) (hM : 0 < M)
    (h : 1 ≤ M * (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120)) :
    Real.exp (-r) ≤ M := by
  have hs := Real.sum_le_exp_of_nonneg hr0 6
  have hsum : ∑ i ∈ Finset.range 6, r ^ i / (i.factorial : ℝ) =
      1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hs
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos r) hM]
  have hinv : M⁻¹ ≤ 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 := by
    rw [inv_eq_one_div, div_le_iff₀ hM]
    simpa [mul_comm] using h
  exact hinv.trans hs

private lemma log_ge_step {x r q : ℝ} (hr0 : 0 ≤ r) (hr8 : r ≤ 8) (_hq0 : 0 ≤ q)
    (hq : 1 + r / 8 + (r / 8) ^ 2 / 2 + (r / 8) ^ 3 / 6 + (r / 8) ^ 4 / 24 +
      (r / 8) ^ 5 / 120 + (r / 8) ^ 6 / 600 ≤ q)
    (hx : q ^ 8 ≤ x) : r ≤ Real.log x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by
    have h1 : 1 ≤ q := by
      have : (0 : ℝ) ≤ r / 8 := by linarith
      nlinarith [sq_nonneg (r / 8), pow_nonneg this 3, pow_nonneg this 4,
        pow_nonneg this 5, pow_nonneg this 6]
    positivity) hx
  rw [Real.le_log_iff_exp_le hx0]
  have hstep : Real.exp (r / 8) ≤ q := exp_le_poly6 (by linarith) (by linarith) hq
  calc Real.exp r = Real.exp ((8 : ℕ) * (r / 8)) := by congr 1; push_cast; ring
    _ = (Real.exp (r / 8)) ^ 8 := Real.exp_nat_mul (r / 8) 8
    _ ≤ q ^ 8 := pow_le_pow_left₀ (Real.exp_pos _).le hstep 8
    _ ≤ x := hx

private lemma log_le_step {x r q : ℝ} (hx : 0 < x) (hr0 : 0 ≤ r) (hq0 : 0 ≤ q)
    (hq : q ≤ 1 + r / 8 + (r / 8) ^ 2 / 2 + (r / 8) ^ 3 / 6 + (r / 8) ^ 4 / 24 +
      (r / 8) ^ 5 / 120)
    (hxq : x ≤ q ^ 8) : Real.log x ≤ r := by
  rw [Real.log_le_iff_le_exp hx]
  have hs := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ r / 8) 6
  have hsum : ∑ i ∈ Finset.range 6, (r / 8) ^ i / (i.factorial : ℝ) =
      1 + r / 8 + (r / 8) ^ 2 / 2 + (r / 8) ^ 3 / 6 + (r / 8) ^ 4 / 24 +
        (r / 8) ^ 5 / 120 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hs
  calc x ≤ q ^ 8 := hxq
    _ ≤ (Real.exp (r / 8)) ^ 8 := pow_le_pow_left₀ hq0 (hq.trans hs) 8
    _ = Real.exp ((8 : ℕ) * (r / 8)) := (Real.exp_nat_mul (r / 8) 8).symm
    _ = Real.exp r := by congr 1; push_cast; ring

private lemma log_neg_le_step {x r q : ℝ} (_hx : 0 < x) (hr0 : 0 ≤ r) (hr8 : r ≤ 8) (hq0 : 0 ≤ q)
    (hq : 1 + r / 8 + (r / 8) ^ 2 / 2 + (r / 8) ^ 3 / 6 + (r / 8) ^ 4 / 24 +
      (r / 8) ^ 5 / 120 + (r / 8) ^ 6 / 600 ≤ q)
    (hxq : q ^ 8 ≤ x⁻¹) : Real.log x ≤ -r := by
  have h := log_ge_step hr0 hr8 hq0 hq hxq
  rw [Real.log_inv] at h
  linarith

private lemma quasiconvex_log_add_inv_pow6 {a b δ C x : ℝ}
    (ha : 0 < a) (hδ : 0 ≤ δ) (_hC : 0 ≤ C) (hx : x ∈ Set.Icc a b) :
    Real.log (x + δ) + C / x ^ 6 ≤
      max (Real.log (a + δ) + C / a ^ 6) (Real.log (b + δ) + C / b ^ 6) := by
  let f : ℝ → ℝ := fun u => Real.log (u + δ) + C / u ^ 6
  have hderiv : ∀ u > 0, HasDerivAt f ((u + δ)⁻¹ - 6 * C / u ^ 7) u := fun u hu => by
    have h1 : HasDerivAt (fun v => Real.log (v + δ)) (u + δ)⁻¹ u := by
      have hne : u + δ ≠ 0 := by linarith
      simpa using ((hasDerivAt_id u).add_const δ).log hne
    have h2 : HasDerivAt (fun v : ℝ => C / v ^ 6) (-(6 * C / u ^ 7)) u := by
      have hd := (hasDerivAt_const u C).div (hasDerivAt_pow 6 u) (pow_ne_zero 6 hu.ne')
      have heq : (0 * u ^ 6 - C * ((6 : ℕ) * u ^ (6 - 1))) / (u ^ 6) ^ 2 =
          -(6 * C / u ^ 7) := by
        have hu0 : u ≠ 0 := hu.ne'
        push_cast; field_simp; ring
      rwa [heq] at hd
    have h12 : HasDerivAt f ((u + δ)⁻¹ + -(6 * C / u ^ 7)) u := h1.add h2
    rwa [← sub_eq_add_neg] at h12
  have hcont : ContinuousOn f (Set.Icc a b) := fun u hu =>
    (hderiv u (lt_of_lt_of_le ha hu.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hc_mem, hc_max⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ hcont
  by_cases hca : c = a
  · rw [hca] at hc_max; exact (hc_max hx).trans (le_max_left _ _)
  by_cases hcb : c = b
  · rw [hcb] at hc_max; exact (hc_max hx).trans (le_max_right _ _)
  exfalso
  have hca' : a < c := lt_of_le_of_ne hc_mem.1 (Ne.symm hca)
  have hcb' : c < b := lt_of_le_of_ne hc_mem.2 hcb
  have hc0 : 0 < c := ha.trans hca'
  have hloc : IsLocalMax f c := hc_max.isLocalMax (Icc_mem_nhds hca' hcb')
  have hzero : (c + δ)⁻¹ - 6 * C / c ^ 7 = 0 := hloc.hasDerivAt_eq_zero (hderiv c hc0)
  have h6C : 6 * C = c ^ 7 / (c + δ) := by
    have hc7 : c ^ 7 ≠ 0 := by positivity
    have hcd : c + δ ≠ 0 := by linarith
    field_simp at hzero ⊢
    linarith
  have hmono : StrictMonoOn f (Set.Icc c b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc c b)
      (hcont.mono (Set.Icc_subset_Icc hc_mem.1 le_rfl)) fun u hu => ?_
    rw [interior_Icc] at hu
    have hu0 : 0 < u := hc0.trans hu.1
    rw [(hderiv u hu0).deriv, h6C]
    have hnum : c ^ 7 * (u + δ) < u ^ 7 * (c + δ) := by
      have hc6 : c ^ 6 < u ^ 6 := pow_lt_pow_left₀ hu.1 hc0.le (by norm_num)
      have h1 : c ^ 7 * u < u ^ 7 * c := by nlinarith [mul_pos hc0 hu0]
      have h2 : c ^ 7 * δ ≤ u ^ 7 * δ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc0.le hu.1.le 7) hδ
      linarith
    have hden : 0 < (u + δ) * (c + δ) * u ^ 7 := by positivity
    have heq : (u + δ)⁻¹ - c ^ 7 / (c + δ) / u ^ 7 =
        (u ^ 7 * (c + δ) - c ^ 7 * (u + δ)) / ((u + δ) * (c + δ) * u ^ 7) := by
      field_simp
    rw [heq]
    exact div_pos (by linarith) hden
  have hlt : f c < f b := hmono ⟨le_rfl, hcb'.le⟩ ⟨hcb'.le, le_rfl⟩ hcb'
  exact not_lt_of_ge (hc_max ⟨hca'.le.trans hcb'.le, le_rfl⟩) hlt

/-! ### Section 1: Low-`t` Euler–Maclaurin bounds on `[3, 11]` -/

private lemma target_ge_of_bounds {t a r1 r2 C : ℝ} (ha : 1 ≤ a) (hat : a ≤ t)
    (hr1 : 0 ≤ r1) (hr1p : r1 ^ 6 ≤ a) (hr2 : 0 ≤ r2) (hr2p : r2 ≤ Real.log a)
    (hC : C ≤ 0.77 * r1 * r2) :
    C ≤ 0.77 * t ^ ((1 : ℝ) / 6) * Real.log t := by
  have ha0 : 0 < a := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le ha0 hat
  have hr1_le : r1 ≤ t ^ ((1 : ℝ) / 6) := by
    have h6 : r1 ≤ a ^ ((1 : ℝ) / 6) := by
      rw [← Real.rpow_natCast r1 6] at hr1p
      have h := Real.rpow_le_rpow (by positivity) hr1p (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rwa [← Real.rpow_mul hr1, show ((6 : ℕ) : ℝ) * (1 / 6) = 1 by norm_num,
        Real.rpow_one] at h
    exact h6.trans (Real.rpow_le_rpow ha0.le hat (by norm_num))
  have hr2_le : r2 ≤ Real.log t := hr2p.trans (Real.log_le_log ha0 hat)
  have hmul : r1 * r2 ≤ t ^ ((1 : ℝ) / 6) * Real.log t :=
    mul_le_mul hr1_le hr2_le hr2 (Real.rpow_nonneg ht0.le _)
  linarith

private lemma em6Factor_half_split (N : ℕ) (hN : 1 ≤ N) (t : ℝ) :
    em6Factor N (1 / 2 + t * I) =
      (((1 / 2 + 1 / (24 * (N : ℝ)) - (N : ℝ) / (2 * (t ^ 2 + 1 / 4)) : ℝ) : ℂ) +
        ((t / (12 * (N : ℝ)) - (N : ℝ) * t / (t ^ 2 + 1 / 4) : ℝ) : ℂ) * I) -
      (1 / 2 + t * I) * (1 / 2 + t * I + 1) * (1 / 2 + t * I + 2) /
        (720 * (N : ℂ) ^ 3) := by
  unfold em6Factor
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hdenR : (t ^ 2 + 1 / 4 : ℝ) ≠ 0 := by positivity
  have hden : ((t ^ 2 + 1 / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hdenR
  have hs1 : (1 / 2 : ℂ) + t * I - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hinv : (N : ℂ) / ((1 / 2 : ℂ) + t * I - 1) =
      ((-(N : ℝ) / (2 * (t ^ 2 + 1 / 4)) : ℝ) : ℂ) +
        ((-(N : ℝ) * t / (t ^ 2 + 1 / 4) : ℝ) : ℂ) * I := by
    rw [div_eq_iff hs1]
    apply Complex.ext
    · simp only [Complex.natCast_re, Complex.add_re, Complex.mul_re,
        Complex.sub_re, Complex.div_ofNat_re, Complex.one_re, Complex.ofReal_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.sub_im, Complex.mul_im,
        Complex.div_ofNat_im, Complex.one_im]
      field_simp [hdenR]; ring
    · simp only [Complex.natCast_im, Complex.add_im, Complex.mul_im,
        Complex.sub_im, Complex.div_ofNat_im, Complex.one_im, Complex.ofReal_im, Complex.I_im,
        Complex.I_re, Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.mul_re,
        Complex.div_ofNat_re, Complex.one_re]
      field_simp [hdenR]; ring
  rw [hinv]
  push_cast
  field_simp [hN0, hden]
  ring

private lemma em6Factor_half_norm_le {N : ℕ} (hN : 1 ≤ N) (hN3 : N ≤ 3)
    {a b t imM p1M cubM : ℝ} (ha : 3 ≤ a) (hat : a ≤ t) (htb : t ≤ b)
    (himA : -(a / (12 * (N : ℝ)) - (N : ℝ) * a / (a ^ 2 + 1 / 4)) ≤ imM)
    (himB : b / (12 * (N : ℝ)) - (N : ℝ) * b / (b ^ 2 + 1 / 4) ≤ imM)
    (hp10 : 0 ≤ p1M) (hp1 : (1 / 2 + 1 / (24 * (N : ℝ))) ^ 2 + imM ^ 2 ≤ p1M ^ 2)
    (hcub0 : 0 ≤ cubM)
    (hcub : ((1 / 2 : ℝ) ^ 2 + b ^ 2) * ((3 / 2 : ℝ) ^ 2 + b ^ 2) *
      ((5 / 2 : ℝ) ^ 2 + b ^ 2) ≤ cubM ^ 2) :
    ‖em6Factor N (1 / 2 + t * I)‖ ≤ p1M + cubM / (720 * (N : ℝ) ^ 3) := by
  rw [em6Factor_half_split N hN t]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hNle : (N : ℝ) ≤ 3 := by exact_mod_cast hN3
    have hre_nonneg : 0 ≤ 1 / 2 + 1 / (24 * (N : ℝ)) - (N : ℝ) / (2 * (t ^ 2 + 1 / 4)) := by
      have h1 : (N : ℝ) / (2 * (t ^ 2 + 1 / 4)) ≤ 3 / (2 * (9 + 1 / 4)) := by
        gcongr; nlinarith
      have h2 : (0 : ℝ) < 1 / (24 * (N : ℝ)) := by positivity
      linarith
    have hre_abs : |1 / 2 + 1 / (24 * (N : ℝ)) - (N : ℝ) / (2 * (t ^ 2 + 1 / 4))| ≤
        1 / 2 + 1 / (24 * (N : ℝ)) := by
      rw [abs_of_nonneg hre_nonneg]
      have : (0 : ℝ) ≤ (N : ℝ) / (2 * (t ^ 2 + 1 / 4)) := by positivity
      linarith
    have hmono : ∀ u v : ℝ, 1 ≤ u → u ≤ v →
        u / (12 * (N : ℝ)) - (N : ℝ) * u / (u ^ 2 + 1 / 4) ≤
          v / (12 * (N : ℝ)) - (N : ℝ) * v / (v ^ 2 + 1 / 4) := fun u v hu huv => by
      have h1 : u / (12 * (N : ℝ)) ≤ v / (12 * (N : ℝ)) := by gcongr
      have h2 : v / (v ^ 2 + 1 / 4) ≤ u / (u ^ 2 + 1 / 4) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have huv_pos : 0 ≤ u * v - 1 / 4 := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.2 huv) huv_pos]
      have h3 : (N : ℝ) * v / (v ^ 2 + 1 / 4) ≤ (N : ℝ) * u / (u ^ 2 + 1 / 4) := by
        simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left h2 hNpos.le
      linarith
    have him_lo := hmono a t (by linarith) hat
    have him_hi := hmono t b (by linarith) htb
    have him_abs : |t / (12 * (N : ℝ)) - (N : ℝ) * t / (t ^ 2 + 1 / 4)| ≤ imM :=
      abs_le.2 ⟨by linarith, by linarith⟩
    exact norm_ofReal_add_mul_I_le hre_abs him_abs hp10 hp1
  · have hden : ‖(720 : ℂ) * (N : ℂ) ^ 3‖ = 720 * (N : ℝ) ^ 3 := by
      rw [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_natCast]
    rw [norm_div, hden]
    have hcb : ‖((1 / 2 : ℝ) + t * I) * (((1 / 2 : ℝ) + t * I) + 1) *
        (((1 / 2 : ℝ) + t * I) + 2)‖ ≤ cubM := by
      refine norm_cubic_le hcub0 ?_
      have ht0 : 0 ≤ t := by linarith
      have ht2 : t ^ 2 ≤ b ^ 2 := sq_le_sq.2 (by
        rw [abs_of_nonneg ht0, abs_of_nonneg (by linarith)]; exact htb)
      have hprod : ((1 / 2 : ℝ) ^ 2 + t ^ 2) * ((1 / 2 + 1) ^ 2 + t ^ 2) *
          ((1 / 2 + 2) ^ 2 + t ^ 2) ≤ ((1 / 2 : ℝ) ^ 2 + b ^ 2) * ((3 / 2 : ℝ) ^ 2 + b ^ 2) *
          ((5 / 2 : ℝ) ^ 2 + b ^ 2) := by
        have h1 : (1 / 2 : ℝ) ^ 2 + t ^ 2 ≤ (1 / 2 : ℝ) ^ 2 + b ^ 2 := by linarith
        have h2 : (1 / 2 + 1 : ℝ) ^ 2 + t ^ 2 ≤ (3 / 2 : ℝ) ^ 2 + b ^ 2 := by norm_num; linarith
        have h3 : (1 / 2 + 2 : ℝ) ^ 2 + t ^ 2 ≤ (5 / 2 : ℝ) ^ 2 + b ^ 2 := by norm_num; linarith
        exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
          (by positivity) (by positivity)
      exact hprod.trans hcub
    simpa [one_div] using
      div_le_div_of_nonneg_right hcb (by positivity : (0 : ℝ) ≤ 720 * (N : ℝ) ^ 3)

private lemma half_P6_le {t b M : ℝ} (ht : 0 ≤ t) (htb : t ≤ b) (hM : 0 ≤ M)
    (h : ((1 / 2 : ℝ) ^ 2 + b ^ 2) * ((3 / 2 : ℝ) ^ 2 + b ^ 2) * ((5 / 2 : ℝ) ^ 2 + b ^ 2) *
      ((7 / 2 : ℝ) ^ 2 + b ^ 2) * ((9 / 2 : ℝ) ^ 2 + b ^ 2) * ((11 / 2 : ℝ) ^ 2 + b ^ 2) ≤
        M ^ 2) :
    ‖P6 (1 / 2 + t * I)‖ ≤ M := by
  have hb0 : 0 ≤ b := ht.trans htb
  have ht2 : t ^ 2 ≤ b ^ 2 := sq_le_sq.2 (by rw [abs_of_nonneg ht, abs_of_nonneg hb0]; exact htb)
  have hstep : ((1 / 2 : ℝ) ^ 2 + t ^ 2) * ((1 / 2 + 1) ^ 2 + t ^ 2) *
      ((1 / 2 + 2) ^ 2 + t ^ 2) * ((1 / 2 + 3) ^ 2 + t ^ 2) *
      ((1 / 2 + 4) ^ 2 + t ^ 2) * ((1 / 2 + 5) ^ 2 + t ^ 2) ≤
      ((1 / 2 : ℝ) ^ 2 + b ^ 2) * ((3 / 2 : ℝ) ^ 2 + b ^ 2) * ((5 / 2 : ℝ) ^ 2 + b ^ 2) *
      ((7 / 2 : ℝ) ^ 2 + b ^ 2) * ((9 / 2 : ℝ) ^ 2 + b ^ 2) * ((11 / 2 : ℝ) ^ 2 + b ^ 2) := by
    have m1 : ((1 / 2 : ℝ) ^ 2 + t ^ 2) * ((1 / 2 + 1) ^ 2 + t ^ 2) ≤
        ((1 / 2 : ℝ) ^ 2 + b ^ 2) * ((3 / 2 : ℝ) ^ 2 + b ^ 2) :=
      mul_le_mul (by linarith) (by norm_num; linarith) (by positivity) (by positivity)
    have m2 := mul_le_mul m1 (show (1 / 2 + 2 : ℝ) ^ 2 + t ^ 2 ≤ (5 / 2 : ℝ) ^ 2 + b ^ 2 by
      norm_num; linarith) (by positivity) (by positivity)
    have m3 := mul_le_mul m2 (show (1 / 2 + 3 : ℝ) ^ 2 + t ^ 2 ≤ (7 / 2 : ℝ) ^ 2 + b ^ 2 by
      norm_num; linarith) (by positivity) (by positivity)
    have m4 := mul_le_mul m3 (show (1 / 2 + 4 : ℝ) ^ 2 + t ^ 2 ≤ (9 / 2 : ℝ) ^ 2 + b ^ 2 by
      norm_num; linarith) (by positivity) (by positivity)
    exact mul_le_mul m4 (show (1 / 2 + 5 : ℝ) ^ 2 + t ^ 2 ≤ (11 / 2 : ℝ) ^ 2 + b ^ 2 by
      norm_num; linarith) (by positivity) (by positivity)
  simpa [one_div] using norm_P6_le (σ := 1 / 2) (y := t) hM (hstep.trans h)

private lemma norm_zeta_half_N1 {a b t imM p1M cubM p6M : ℝ}
    (ha : 3 ≤ a) (hat : a ≤ t) (htb : t ≤ b)
    (himA : -(a / 12 - a / (a ^ 2 + 1 / 4)) ≤ imM)
    (himB : b / 12 - b / (b ^ 2 + 1 / 4) ≤ imM)
    (hp10 : 0 ≤ p1M) (hp1 : (1 / 2 + 1 / 24 : ℝ) ^ 2 + imM ^ 2 ≤ p1M ^ 2)
    (hcub0 : 0 ≤ cubM)
    (hcub : ((1 / 2 : ℝ) ^ 2 + b ^ 2) * ((3 / 2 : ℝ) ^ 2 + b ^ 2) *
      ((5 / 2 : ℝ) ^ 2 + b ^ 2) ≤ cubM ^ 2)
    (hp60 : 0 ≤ p6M)
    (hp6 : ((1 / 2 : ℝ) ^ 2 + b ^ 2) * ((3 / 2 : ℝ) ^ 2 + b ^ 2) * ((5 / 2 : ℝ) ^ 2 + b ^ 2) *
      ((7 / 2 : ℝ) ^ 2 + b ^ 2) * ((9 / 2 : ℝ) ^ 2 + b ^ 2) * ((11 / 2 : ℝ) ^ 2 + b ^ 2) ≤
        p6M ^ 2) :
    ‖riemannZeta (1 / 2 + t * I)‖ ≤ p1M + cubM / 720 + p6M / 30240 * (13 / 11) := by
  have hs : (1 / 2 : ℂ) + t * I ∈ QP0 := by
    simp only [QP0, Set.mem_ofPred_eq, add_re, div_ofNat_re, one_re, mul_re, ofReal_re, I_re,
      ofReal_im, I_im, add_im, div_ofNat_im, one_im, mul_im]
    constructor <;> linarith
  have herr := zeta_em6_error_one hs
  have hre : ((1 / 2 : ℂ) + t * I).re = 1 / 2 := by simp
  rw [hre] at herr
  have hfac := em6Factor_half_norm_le (N := 1) le_rfl (by norm_num) ha hat htb
    (by simpa using himA) (by simpa using himB) hp10 (by simpa using hp1) hcub0 hcub
  have hp6' := half_P6_le (by linarith) htb hp60 hp6
  have htri : ‖riemannZeta (1 / 2 + t * I)‖ ≤ ‖em6Factor 1 (1 / 2 + t * I)‖ +
      ‖riemannZeta (1 / 2 + t * I) - em6Factor 1 (1 / 2 + t * I)‖ := by
    have := norm_add_le (em6Factor 1 (1 / 2 + t * I))
      (riemannZeta (1 / 2 + t * I) - em6Factor 1 (1 / 2 + t * I))
    simpa [add_sub_cancel] using this
  have h13 : (1 : ℝ) + 1 / (1 / 2 + 5) = 13 / 11 := by norm_num
  rw [h13] at herr
  have hfac' : ‖em6Factor 1 (1 / 2 + t * I)‖ ≤ p1M + cubM / 720 := by simpa using hfac
  nlinarith

private lemma norm_one_add_le_of_re_nonpos {z : ℂ} (hz : z.re ≤ 0) :
    ‖1 + z‖ ≤ Real.sqrt (1 + ‖z‖ ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  refine Real.sqrt_le_sqrt ?_
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hnorm]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
  nlinarith

private lemma cpow_two_half_eq (t : ℝ) :
    (2 : ℂ) ^ (-((1 / 2 : ℂ) + t * I)) =
      ((Real.cos (t * Real.log 2) / Real.sqrt 2 : ℝ) : ℂ) +
        ((-Real.sin (t * Real.log 2) / Real.sqrt 2 : ℝ) : ℂ) * I := by
  have hc := cexp_neg_mul_log_half_eq_cpow (n := 2) (by norm_num) t
  simp only [Nat.cast_ofNat] at hc
  rw [← hc]
  have harg : (2 : ℂ) * π * I * (-(t / (2 * π)) * Real.log 2) =
      ((-(t * Real.log 2) : ℝ) : ℂ) * I := by
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast; field_simp
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
    Real.sin_neg]
  push_cast
  ring

private lemma re_two_mul_em6Factor_nonpos {t : ℝ} (ht1 : 3.7 ≤ t) (ht2 : t ≤ 5.2) :
    ((2 : ℂ) ^ (-((1 / 2 : ℂ) + t * I)) * em6Factor 2 (1 / 2 + t * I)).re ≤ 0 := by
  set x : ℝ := t * Real.log 2
  have hlog_lo : (0.693147 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_hi : Real.log 2 < (0.693148 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hpi_lo : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi_hi : π < (3.1416 : ℝ) := Real.pi_lt_d4
  have hx_lo : 3 * π / 4 ≤ x := by nlinarith
  have hx_hi : x ≤ π + 0.47 := by nlinarith
  have hcos : Real.cos x ≤ -0.7 := by
    have hc34 : Real.cos (3 * π / 4) = -Real.sqrt 2 / 2 := by
      rw [show (3 * π / 4 : ℝ) = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
      ring
    have hsq : (0.7 : ℝ) ≤ Real.sqrt 2 / 2 := by
      have : (1.4 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
      linarith
    rcases le_total x π with hxp | hpx
    · have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hxp hx_lo
      linarith
    · have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith)
        (show 3 * π / 4 ≤ 2 * π - x by linarith)
      rw [Real.cos_two_pi_sub] at h1
      linarith
  have hnsin : -Real.sin x ≤ 0.47 := by
    rcases le_total x π with hxp | hpx
    · have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hxp
      linarith
    · have hsub : -Real.sin x = Real.sin (x - π) := by
        rw [Real.sin_sub_pi]
      rw [hsub]
      exact (Real.sin_le (by linarith)).trans (by linarith)
  set w : ℂ := em6Factor 2 (1 / 2 + t * I)
  have hw_split := em6Factor_half_split 2 (by norm_num) t
  set p2 : ℂ := (1 / 2 + t * I) * (1 / 2 + t * I + 1) * (1 / 2 + t * I + 2) / (720 * (2 : ℂ) ^ 3)
  have hp2 : ‖p2‖ ≤ 0.03 := by
    dsimp [p2]
    have hden : ‖(720 : ℂ) * (2 : ℂ) ^ 3‖ = 720 * 2 ^ 3 := by
      rw [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_ofNat]
    rw [norm_div, hden]
    have hcb : ‖((1 / 2 : ℝ) + t * I) * (((1 / 2 : ℝ) + t * I) + 1) *
        (((1 / 2 : ℝ) + t * I) + 2)‖ ≤ 172 := by
      refine norm_cubic_le (by norm_num) ?_
      have ht2' : t ^ 2 ≤ 5.2 ^ 2 := by nlinarith
      have h1 : (1 / 2 : ℝ) ^ 2 + t ^ 2 ≤ 27.3 := by nlinarith
      have h2 : (1 / 2 + 1 : ℝ) ^ 2 + t ^ 2 ≤ 29.3 := by nlinarith
      have h3 : (1 / 2 + 2 : ℝ) ^ 2 + t ^ 2 ≤ 33.3 := by nlinarith
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 2 + t ^ 2)
        (by positivity : (0 : ℝ) ≤ (1 / 2 + 1 : ℝ) ^ 2 + t ^ 2)]
    have hcb' : ‖(1 / 2 + t * I) * (1 / 2 + t * I + 1) * (1 / 2 + t * I + 2)‖ ≤ 172 := by
      simpa [one_div] using hcb
    calc ‖(1 / 2 + t * I) * (1 / 2 + t * I + 1) * (1 / 2 + t * I + 2)‖ / (720 * 2 ^ 3)
        ≤ 172 / (720 * 2 ^ 3) := by gcongr
      _ ≤ 0.03 := by norm_num
  have hp2_re : |p2.re| ≤ 0.03 := (Complex.abs_re_le_norm p2).trans hp2
  have hp2_im : |p2.im| ≤ 0.03 := (Complex.abs_im_le_norm p2).trans hp2
  have hw_split' : w = (((1 / 2 + 1 / 48 - 2 / (2 * (t ^ 2 + 1 / 4)) : ℝ) : ℂ) +
      ((t / 24 - 2 * t / (t ^ 2 + 1 / 4) : ℝ) : ℂ) * I) - p2 := by
    have h := hw_split
    simp only [Nat.cast_ofNat] at h
    rw [show w = em6Factor 2 (1 / 2 + t * I) from rfl, h]
    congr 1; congr 1
    · congr 1; ring
    · congr 2; ring
  have hw_re : 0.41 ≤ w.re := by
    have hre : w.re = (1 / 2 + 1 / 48 - 2 / (2 * (t ^ 2 + 1 / 4))) - p2.re := by
      rw [hw_split']
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hfrac : 2 / (2 * (t ^ 2 + 1 / 4)) ≤ 1 / 13.9 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith [(abs_le.1 hp2_re).2]
  have hw_im_eq : w.im = (t / 24 - 2 * t / (t ^ 2 + 1 / 4)) - p2.im := by
    rw [hw_split']
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hw_im_lo : -0.42 ≤ w.im := by
    have hfrac : 2 * t / (t ^ 2 + 1 / 4) ≤ 2 * 3.7 / (3.7 ^ 2 + 1 / 4) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith [(abs_le.1 hp2_im).2]
  have hw_im_hi : w.im ≤ 0 := by
    have hfrac : 2 * 5.2 / (5.2 ^ 2 + 1 / 4) ≤ 2 * t / (t ^ 2 + 1 / 4) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith [(abs_le.1 hp2_im).1]
  rw [cpow_two_half_eq]
  have hmul_re : ((((Real.cos x / Real.sqrt 2 : ℝ) : ℂ) +
      ((-Real.sin x / Real.sqrt 2 : ℝ) : ℂ) * I) * w).re =
      (Real.cos x * w.re + Real.sin x * w.im) / Real.sqrt 2 := by
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hmul_re]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (Real.sqrt_nonneg 2)
  have h1 : Real.cos x * w.re ≤ -0.7 * 0.41 := by nlinarith
  have h2 : Real.sin x * w.im ≤ 0.47 * 0.42 := by nlinarith
  linarith

private lemma norm_zeta_half_N2 {a b t imM p1M cubM p6M : ℝ}
    (ha : 3.7 ≤ a) (hat : a ≤ t) (htb : t ≤ b) (hb : b ≤ 5.2)
    (himA : -(a / 24 - 2 * a / (a ^ 2 + 1 / 4)) ≤ imM)
    (himB : b / 24 - 2 * b / (b ^ 2 + 1 / 4) ≤ imM)
    (hp10 : 0 ≤ p1M) (hp1 : (1 / 2 + 1 / 48 : ℝ) ^ 2 + imM ^ 2 ≤ p1M ^ 2)
    (hcub0 : 0 ≤ cubM)
    (hcub : ((1 / 2 : ℝ) ^ 2 + b ^ 2) * ((3 / 2 : ℝ) ^ 2 + b ^ 2) *
      ((5 / 2 : ℝ) ^ 2 + b ^ 2) ≤ cubM ^ 2)
    (hp60 : 0 ≤ p6M)
    (hp6 : ((1 / 2 : ℝ) ^ 2 + b ^ 2) * ((3 / 2 : ℝ) ^ 2 + b ^ 2) * ((5 / 2 : ℝ) ^ 2 + b ^ 2) *
      ((7 / 2 : ℝ) ^ 2 + b ^ 2) * ((9 / 2 : ℝ) ^ 2 + b ^ 2) * ((11 / 2 : ℝ) ^ 2 + b ^ 2) ≤
        p6M ^ 2) :
    ‖riemannZeta (1 / 2 + t * I)‖ ≤
      Real.sqrt (1 + (p1M + cubM / 5760) ^ 2 / 2) + p6M / 166320 := by
  have hs : (1 / 2 : ℂ) + t * I ∈ QP0 := by
    simp only [QP0, Set.mem_ofPred_eq, add_re, div_ofNat_re, one_re, mul_re, ofReal_re, I_re,
      ofReal_im, I_im, add_im, div_ofNat_im, one_im, mul_im]
    constructor <;> linarith
  have herr := zeta_em6_error hs (N := 2) le_rfl
  have hre : ((1 / 2 : ℂ) + t * I).re = 1 / 2 := by simp
  rw [hre] at herr
  have hmain : em6Main 2 (1 / 2 + t * I) =
      1 + (2 : ℂ) ^ (-((1 / 2 : ℂ) + t * I)) * em6Factor 2 (1 / 2 + t * I) := by
    simp [em6Main]
  have hpyth := norm_one_add_le_of_re_nonpos
    (re_two_mul_em6Factor_nonpos (t := t) (by linarith) (by linarith))
  have hnorm2 : ‖(2 : ℂ) ^ (-((1 / 2 : ℂ) + t * I))‖ = (Real.sqrt 2)⁻¹ := by
    have hc := cexp_neg_mul_log_half_eq_cpow (n := 2) (by norm_num) t
    simp only [Nat.cast_ofNat] at hc
    rw [← hc, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    have harg : (2 : ℂ) * π * I * (-(t / (2 * π)) * Real.log 2) =
        ((-(t * Real.log 2) : ℝ) : ℂ) * I := by
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      push_cast; field_simp
    rw [harg, Complex.norm_exp_ofReal_mul_I, one_div]
  have hfac := em6Factor_half_norm_le (N := 2) (by norm_num) (by norm_num)
    (by linarith) hat htb
    (by simpa [show (12 : ℝ) * 2 = 24 by norm_num] using himA)
    (by simpa [show (12 : ℝ) * 2 = 24 by norm_num] using himB)
    hp10 (by simpa [show (24 : ℝ) * 2 = 48 by norm_num] using hp1) hcub0 hcub
  have hz : ‖(2 : ℂ) ^ (-((1 / 2 : ℂ) + t * I)) * em6Factor 2 (1 / 2 + t * I)‖ ≤
      (p1M + cubM / 5760) / Real.sqrt 2 := by
    rw [norm_mul, hnorm2, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg 2)
    simpa [show (720 : ℝ) * (2 : ℝ) ^ 3 = 5760 by norm_num] using hfac
  have hz2 : ‖(2 : ℂ) ^ (-((1 / 2 : ℂ) + t * I)) * em6Factor 2 (1 / 2 + t * I)‖ ^ 2 ≤
      (p1M + cubM / 5760) ^ 2 / 2 := by
    calc ‖(2 : ℂ) ^ (-((1 / 2 : ℂ) + t * I)) * em6Factor 2 (1 / 2 + t * I)‖ ^ 2
        ≤ ((p1M + cubM / 5760) / Real.sqrt 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
      _ = (p1M + cubM / 5760) ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]
  have hp6' := half_P6_le (by linarith) htb hp60 hp6
  have htri : ‖riemannZeta (1 / 2 + t * I)‖ ≤
      ‖em6Main 2 (1 / 2 + t * I)‖ + ‖riemannZeta (1 / 2 + t * I) - em6Main 2 (1 / 2 + t * I)‖ := by
    have := norm_add_le (em6Main 2 (1 / 2 + t * I))
      (riemannZeta (1 / 2 + t * I) - em6Main 2 (1 / 2 + t * I))
    simpa [add_sub_cancel] using this
  have herr' : ‖riemannZeta (1 / 2 + t * I) - em6Main 2 (1 / 2 + t * I)‖ ≤ p6M / 166320 := by
    have h1 : (((2 - 1 : ℕ) : ℝ)) ^ (-((1 / 2 : ℝ) + 5)) = 1 := by norm_num
    rw [h1, mul_one] at herr
    have hden : (30240 : ℝ) * (1 / 2 + 5) = 166320 := by norm_num
    rw [hden] at herr
    exact herr.trans (div_le_div_of_nonneg_right hp6' (by norm_num))
  have hmain_le : ‖em6Main 2 (1 / 2 + t * I)‖ ≤
      Real.sqrt (1 + (p1M + cubM / 5760) ^ 2 / 2) := by
    rw [hmain]
    exact hpyth.trans (Real.sqrt_le_sqrt (by linarith))
  exact htri.trans (add_le_add hmain_le herr')

private lemma norm_one_add_two_half (t : ℝ) :
    ‖1 + (2 : ℂ) ^ (-((1 / 2 : ℂ) + t * I))‖ =
      Real.sqrt (3 / 2 + Real.sqrt 2 * Real.cos (t * Real.log 2)) := by
  rw [cpow_two_half_eq, Complex.norm_def, Complex.normSq_apply]
  congr 1
  simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.one_im, Complex.mul_im,
    mul_zero, sub_zero, mul_one, zero_add]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsc : Real.cos (t * Real.log 2) ^ 2 + Real.sin (t * Real.log 2) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hne]
  nlinarith [hs2, hsc]

private lemma norm_zeta_half_N3 {a b t mainM imM p1M cubM p6M : ℝ}
    (ha : 3 ≤ a) (hat : a ≤ t) (htb : t ≤ b)
    (hmain12 : ‖1 + (2 : ℂ) ^ (-((1 / 2 : ℂ) + t * I))‖ ≤ mainM)
    (himA : -(a / 36 - 3 * a / (a ^ 2 + 1 / 4)) ≤ imM)
    (himB : b / 36 - 3 * b / (b ^ 2 + 1 / 4) ≤ imM)
    (hp10 : 0 ≤ p1M) (hp1 : (1 / 2 + 1 / 72 : ℝ) ^ 2 + imM ^ 2 ≤ p1M ^ 2)
    (hcub0 : 0 ≤ cubM)
    (hcub : ((1 / 2 : ℝ) ^ 2 + b ^ 2) * ((3 / 2 : ℝ) ^ 2 + b ^ 2) *
      ((5 / 2 : ℝ) ^ 2 + b ^ 2) ≤ cubM ^ 2)
    (hp60 : 0 ≤ p6M)
    (hp6 : ((1 / 2 : ℝ) ^ 2 + b ^ 2) * ((3 / 2 : ℝ) ^ 2 + b ^ 2) * ((5 / 2 : ℝ) ^ 2 + b ^ 2) *
      ((7 / 2 : ℝ) ^ 2 + b ^ 2) * ((9 / 2 : ℝ) ^ 2 + b ^ 2) * ((11 / 2 : ℝ) ^ 2 + b ^ 2) ≤
        p6M ^ 2) :
    ‖riemannZeta (1 / 2 + t * I)‖ ≤
      mainM + (p1M + cubM / 19440) / Real.sqrt 3 + p6M / (166320 * 32 * Real.sqrt 2) := by
  have hs : (1 / 2 : ℂ) + t * I ∈ QP0 := by
    simp only [QP0, Set.mem_ofPred_eq, add_re, div_ofNat_re, one_re, mul_re, ofReal_re, I_re,
      ofReal_im, I_im, add_im, div_ofNat_im, one_im, mul_im]
    constructor <;> linarith
  have herr := zeta_em6_error hs (N := 3) (by norm_num)
  have hre : ((1 / 2 : ℂ) + t * I).re = 1 / 2 := by simp
  rw [hre] at herr
  have hmain : em6Main 3 (1 / 2 + t * I) =
      (1 + (2 : ℂ) ^ (-((1 / 2 : ℂ) + t * I))) +
        (3 : ℂ) ^ (-((1 / 2 : ℂ) + t * I)) * em6Factor 3 (1 / 2 + t * I) := by
    unfold em6Main
    have hico : Finset.Ico 1 3 = {1, 2} := by decide
    rw [hico, Finset.sum_pair (by norm_num)]
    simp
  have hnorm3 : ‖(3 : ℂ) ^ (-((1 / 2 : ℂ) + t * I))‖ = (Real.sqrt 3)⁻¹ := by
    have hc := cexp_neg_mul_log_half_eq_cpow (n := 3) (by norm_num) t
    simp only [Nat.cast_ofNat] at hc
    rw [← hc, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 3)]
    have harg : (2 : ℂ) * π * I * (-(t / (2 * π)) * Real.log 3) =
        ((-(t * Real.log 3) : ℝ) : ℂ) * I := by
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      push_cast; field_simp
    rw [harg, Complex.norm_exp_ofReal_mul_I, one_div]
  have hfac := em6Factor_half_norm_le (N := 3) (by norm_num) le_rfl ha hat htb
    (by simpa [show (12 : ℝ) * 3 = 36 by norm_num] using himA)
    (by simpa [show (12 : ℝ) * 3 = 36 by norm_num] using himB)
    hp10 (by simpa [show (24 : ℝ) * 3 = 72 by norm_num] using hp1) hcub0 hcub
  have hp6' := half_P6_le (by linarith) htb hp60 hp6
  have hpow2 : (2 : ℝ) ^ (-((1 / 2 : ℝ) + 5)) = (32 * Real.sqrt 2)⁻¹ := by
    rw [show -((1 / 2 : ℝ) + 5) = -((5 : ℕ) : ℝ) - (1 / 2 : ℝ) by norm_num,
      Real.rpow_sub (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_natCast,
      ← Real.sqrt_eq_rpow]
    norm_num; ring
  have herr' : ‖riemannZeta (1 / 2 + t * I) - em6Main 3 (1 / 2 + t * I)‖ ≤
      p6M / (166320 * 32 * Real.sqrt 2) := by
    have h2 : (((3 - 1 : ℕ) : ℝ)) ^ (-((1 / 2 : ℝ) + 5)) = (32 * Real.sqrt 2)⁻¹ := by
      simpa using hpow2
    rw [h2] at herr
    calc ‖riemannZeta (1 / 2 + t * I) - em6Main 3 (1 / 2 + t * I)‖
        ≤ ‖P6 (1 / 2 + t * I)‖ / (30240 * (1 / 2 + 5)) * (32 * Real.sqrt 2)⁻¹ := herr
      _ ≤ p6M / (30240 * (1 / 2 + 5)) * (32 * Real.sqrt 2)⁻¹ := by gcongr
      _ = p6M / (166320 * 32 * Real.sqrt 2) := by ring
  have htri : ‖riemannZeta (1 / 2 + t * I)‖ ≤
      ‖em6Main 3 (1 / 2 + t * I)‖ + ‖riemannZeta (1 / 2 + t * I) - em6Main 3 (1 / 2 + t * I)‖ := by
    have := norm_add_le (em6Main 3 (1 / 2 + t * I))
      (riemannZeta (1 / 2 + t * I) - em6Main 3 (1 / 2 + t * I))
    simpa [add_sub_cancel] using this
  have hmain_le : ‖em6Main 3 (1 / 2 + t * I)‖ ≤ mainM + (p1M + cubM / 19440) / Real.sqrt 3 := by
    rw [hmain]
    refine (norm_add_le _ _).trans (add_le_add hmain12 ?_)
    rw [norm_mul, hnorm3, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg 3)
    simpa [show (720 : ℝ) * (3 : ℝ) ^ 3 = 19440 by norm_num] using hfac
  exact htri.trans (add_le_add hmain_le herr')

private lemma zeta_bound_low {t : ℝ} (ht1 : 3 ≤ t) (ht2 : t ≤ 11) :
    ‖riemannZeta (1 / 2 + t * I)‖ ≤ 0.77 * t ^ ((1 : ℝ) / 6) * Real.log t := by
  have hs2_lo : (1.4142 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hs2_hi : Real.sqrt 2 ≤ (1.4143 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hs3_lo : (1.7320 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  by_cases h1 : t ≤ 3.4
  · have hb := norm_zeta_half_N1 (a := 3) (b := 3.4) (imM := 0.08) (p1M := 0.55)
      (cubM := 54) (p6M := 9600) le_rfl ht1 h1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact hb.trans (target_ge_of_bounds (a := 3) (r1 := 1.2) (r2 := 1.098)
      (by norm_num) ht1 (by norm_num) (by norm_num) (by norm_num)
      (log_ge_step (q := 1.1472) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)) (by norm_num))
  push Not at h1
  by_cases h2 : t ≤ 3.7
  · have hb := norm_zeta_half_N1 (a := 3.4) (b := 3.7) (imM := 0.045) (p1M := 0.544)
      (cubM := 67) (p6M := 13100) (by norm_num) h1.le h2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact hb.trans (target_ge_of_bounds (a := 3.4) (r1 := 1.226) (r2 := 1.223)
      (by norm_num) h1.le (by norm_num) (by norm_num) (by norm_num)
      (log_ge_step (q := 1.1652) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)) (by norm_num))
  push Not at h2
  by_cases h3 : t ≤ 4.2
  · have hb := norm_zeta_half_N2 (a := 3.7) (b := 4.2) (imM := 0.377) (p1M := 0.644)
      (cubM := 93) (p6M := 21500) le_rfl h2.le h3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsq : Real.sqrt (1 + (0.644 + 93 / 5760 : ℝ) ^ 2 / 2) ≤ 1.104 :=
      Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have hb' : ‖riemannZeta (1 / 2 + t * I)‖ ≤ 1.104 + 21500 / 166320 := by linarith
    exact hb'.trans (target_ge_of_bounds (a := 3.7) (r1 := 1.243)
      (r2 := 1.308) (by norm_num) h2.le (by norm_num) (by norm_num) (by norm_num)
      (log_ge_step (q := 1.17763) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)) (by norm_num))
  push Not at h3
  by_cases h4 : t ≤ 4.7
  · have hb := norm_zeta_half_N2 (a := 4.2) (b := 4.7) (imM := 0.295) (p1M := 0.600)
      (cubM := 125) (p6M := 34300) (by norm_num) h3.le h4 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hsq : Real.sqrt (1 + (0.600 + 125 / 5760 : ℝ) ^ 2 / 2) ≤ 1.093 :=
      Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have hb' : ‖riemannZeta (1 / 2 + t * I)‖ ≤ 1.093 + 34300 / 166320 := by linarith
    exact hb'.trans (target_ge_of_bounds (a := 4.2) (r1 := 1.270)
      (r2 := 1.435) (by norm_num) h3.le (by norm_num) (by norm_num) (by norm_num)
      (log_ge_step (q := 1.19647) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)) (by norm_num))
  push Not at h4
  by_cases h5 : t ≤ 5.2
  · have hb := norm_zeta_half_N2 (a := 4.7) (b := 5.2) (imM := 0.225) (p1M := 0.568)
      (cubM := 164) (p6M := 53300) (by norm_num) h4.le h5 le_rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hsq : Real.sqrt (1 + (0.568 + 164 / 5760 : ℝ) ^ 2 / 2) ≤ 1.086 :=
      Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have hb' : ‖riemannZeta (1 / 2 + t * I)‖ ≤ 1.086 + 53300 / 166320 := by linarith
    exact hb'.trans (target_ge_of_bounds (a := 4.7) (r1 := 1.294)
      (r2 := 1.547) (by norm_num) h4.le (by norm_num) (by norm_num) (by norm_num)
      (log_ge_step (q := 1.2134) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)) (by norm_num))
  push Not at h5
  by_cases h6 : t ≤ 6.75
  · have hcos : Real.cos (t * Real.log 2) ≤ 0 := by
      have hlo : (0.693147 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hhi : Real.log 2 < (0.693148 : ℝ) := by linarith [Real.log_two_lt_d9]
      have hpi_lo : (3.1415 : ℝ) < π := Real.pi_gt_d4
      have hpi_hi : π < (3.1416 : ℝ) := Real.pi_lt_d4
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
    have h12 : ‖1 + (2 : ℂ) ^ (-((1 / 2 : ℂ) + t * I))‖ ≤ 1.225 := by
      rw [norm_one_add_two_half]
      refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
      nlinarith [Real.sqrt_nonneg 2]
    have hb := norm_zeta_half_N3 (a := 5.2) (b := 6.75) (mainM := 1.225) (imM := 0.428)
      (p1M := 0.670) (cubM := 337) (p6M := 181000) (by norm_num) h5.le h6 h12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hd1 : (0.670 + 337 / 19440 : ℝ) / Real.sqrt 3 ≤ (0.670 + 337 / 19440) / 1.7320 := by
      gcongr
    have hd2 : (181000 : ℝ) / (166320 * 32 * Real.sqrt 2) ≤
        181000 / (166320 * 32 * 1.4142) := by gcongr
    have hb' : ‖riemannZeta (1 / 2 + t * I)‖ ≤
        1.225 + (0.670 + 337 / 19440) / 1.7320 + 181000 / (166320 * 32 * 1.4142) := by linarith
    exact hb'.trans (target_ge_of_bounds (a := 5.2) (r1 := 1.316)
      (r2 := 1.648) (by norm_num) h5.le (by norm_num) (by norm_num) (by norm_num)
      (log_ge_step (q := 1.2288) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)) (by norm_num))
  push Not at h6
  by_cases h7 : t ≤ 7.35
  · have hcos : Real.cos (t * Real.log 2) ≤ 1 / 2 := by
      have hlo : (0.693147 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hhi : Real.log 2 < (0.693148 : ℝ) := by linarith [Real.log_two_lt_d9]
      have hpi_lo : (3.1415 : ℝ) < π := Real.pi_gt_d4
      have hpi_hi : π < (3.1416 : ℝ) := Real.pi_lt_d4
      have h := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by nlinarith)
        (show π / 3 ≤ 2 * π - t * Real.log 2 by nlinarith)
      rw [Real.cos_two_pi_sub, Real.cos_pi_div_three] at h
      exact h
    have h12 : ‖1 + (2 : ℂ) ^ (-((1 / 2 : ℂ) + t * I))‖ ≤ 1.486 := by
      rw [norm_one_add_two_half]
      refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
      nlinarith [Real.sqrt_nonneg 2]
    have hb := norm_zeta_half_N3 (a := 6.75) (b := 7.35) (mainM := 1.486) (imM := 0.255)
      (p1M := 0.574) (cubM := 430) (p6M := 277000) (by norm_num) h6.le h7 h12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hd1 : (0.574 + 430 / 19440 : ℝ) / Real.sqrt 3 ≤ (0.574 + 430 / 19440) / 1.7320 := by
      gcongr
    have hd2 : (277000 : ℝ) / (166320 * 32 * Real.sqrt 2) ≤
        277000 / (166320 * 32 * 1.4142) := by gcongr
    have hb' : ‖riemannZeta (1 / 2 + t * I)‖ ≤
        1.486 + (0.574 + 430 / 19440) / 1.7320 + 277000 / (166320 * 32 * 1.4142) := by linarith
    exact hb'.trans (target_ge_of_bounds (a := 6.75) (r1 := 1.374)
      (r2 := 1.909) (by norm_num) h6.le (by norm_num) (by norm_num) (by norm_num)
      (log_ge_step (q := 1.26951) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)) (by norm_num))
  push Not at h7
  have h12_tri : ‖1 + (2 : ℂ) ^ (-((1 / 2 : ℂ) + t * I))‖ ≤ 1.7072 := by
    rw [norm_one_add_two_half]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    nlinarith [Real.cos_le_one (t * Real.log 2), Real.sqrt_nonneg 2]
  by_cases h8 : t ≤ 8.5
  · have hb := norm_zeta_half_N3 (a := 7.35) (b := 8.5) (mainM := 1.7072) (imM := 0.203)
      (p1M := 0.553) (cubM := 652) (p6M := 583000) (by norm_num) h7.le h8 h12_tri
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hd1 : (0.553 + 652 / 19440 : ℝ) / Real.sqrt 3 ≤ (0.553 + 652 / 19440) / 1.7320 := by
      gcongr
    have hd2 : (583000 : ℝ) / (166320 * 32 * Real.sqrt 2) ≤
        583000 / (166320 * 32 * 1.4142) := by gcongr
    have hb' : ‖riemannZeta (1 / 2 + t * I)‖ ≤
        1.7072 + (0.553 + 652 / 19440) / 1.7320 + 583000 / (166320 * 32 * 1.4142) := by linarith
    exact hb'.trans (target_ge_of_bounds (a := 7.35) (r1 := 1.394)
      (r2 := 1.994) (by norm_num) h7.le (by norm_num) (by norm_num) (by norm_num)
      (log_ge_step (q := 1.2831) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)) (by norm_num))
  push Not at h8
  by_cases h9 : t ≤ 9.8
  · have hb := norm_zeta_half_N3 (a := 8.5) (b := 9.8) (mainM := 1.7072) (imM := 0.116)
      (p1M := 0.528) (cubM := 985) (p6M := 1242000) (by norm_num) h8.le h9 h12_tri
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hd1 : (0.528 + 985 / 19440 : ℝ) / Real.sqrt 3 ≤ (0.528 + 985 / 19440) / 1.7320 := by
      gcongr
    have hd2 : (1242000 : ℝ) / (166320 * 32 * Real.sqrt 2) ≤
        1242000 / (166320 * 32 * 1.4142) := by gcongr
    have hb' : ‖riemannZeta (1 / 2 + t * I)‖ ≤
        1.7072 + (0.528 + 985 / 19440) / 1.7320 + 1242000 / (166320 * 32 * 1.4142) := by linarith
    exact hb'.trans (target_ge_of_bounds (a := 8.5) (r1 := 1.428)
      (r2 := 2.140) (by norm_num) h8.le (by norm_num) (by norm_num) (by norm_num)
      (log_ge_step (q := 1.3067) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)) (by norm_num))
  push Not at h9
  have hb := norm_zeta_half_N3 (a := 9.8) (b := 11) (mainM := 1.7072) (imM := 0.034)
    (p1M := 0.516) (cubM := 1380) (p6M := 2330000) (by norm_num) h9.le ht2 h12_tri
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hd1 : (0.516 + 1380 / 19440 : ℝ) / Real.sqrt 3 ≤ (0.516 + 1380 / 19440) / 1.7320 := by
    gcongr
  have hd2 : (2330000 : ℝ) / (166320 * 32 * Real.sqrt 2) ≤
      2330000 / (166320 * 32 * 1.4142) := by gcongr
  have hb' : ‖riemannZeta (1 / 2 + t * I)‖ ≤
      1.7072 + (0.516 + 1380 / 19440) / 1.7320 + 2330000 / (166320 * 32 * 1.4142) := by linarith
  exact hb'.trans (target_ge_of_bounds (a := 9.8) (r1 := 1.462)
    (r2 := 2.282) (by norm_num) h9.le (by norm_num) (by norm_num) (by norm_num)
    (log_ge_step (q := 1.3301) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) (by norm_num))

/-! ### Section 2: Boundary bounds on `(0, 1) × (2, 300)` -/

private lemma harmonic_le_from_five {N : ℕ} (hN : 5 ≤ N) :
    ∑ n ∈ Finset.Ico 1 N, ((n : ℝ)⁻¹) ≤
      25 / 12 - 1.50407 + Real.log ((N : ℝ) - 1 / 2) := by
  have hsplit : Finset.Ico 1 N = Finset.Ico 1 5 ∪ Finset.Icc 5 (N - 1) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Ico 1 5) (Finset.Icc 5 (N - 1)) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hhead : ∑ n ∈ Finset.Ico (1 : ℕ) 5, ((n : ℝ)⁻¹) = 25 / 12 := by
    have hico : Finset.Ico (1 : ℕ) 5 = {1, 2, 3, 4} := by decide
    rw [hico]; norm_num
  have htail : ∑ n ∈ Finset.Icc 5 (N - 1), ((n : ℝ)⁻¹) ≤
      Real.log ((N : ℝ) - 1 / 2) - Real.log (9 / 2) := by
    have hterm : ∀ k ∈ Finset.Icc 5 (N - 1),
        ((k : ℝ)⁻¹) ≤ Real.log ((k : ℝ) + 1 / 2) - Real.log ((k : ℝ) - 1 / 2) := fun k hk => by
      have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hk).1
      have hu0 : (0 : ℝ) ≤ 1 / (2 * (k : ℝ)) := by positivity
      have hu1 : 1 / (2 * (k : ℝ)) < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      have h := two_mul_le_log_div hu0 hu1
      have hdiv : (1 + 1 / (2 * (k : ℝ))) / (1 - 1 / (2 * (k : ℝ))) =
          ((k : ℝ) + 1 / 2) / ((k : ℝ) - 1 / 2) := by field_simp
      rw [hdiv, Real.log_div (by linarith) (by linarith)] at h
      have hmul : 2 * (1 / (2 * (k : ℝ))) = (k : ℝ)⁻¹ := by field_simp
      linarith
    refine (Finset.sum_le_sum hterm).trans ?_
    have htele := sum_Icc_sub_succ_nat (fun k : ℕ => -Real.log ((k : ℝ) - 1 / 2))
      (a := 5) (b := N - 1) (by omega)
    have hrew : ∑ k ∈ Finset.Icc 5 (N - 1),
        (Real.log ((k : ℝ) + 1 / 2) - Real.log ((k : ℝ) - 1 / 2)) =
        ∑ k ∈ Finset.Icc 5 (N - 1),
          (-Real.log ((k : ℝ) - 1 / 2) - (-Real.log (((k + 1 : ℕ) : ℝ) - 1 / 2))) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring_nf
    rw [hrew, htele]
    have hN1 : (((N - 1 + 1 : ℕ) : ℝ) - 1 / 2) = (N : ℝ) - 1 / 2 := by
      rw [Nat.sub_add_cancel (by omega)]
    rw [hN1]
    norm_num
  linarith [log_nine_div_two_gt]

private lemma zeta_one_em6_bound {N : ℕ} (hN : 2 ≤ N) {y : ℝ} (hy : 0 < y) :
    ‖riemannZeta (1 + y * I)‖ ≤
      (∑ n ∈ Finset.Ico 1 N, ((n : ℝ)⁻¹)) +
      (Real.sqrt ((1 / 2 + 1 / (12 * (N : ℝ))) ^ 2 + (y / (12 * (N : ℝ)) - (N : ℝ) / y) ^ 2) +
        ‖(1 + y * I) * (2 + y * I) * (3 + y * I)‖ / (720 * (N : ℝ) ^ 3)) / (N : ℝ) +
      ‖P6 (1 + y * I)‖ / (181440 * ((N - 1 : ℕ) : ℝ) ^ 6) := by
  have hs : (1 : ℂ) + y * I ∈ QP0 := by
    simp only [QP0, Set.mem_ofPred_eq, add_re, one_re, mul_re, ofReal_re, I_re, ofReal_im, I_im,
      add_im, one_im, mul_im]
    constructor <;> linarith
  have herr := zeta_em6_error hs hN
  have hre : ((1 : ℂ) + y * I).re = 1 := by simp
  rw [hre] at herr
  have htri : ‖riemannZeta (1 + y * I)‖ ≤
      ‖em6Main N (1 + y * I)‖ + ‖riemannZeta (1 + y * I) - em6Main N (1 + y * I)‖ := by
    have := norm_add_le (em6Main N (1 + y * I))
      (riemannZeta (1 + y * I) - em6Main N (1 + y * I))
    simpa [add_sub_cancel] using this
  have hcpow : ∀ k : ℕ, 1 ≤ k → ‖(k : ℂ) ^ (-((1 : ℂ) + y * I))‖ = (k : ℝ)⁻¹ := fun k hk => by
    rw [← cexp_neg_mul_log_eq_cpow (by omega) y, norm_div, Complex.norm_natCast]
    have harg : (2 : ℂ) * π * I * (-(y / (2 * π)) * Real.log k) =
        ((-(y * Real.log k) : ℝ) : ℂ) * I := by
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      push_cast; field_simp
    rw [harg, Complex.norm_exp_ofReal_mul_I, one_div]
  have hsum_le : ‖∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-((1 : ℂ) + y * I))‖ ≤
      ∑ n ∈ Finset.Ico 1 N, ((n : ℝ)⁻¹) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    rw [hcpow n (Finset.mem_Ico.1 hn).1]
  have hfac_split : em6Factor N (1 + y * I) =
      (((1 / 2 + 1 / (12 * (N : ℝ)) : ℝ) : ℂ) +
        ((y / (12 * (N : ℝ)) - (N : ℝ) / y : ℝ) : ℂ) * I) -
      (1 + y * I) * (2 + y * I) * (3 + y * I) / (720 * (N : ℂ) ^ 3) := by
    unfold em6Factor
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
    have hsub : (1 : ℂ) + y * I - 1 = y * I := by ring
    have h1 : (1 : ℂ) + y * I + 1 = 2 + y * I := by ring
    have h2 : (1 : ℂ) + y * I + 2 = 3 + y * I := by ring
    rw [hsub, h1, h2]
    have hdiv : (N : ℂ) / ((y : ℂ) * I) = -((N : ℂ) / (y : ℂ)) * I := by
      rw [div_eq_iff (mul_ne_zero hy0 Complex.I_ne_zero)]
      calc (N : ℂ) = -((N : ℂ) / (y : ℂ)) * (y : ℂ) * (I * I) := by
              rw [Complex.I_mul_I]; field_simp [hy0]
        _ = -((N : ℂ) / (y : ℂ)) * I * ((y : ℂ) * I) := by ring
    rw [hdiv]
    push_cast; field_simp [hN0, hy0]; ring
  have hfac_le : ‖em6Factor N (1 + y * I)‖ ≤
      Real.sqrt ((1 / 2 + 1 / (12 * (N : ℝ))) ^ 2 + (y / (12 * (N : ℝ)) - (N : ℝ) / y) ^ 2) +
      ‖(1 + y * I) * (2 + y * I) * (3 + y * I)‖ / (720 * (N : ℝ) ^ 3) := by
    rw [hfac_split]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_ofReal_add_mul_I]
    · have hden : ‖(720 : ℂ) * (N : ℂ) ^ 3‖ = 720 * (N : ℝ) ^ 3 := by
        rw [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_natCast]
      rw [norm_div, hden]
  have hmain_le : ‖em6Main N (1 + y * I)‖ ≤ (∑ n ∈ Finset.Ico 1 N, ((n : ℝ)⁻¹)) +
      (Real.sqrt ((1 / 2 + 1 / (12 * (N : ℝ))) ^ 2 + (y / (12 * (N : ℝ)) - (N : ℝ) / y) ^ 2) +
        ‖(1 + y * I) * (2 + y * I) * (3 + y * I)‖ / (720 * (N : ℝ) ^ 3)) / (N : ℝ) := by
    unfold em6Main
    refine (norm_add_le _ _).trans (add_le_add hsum_le ?_)
    rw [norm_mul, hcpow N (by omega), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hfac_le (by positivity)
  have herr' : ‖riemannZeta (1 + y * I) - em6Main N (1 + y * I)‖ ≤
      ‖P6 (1 + y * I)‖ / (181440 * ((N - 1 : ℕ) : ℝ) ^ 6) := by
    have hpow : (((N - 1 : ℕ) : ℝ)) ^ (-((1 : ℝ) + 5)) = (((N - 1 : ℕ) : ℝ) ^ 6)⁻¹ := by
      rw [show -((1 : ℝ) + 5) = -((6 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by positivity), Real.rpow_natCast]
    rw [hpow] at herr
    simpa [show (30240 : ℝ) * (1 + 5) = 181440 by norm_num, div_eq_mul_inv, mul_assoc,
      mul_comm, mul_left_comm] using herr
  exact htri.trans (add_le_add hmain_le herr')

private lemma zeta_one_fixedN_le {N : ℕ} (hN : 2 ≤ N) {a b y H imM p1M cubM p6M : ℝ}
    (ha : 0 < a) (hay : a ≤ y) (hyb : y ≤ b)
    (hH : ∑ n ∈ Finset.Ico 1 N, ((n : ℝ)⁻¹) = H)
    (himA : -(a / (12 * (N : ℝ)) - (N : ℝ) / a) ≤ imM)
    (himB : b / (12 * (N : ℝ)) - (N : ℝ) / b ≤ imM)
    (hp10 : 0 ≤ p1M) (hp1 : (1 / 2 + 1 / (12 * (N : ℝ))) ^ 2 + imM ^ 2 ≤ p1M ^ 2)
    (hcub0 : 0 ≤ cubM)
    (hcub : (1 + b ^ 2) * (4 + b ^ 2) * (9 + b ^ 2) ≤ cubM ^ 2)
    (hp60 : 0 ≤ p6M)
    (hp6 : (1 + b ^ 2) * (4 + b ^ 2) * (9 + b ^ 2) * (16 + b ^ 2) * (25 + b ^ 2) * (36 + b ^ 2) ≤
      p6M ^ 2) :
    ‖riemannZeta (1 + y * I)‖ ≤
      H + (p1M + cubM / (720 * (N : ℝ) ^ 3)) / (N : ℝ) +
        p6M / (181440 * ((N - 1 : ℕ) : ℝ) ^ 6) := by
  have hy0 : 0 < y := lt_of_lt_of_le ha hay
  have hbase := zeta_one_em6_bound hN hy0
  rw [hH] at hbase
  have hy2 : y ^ 2 ≤ b ^ 2 := by nlinarith
  have him_abs : |y / (12 * (N : ℝ)) - (N : ℝ) / y| ≤ imM := by
    have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
    have h1 : a / (12 * (N : ℝ)) ≤ y / (12 * (N : ℝ)) := by gcongr
    have h2 : y / (12 * (N : ℝ)) ≤ b / (12 * (N : ℝ)) := by gcongr
    have h3 : (N : ℝ) / y ≤ (N : ℝ) / a := by gcongr
    have h4 : (N : ℝ) / b ≤ (N : ℝ) / y := by gcongr
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hsq : Real.sqrt ((1 / 2 + 1 / (12 * (N : ℝ))) ^ 2 +
      (y / (12 * (N : ℝ)) - (N : ℝ) / y) ^ 2) ≤ p1M := by
    refine Real.sqrt_le_iff.2 ⟨hp10, ?_⟩
    have hsq2 : (y / (12 * (N : ℝ)) - (N : ℝ) / y) ^ 2 ≤ imM ^ 2 :=
      sq_le_sq.2 (by rwa [abs_of_nonneg ((abs_nonneg _).trans him_abs)])
    linarith
  have hcub' : ‖(1 + y * I) * (2 + y * I) * (3 + y * I)‖ ≤ cubM := by
    have h := norm_cubic_le (σ := 1) (y := y) hcub0 (by
      have m1 : (1 + y ^ 2) * (4 + y ^ 2) ≤ (1 + b ^ 2) * (4 + b ^ 2) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      have m2 := mul_le_mul m1 (show 9 + y ^ 2 ≤ 9 + b ^ 2 by linarith)
        (by positivity) (by positivity)
      norm_num; exact m2.trans hcub)
    simp only [Complex.ofReal_one] at h
    rwa [show (1 : ℂ) + y * I + 1 = 2 + y * I by ring,
      show (1 : ℂ) + y * I + 2 = 3 + y * I by ring] at h
  have hp6' : ‖P6 (1 + y * I)‖ ≤ p6M := by
    have m1 : (1 + y ^ 2) * (4 + y ^ 2) ≤ (1 + b ^ 2) * (4 + b ^ 2) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have m2 := mul_le_mul m1 (show 9 + y ^ 2 ≤ 9 + b ^ 2 by linarith)
      (by positivity) (by positivity)
    have m3 := mul_le_mul m2 (show 16 + y ^ 2 ≤ 16 + b ^ 2 by linarith)
      (by positivity) (by positivity)
    have m4 := mul_le_mul m3 (show 25 + y ^ 2 ≤ 25 + b ^ 2 by linarith)
      (by positivity) (by positivity)
    have m5 := mul_le_mul m4 (show 36 + y ^ 2 ≤ 36 + b ^ 2 by linarith)
      (by positivity) (by positivity)
    simpa using norm_P6_le (σ := 1) (y := y) hp60 (by norm_num; exact m5.trans hp6)
  refine hbase.trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · gcongr
  · gcongr

private lemma zeta_one_uniform_le {y y0 cP6 la lb imM facM p2M shift : ℝ}
    {Nmin : ℕ} (hy0 : 16.5 ≤ y0) (hy : y0 ≤ y)
    (hNmin : (Nmin : ℝ) ≤ 2 * y0 / 11 + 2) (hNmin5 : 5 ≤ Nmin)
    (hcP6 : (1 + 1 / (2 * y0 ^ 2)) * (1 + 4 / (2 * y0 ^ 2)) * (1 + 9 / (2 * y0 ^ 2)) *
      (1 + 16 / (2 * y0 ^ 2)) * (1 + 25 / (2 * y0 ^ 2)) * (1 + 36 / (2 * y0 ^ 2)) ≤ cP6)
    (hla : Real.log (2 / 11 + 1 / (2 * y0)) ≤ -la)
    (hlb : Real.log (2 / 11 + 1 / y0 + 1 / (2 * y0)) ≤ -lb)
    (him1 : 11 / 24 - 2 / 11 ≤ imM)
    (him2 : 2 / 11 + 2 / y0 - 1 / (12 * (2 / 11 + 2 / y0)) ≤ imM)
    (hfac0 : 0 ≤ facM)
    (hfac : ((1 / 2 + 1 / (12 * (Nmin : ℝ))) ^ 2 + imM ^ 2) ≤ (facM * (Nmin : ℝ)) ^ 2)
    (hp2 : (1 + 1 / (2 * y0 ^ 2)) * (1 + 4 / (2 * y0 ^ 2)) * (1 + 9 / (2 * y0 ^ 2)) *
      (11 / 2) ^ 3 / (720 * (Nmin : ℝ)) ≤ p2M)
    (htot1 : 25 / 12 - 1.50407 - la + (cP6 / 181440) / (2 / 11) ^ 6 + facM + p2M ≤ shift)
    (htot2 : 25 / 12 - 1.50407 - lb + (cP6 / 181440) / (2 / 11 + 1 / y0) ^ 6 +
      facM + p2M ≤ shift) :
    ‖riemannZeta (1 + y * I)‖ ≤ Real.log y + shift := by
  have hy_pos : 0 < y := by linarith
  have hy0_pos : 0 < y0 := by linarith
  set N : ℕ := Nat.floor (2 * y / 11) + 2
  have hfl_le : (Nat.floor (2 * y / 11) : ℝ) ≤ 2 * y / 11 := Nat.floor_le (by positivity)
  have hfl_gt : 2 * y / 11 < (Nat.floor (2 * y / 11) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hN_lo : 2 * y / 11 + 1 < (N : ℝ) := by
    simp only [N, Nat.cast_add, Nat.cast_ofNat]; linarith
  have hN_hi : (N : ℝ) ≤ 2 * y / 11 + 2 := by
    simp only [N, Nat.cast_add, Nat.cast_ofNat]; linarith
  have hN_ge_Nmin : (Nmin : ℝ) ≤ (N : ℝ) := by
    have hsub : Nmin - 2 ≤ Nat.floor (2 * y / 11) := Nat.le_floor (by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith only [hNmin, hy])
    have hnat : Nmin ≤ N := by dsimp [N]; omega
    exact_mod_cast hnat
  have hN5 : 5 ≤ N := by
    have : (5 : ℝ) ≤ (N : ℝ) := by
      have : (5 : ℝ) ≤ (Nmin : ℝ) := by exact_mod_cast hNmin5
      linarith only [this, hN_ge_Nmin]
    exact_mod_cast this
  have hbase := zeta_one_em6_bound (N := N) (by omega) hy_pos
  have hH := harmonic_le_from_five hN5
  -- Ratio x = (N - 1) / y ∈ [2/11, 2/11 + 1/y0]
  set x : ℝ := ((N - 1 : ℕ) : ℝ) / y
  have hNm1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hx_lo : 2 / 11 ≤ x := by
    dsimp [x]; rw [hNm1, le_div_iff₀ hy_pos]; linarith only [hN_lo]
  have hx_hi : x ≤ 2 / 11 + 1 / y0 := by
    dsimp [x]; rw [hNm1, div_le_iff₀ hy_pos]
    have h1 : 1 ≤ y / y0 := (one_le_div hy0_pos).2 hy
    have h2 : (2 / 11 + 1 / y0) * y = 2 * y / 11 + y / y0 := by ring
    linarith only [hN_hi, h1, h2]
  have hlogN : Real.log ((N : ℝ) - 1 / 2) ≤ Real.log y + Real.log (x + 1 / (2 * y0)) := by
    have hpos1 : 0 < x + 1 / (2 * y) := by positivity
    have heq : (N : ℝ) - 1 / 2 = y * (x + 1 / (2 * y)) := by
      dsimp [x]
      rw [hNm1, mul_add, mul_div_cancel₀ _ hy_pos.ne',
        show y * (1 / (2 * y)) = 1 / 2 by field_simp]
      ring
    rw [heq, Real.log_mul hy_pos.ne' hpos1.ne']
    have hle : x + 1 / (2 * y) ≤ x + 1 / (2 * y0) := by
      have : 1 / (2 * y) ≤ 1 / (2 * y0) := by gcongr
      linarith only [this]
    linarith only [Real.log_le_log hpos1 hle]
  -- Norm bounds for k + y*I
  have hnorm_k : ∀ k : ℝ, 0 ≤ k → Real.sqrt (k ^ 2 + y ^ 2) ≤ y * (1 + k ^ 2 / (2 * y0 ^ 2)) := by
    intro k _
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have hy2 : y0 ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hy0_pos.le hy 2
    have h1 : k ^ 2 / y ^ 2 ≤ k ^ 2 / y0 ^ 2 := by gcongr
    have h2 : k ^ 2 ≤ y ^ 2 * (k ^ 2 / y0 ^ 2) := by
      calc k ^ 2 = y ^ 2 * (k ^ 2 / y ^ 2) := by field_simp
        _ ≤ y ^ 2 * (k ^ 2 / y0 ^ 2) := by gcongr
    have hexp : (y * (1 + k ^ 2 / (2 * y0 ^ 2))) ^ 2 =
        y ^ 2 + y ^ 2 * (k ^ 2 / y0 ^ 2) + (y * (k ^ 2 / (2 * y0 ^ 2))) ^ 2 := by ring
    have hsq : 0 ≤ (y * (k ^ 2 / (2 * y0 ^ 2))) ^ 2 := sq_nonneg _
    linarith only [h2, hexp, hsq]
  -- Error term bound: ‖P6 (1 + y*I)‖ / (181440 * (N-1)^6) ≤ (cP6 / 181440) / x^6
  have hP6 : ‖P6 (1 + y * I)‖ ≤ y ^ 6 * cP6 := by
    unfold P6
    simp only [norm_mul]
    rw [show (1 : ℂ) + y * I = ((1 : ℝ) : ℂ) + y * I by simp,
      show ((1 : ℝ) : ℂ) + y * I + 1 = ((2 : ℝ) : ℂ) + y * I by push_cast; ring,
      show ((1 : ℝ) : ℂ) + y * I + 2 = ((3 : ℝ) : ℂ) + y * I by push_cast; ring,
      show ((1 : ℝ) : ℂ) + y * I + 3 = ((4 : ℝ) : ℂ) + y * I by push_cast; ring,
      show ((1 : ℝ) : ℂ) + y * I + 4 = ((5 : ℝ) : ℂ) + y * I by push_cast; ring,
      show ((1 : ℝ) : ℂ) + y * I + 5 = ((6 : ℝ) : ℂ) + y * I by push_cast; ring]
    simp only [norm_ofReal_add_mul_I]
    have n1 := hnorm_k 1 (by norm_num)
    have n2 := hnorm_k 2 (by norm_num)
    have n3 := hnorm_k 3 (by norm_num)
    have n4 := hnorm_k 4 (by norm_num)
    have n5 := hnorm_k 5 (by norm_num)
    have n6 := hnorm_k 6 (by norm_num)
    have m1 := mul_le_mul n1 n2 (Real.sqrt_nonneg _) (by positivity)
    have m2 := mul_le_mul m1 n3 (Real.sqrt_nonneg _) (by positivity)
    have m3 := mul_le_mul m2 n4 (Real.sqrt_nonneg _) (by positivity)
    have m4 := mul_le_mul m3 n5 (Real.sqrt_nonneg _) (by positivity)
    have m5 := mul_le_mul m4 n6 (Real.sqrt_nonneg _) (by positivity)
    calc Real.sqrt (1 ^ 2 + y ^ 2) * Real.sqrt (2 ^ 2 + y ^ 2) * Real.sqrt (3 ^ 2 + y ^ 2) *
          Real.sqrt (4 ^ 2 + y ^ 2) * Real.sqrt (5 ^ 2 + y ^ 2) * Real.sqrt (6 ^ 2 + y ^ 2)
        ≤ y * (1 + 1 ^ 2 / (2 * y0 ^ 2)) * (y * (1 + 2 ^ 2 / (2 * y0 ^ 2))) *
          (y * (1 + 3 ^ 2 / (2 * y0 ^ 2))) * (y * (1 + 4 ^ 2 / (2 * y0 ^ 2))) *
          (y * (1 + 5 ^ 2 / (2 * y0 ^ 2))) * (y * (1 + 6 ^ 2 / (2 * y0 ^ 2))) := m5
      _ = y ^ 6 * ((1 + 1 / (2 * y0 ^ 2)) * (1 + 4 / (2 * y0 ^ 2)) * (1 + 9 / (2 * y0 ^ 2)) *
          (1 + 16 / (2 * y0 ^ 2)) * (1 + 25 / (2 * y0 ^ 2)) * (1 + 36 / (2 * y0 ^ 2))) := by
          ring
      _ ≤ y ^ 6 * cP6 := by gcongr
  have herr_le : ‖P6 (1 + y * I)‖ / (181440 * ((N - 1 : ℕ) : ℝ) ^ 6) ≤
      (cP6 / 181440) / x ^ 6 := by
    have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx_lo
    have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by rw [hNm1]; linarith
    calc ‖P6 (1 + y * I)‖ / (181440 * ((N - 1 : ℕ) : ℝ) ^ 6)
        ≤ (y ^ 6 * cP6) / (181440 * ((N - 1 : ℕ) : ℝ) ^ 6) := by gcongr
      _ = (cP6 / 181440) / x ^ 6 := by dsimp [x]; field_simp
  -- Quasiconvex combination of log(x + 1/(2y0)) + (cP6/181440)/x^6
  have hcP6_pos : 0 ≤ cP6 / 181440 := by
    have : 0 < cP6 := lt_of_lt_of_le (by positivity) hcP6
    positivity
  have hqc := quasiconvex_log_add_inv_pow6 (a := 2 / 11) (b := 2 / 11 + 1 / y0)
    (δ := 1 / (2 * y0)) (C := cP6 / 181440) (by norm_num) (by positivity) hcP6_pos ⟨hx_lo, hx_hi⟩
  -- fac1 bound
  have hNy_lo : 2 / 11 ≤ (N : ℝ) / y := (le_div_iff₀ hy_pos).2 (by linarith only [hN_lo])
  have hNy_hi : (N : ℝ) / y ≤ 2 / 11 + 2 / y0 := by
    rw [div_le_iff₀ hy_pos]
    have h1 : 1 ≤ y / y0 := (one_le_div hy0_pos).2 hy
    have h2 : (2 / 11 + 2 / y0) * y = 2 * y / 11 + 2 * (y / y0) := by ring
    linarith only [hN_hi, h1, h2]
  have hyN_hi : y / (N : ℝ) ≤ 11 / 2 := (div_le_iff₀ (by positivity)).2 (by linarith only [hN_lo])
  have hyN_lo : 1 / (2 / 11 + 2 / y0) ≤ y / (N : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := (div_le_iff₀ hy_pos).1 hNy_hi
    linarith only [h1]
  have him_abs : |y / (12 * (N : ℝ)) - (N : ℝ) / y| ≤ imM := by
    have ha1 : y / (12 * (N : ℝ)) ≤ 11 / 24 := by
      have : y / (12 * (N : ℝ)) = (y / (N : ℝ)) / 12 := by ring
      linarith only [this, hyN_hi]
    have ha2 : 1 / (12 * (2 / 11 + 2 / y0)) ≤ y / (12 * (N : ℝ)) := by
      have h1 : y / (12 * (N : ℝ)) = (y / (N : ℝ)) / 12 := by ring
      have h2 : 1 / (12 * (2 / 11 + 2 / y0)) = (1 / (2 / 11 + 2 / y0)) / 12 := by
        rw [div_div, mul_comm (12 : ℝ)]
      linarith only [h1, h2, hyN_lo]
    exact abs_le.2 ⟨by linarith only [ha2, hNy_hi, him2], by linarith only [ha1, hNy_lo, him1]⟩
  have hfac1 : Real.sqrt ((1 / 2 + 1 / (12 * (N : ℝ))) ^ 2 +
      (y / (12 * (N : ℝ)) - (N : ℝ) / y) ^ 2) / (N : ℝ) ≤ facM := by
    rw [div_le_iff₀ (by positivity)]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have hre1 : 1 / 2 + 1 / (12 * (N : ℝ)) ≤ 1 / 2 + 1 / (12 * (Nmin : ℝ)) := by
      have : (0 : ℝ) < (Nmin : ℝ) := by exact_mod_cast (by omega : 0 < Nmin)
      gcongr
    have hsq1 : (1 / 2 + 1 / (12 * (N : ℝ))) ^ 2 ≤ (1 / 2 + 1 / (12 * (Nmin : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hre1 2
    have hsq2 : (y / (12 * (N : ℝ)) - (N : ℝ) / y) ^ 2 ≤ imM ^ 2 :=
      sq_le_sq.2 (by rwa [abs_of_nonneg ((abs_nonneg _).trans him_abs)])
    have hsq3 : (facM * (Nmin : ℝ)) ^ 2 ≤ (facM * (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hN_ge_Nmin hfac0) 2
    linarith only [hsq1, hsq2, hfac, hsq3]
  -- p2 bound
  have hp2_le : ‖(1 + y * I) * (2 + y * I) * (3 + y * I)‖ /
      (720 * (N : ℝ) ^ 3) / (N : ℝ) ≤ p2M := by
    have hcub : ‖(1 + y * I) * (2 + y * I) * (3 + y * I)‖ ≤
        y ^ 3 * ((1 + 1 / (2 * y0 ^ 2)) * (1 + 4 / (2 * y0 ^ 2)) * (1 + 9 / (2 * y0 ^ 2))) := by
      simp only [norm_mul]
      rw [show (1 : ℂ) + y * I = ((1 : ℝ) : ℂ) + y * I by simp,
        show (2 : ℂ) + y * I = ((2 : ℝ) : ℂ) + y * I by simp,
        show (3 : ℂ) + y * I = ((3 : ℝ) : ℂ) + y * I by simp]
      simp only [norm_ofReal_add_mul_I]
      have m1 := mul_le_mul (hnorm_k 1 (by norm_num)) (hnorm_k 2 (by norm_num))
        (Real.sqrt_nonneg _) (by positivity)
      have m2 := mul_le_mul m1 (hnorm_k 3 (by norm_num)) (Real.sqrt_nonneg _) (by positivity)
      calc Real.sqrt (1 ^ 2 + y ^ 2) * Real.sqrt (2 ^ 2 + y ^ 2) * Real.sqrt (3 ^ 2 + y ^ 2)
          ≤ y * (1 + 1 ^ 2 / (2 * y0 ^ 2)) * (y * (1 + 2 ^ 2 / (2 * y0 ^ 2))) *
            (y * (1 + 3 ^ 2 / (2 * y0 ^ 2))) := m2
        _ = y ^ 3 * ((1 + 1 / (2 * y0 ^ 2)) * (1 + 4 / (2 * y0 ^ 2)) *
            (1 + 9 / (2 * y0 ^ 2))) := by ring
    have hyN3 : (y / (N : ℝ)) ^ 3 ≤ (11 / 2) ^ 3 := pow_le_pow_left₀ (by positivity) hyN_hi 3
    have hNmin_pos : (0 : ℝ) < (Nmin : ℝ) := by exact_mod_cast (by omega : 0 < Nmin)
    calc ‖(1 + y * I) * (2 + y * I) * (3 + y * I)‖ / (720 * (N : ℝ) ^ 3) / (N : ℝ)
        ≤ (y ^ 3 * ((1 + 1 / (2 * y0 ^ 2)) * (1 + 4 / (2 * y0 ^ 2)) *
            (1 + 9 / (2 * y0 ^ 2)))) / (720 * (N : ℝ) ^ 3) / (N : ℝ) := by gcongr
      _ = ((1 + 1 / (2 * y0 ^ 2)) * (1 + 4 / (2 * y0 ^ 2)) * (1 + 9 / (2 * y0 ^ 2))) *
            (y / (N : ℝ)) ^ 3 / (720 * (N : ℝ)) := by field_simp
      _ ≤ ((1 + 1 / (2 * y0 ^ 2)) * (1 + 4 / (2 * y0 ^ 2)) * (1 + 9 / (2 * y0 ^ 2))) *
            (11 / 2) ^ 3 / (720 * (Nmin : ℝ)) := by gcongr
      _ ≤ p2M := hp2
  have hmax_le : max (Real.log (2 / 11 + 1 / (2 * y0)) + (cP6 / 181440) / (2 / 11) ^ 6)
      (Real.log (2 / 11 + 1 / y0 + 1 / (2 * y0)) + (cP6 / 181440) / (2 / 11 + 1 / y0) ^ 6) ≤
      shift - (25 / 12 - 1.50407 + facM + p2M) :=
    max_le (by linarith only [hla, htot1]) (by linarith only [hlb, htot2])
  have hadd_div : (Real.sqrt ((1 / 2 + 1 / (12 * (N : ℝ))) ^ 2 +
        (y / (12 * (N : ℝ)) - (N : ℝ) / y) ^ 2) +
      ‖(1 + y * I) * (2 + y * I) * (3 + y * I)‖ / (720 * (N : ℝ) ^ 3)) / (N : ℝ) =
      Real.sqrt ((1 / 2 + 1 / (12 * (N : ℝ))) ^ 2 + (y / (12 * (N : ℝ)) - (N : ℝ) / y) ^ 2) /
        (N : ℝ) +
      ‖(1 + y * I) * (2 + y * I) * (3 + y * I)‖ / (720 * (N : ℝ) ^ 3) / (N : ℝ) := by ring
  linarith only [hbase, hH, hlogN, herr_le, hqc, hfac1, hp2_le, hmax_le, hadd_div]

private lemma zeta_one_le_192 {y : ℝ} (hy1 : 2 ≤ y) (hy2 : y ≤ 10) :
    ‖riemannZeta (1 + y * I)‖ ≤ 1.92 := by
  by_cases h1 : y ≤ 4.6
  · have hb := zeta_one_fixedN_le (N := 2) le_rfl (a := 2) (b := 4.6) (H := 1) (imM := 0.92)
      (p1M := 1.07) (cubM := 130) (p6M := 41000) (by norm_num) hy1 h1 (by simp)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    exact hb.trans (by norm_num)
  push Not at h1
  have hb := zeta_one_fixedN_le (N := 3) (by norm_num) (a := 4.6) (b := 10) (H := 3 / 2)
    (imM := 0.53) (p1M := 0.75) (cubM := 1080) (p6M := 1510000) (by norm_num) h1.le hy2
    (by rw [show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by norm_num)]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact hb.trans (by norm_num)

private lemma zeta_one_ge10 {y : ℝ} (hy : 10 ≤ y) :
    ‖riemannZeta (1 + y * I)‖ ≤ Real.log y - 0.35 := by
  by_cases h1 : y ≤ 11
  · have hb := zeta_one_fixedN_le (N := 3) (by norm_num) (a := 10) (b := 11) (H := 3 / 2)
      (imM := 0.055) (p1M := 0.532) (cubM := 1420) (p6M := 2500000) (by norm_num) hy h1
      (by rw [show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by norm_num)]; norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hlog : (2.302 : ℝ) ≤ Real.log y :=
      (log_ge_step (q := 1.3335) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).trans (Real.log_le_log (by norm_num) hy)
    linarith
  push Not at h1
  by_cases h2 : y ≤ 13.5
  · have hb := zeta_one_fixedN_le (N := 4) (by norm_num) (a := 11) (b := 13.5) (H := 11 / 6)
      (imM := 0.14) (p1M := 0.54) (cubM := 2570) (p6M := 7660000) (by norm_num) h1.le h2
      (by rw [show Finset.Ico 1 4 = {1, 2, 3} by decide]; norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hlog : (2.397 : ℝ) ≤ Real.log y :=
      (log_ge_step (q := 1.3494) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).trans (Real.log_le_log (by norm_num) h1.le)
    linarith
  push Not at h2
  by_cases h3 : y ≤ 16.5
  · have hb := zeta_one_fixedN_le (N := 4) (by norm_num) (a := 13.5) (b := 16.5) (H := 11 / 6)
      (imM := 0.105) (p1M := 0.532) (cubM := 4620) (p6M := 23800000) (by norm_num) h2.le h3
      (by rw [show Finset.Ico 1 4 = {1, 2, 3} by decide]; norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hlog : (2.602 : ℝ) ≤ Real.log y :=
      (log_ge_step (q := 1.3844) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).trans (Real.log_le_log (by norm_num) h2.le)
    linarith
  push Not at h3
  have hb := zeta_one_uniform_le (y0 := 16.5) (Nmin := 5) (cP6 := 1.178) (la := 1.550)
    (lb := 1.299) (imM := 0.277) (facM := 0.118) (p2M := 0.048) (shift := -0.35)
    le_rfl h3.le (by norm_num) le_rfl (by norm_num)
    (log_neg_le_step (q := 1.2138) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (log_neg_le_step (q := 1.17631) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  linarith

private lemma zeta_one_ge25 {y : ℝ} (hy : 25 ≤ y) :
    ‖riemannZeta (1 + y * I)‖ ≤ Real.log y - 0.65 := by
  have hb := zeta_one_uniform_le (y0 := 25) (Nmin := 6) (cP6 := 1.075) (la := 1.600)
    (lb := 1.419) (imM := 0.277) (facM := 0.098) (p2M := 0.039) (shift := -0.65)
    (by norm_num) hy (by norm_num) (by norm_num) (by norm_num)
    (log_neg_le_step (q := 1.22141) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (log_neg_le_step (q := 1.1941) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  linarith

private lemma zeta_one_ge40 {y : ℝ} (hy : 40 ≤ y) :
    ‖riemannZeta (1 + y * I)‖ ≤ Real.log y - 0.77 := by
  have hb := zeta_one_uniform_le (y0 := 40) (Nmin := 9) (cP6 := 1.029) (la := 1.638)
    (lb := 1.517) (imM := 0.277) (facM := 0.065) (p2M := 0.026) (shift := -0.77)
    (by norm_num) hy (by norm_num) (by norm_num) (by norm_num)
    (log_neg_le_step (q := 1.22722) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (log_neg_le_step (q := 1.2088) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  linarith

private lemma zeta_one_ge70 {y : ℝ} (hy : 70 ≤ y) :
    ‖riemannZeta (1 + y * I)‖ ≤ Real.log y - 0.85 := by
  have hb := zeta_one_uniform_le (y0 := 70) (Nmin := 14) (cP6 := 1.010) (la := 1.666)
    (lb := 1.593) (imM := 0.277) (facM := 0.042) (p2M := 0.017) (shift := -0.85)
    (by norm_num) hy (by norm_num) (by norm_num) (by norm_num)
    (log_neg_le_step (q := 1.23153) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (log_neg_le_step (q := 1.22034) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  linarith

private lemma zeta_one_ge100 {y : ℝ} (hy : 100 ≤ y) :
    ‖riemannZeta (1 + y * I)‖ ≤ Real.log y - 0.89 := by
  have hb := zeta_one_uniform_le (y0 := 100) (Nmin := 20) (cP6 := 1.005) (la := 1.677)
    (lb := 1.625) (imM := 0.277) (facM := 0.029) (p2M := 0.012) (shift := -0.89)
    (by norm_num) hy (by norm_num) (by norm_num) (by norm_num)
    (log_neg_le_step (q := 1.2333) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (log_neg_le_step (q := 1.22523) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  linarith

private lemma norm_zeta_horizontal {N : ℕ} (hN : 2 ≤ N) {σ y cubM p6M : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hy : 0 < y)
    (hcub0 : 0 ≤ cubM)
    (hcub : (1 + y ^ 2) * (4 + y ^ 2) * (9 + y ^ 2) ≤ cubM ^ 2)
    (hp60 : 0 ≤ p6M)
    (hp6 : (1 + y ^ 2) * (4 + y ^ 2) * (9 + y ^ 2) * (16 + y ^ 2) * (25 + y ^ 2) * (36 + y ^ 2) ≤
      p6M ^ 2) :
    ‖riemannZeta ((σ : ℂ) + y * I)‖ ≤
      ((N - 1 : ℕ) : ℝ) + ((N : ℝ) / y + 1 / 2 + (1 + y) / (12 * (N : ℝ)) +
        cubM / (720 * (N : ℝ) ^ 3)) + p6M / (151200 * ((N - 1 : ℕ) : ℝ) ^ 5) := by
  set s : ℂ := (σ : ℂ) + y * I
  have hs : s ∈ QP0 := by
    simp only [QP0, Set.mem_ofPred_eq, s, add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im,
      add_im, mul_im]
    constructor <;> linarith
  have hre : s.re = σ := by simp [s]
  have herr := zeta_em6_error hs hN
  rw [hre] at herr
  have hcpow_le : ∀ k : ℕ, 1 ≤ k → ‖(k : ℂ) ^ (-s)‖ ≤ 1 := fun k hk => by
    dsimp [s]
    rw [← cexp_neg_mul_log_rpow_eq_cpow (by omega) σ y, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have harg : (2 : ℂ) * π * I * (-(y / (2 * π)) * Real.log k) =
        ((-(y * Real.log k) : ℝ) : ℂ) * I := by
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      push_cast; field_simp
    rw [harg, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact Real.rpow_le_one_of_one_le_of_nonpos hk1 (by linarith)
  have hsum_le : ‖∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s)‖ ≤ ((N - 1 : ℕ) : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Finset.Ico 1 N, ‖(n : ℂ) ^ (-s)‖
        ≤ ∑ _n ∈ Finset.Ico 1 N, (1 : ℝ) := Finset.sum_le_sum fun n hn =>
          hcpow_le n (Finset.mem_Ico.1 hn).1
      _ = ((N - 1 : ℕ) : ℝ) := by simp
  have hs1 : y ≤ ‖s - 1‖ := by
    have : y = |(s - 1).im| := by simp [s, abs_of_pos hy]
    rw [this]; exact Complex.abs_im_le_norm (s - 1)
  have hsn : ‖s‖ ≤ 1 + y := by
    rw [show s = (σ : ℂ) + y * I from rfl, norm_ofReal_add_mul_I]
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    nlinarith
  have hcub' : ‖s * (s + 1) * (s + 2)‖ ≤ cubM := by
    refine norm_cubic_le hcub0 ?_
    have hσ2 : σ ^ 2 ≤ 1 := by nlinarith
    have hσ12 : (σ + 1) ^ 2 ≤ 4 := by nlinarith
    have hσ22 : (σ + 2) ^ 2 ≤ 9 := by nlinarith
    have m1 : (σ ^ 2 + y ^ 2) * ((σ + 1) ^ 2 + y ^ 2) ≤ (1 + y ^ 2) * (4 + y ^ 2) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    exact (mul_le_mul m1 (show (σ + 2) ^ 2 + y ^ 2 ≤ 9 + y ^ 2 by linarith)
      (by positivity) (by positivity)).trans hcub
  have hp6' : ‖P6 s‖ ≤ p6M := by
    refine norm_P6_le hp60 ?_
    have m1 : (σ ^ 2 + y ^ 2) * ((σ + 1) ^ 2 + y ^ 2) ≤ (1 + y ^ 2) * (4 + y ^ 2) :=
      mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
    have m2 := mul_le_mul m1 (show (σ + 2) ^ 2 + y ^ 2 ≤ 9 + y ^ 2 by nlinarith)
      (by positivity) (by positivity)
    have m3 := mul_le_mul m2 (show (σ + 3) ^ 2 + y ^ 2 ≤ 16 + y ^ 2 by nlinarith)
      (by positivity) (by positivity)
    have m4 := mul_le_mul m3 (show (σ + 4) ^ 2 + y ^ 2 ≤ 25 + y ^ 2 by nlinarith)
      (by positivity) (by positivity)
    exact (mul_le_mul m4 (show (σ + 5) ^ 2 + y ^ 2 ≤ 36 + y ^ 2 by nlinarith)
      (by positivity) (by positivity)).trans hp6
  have hfac_le : ‖em6Factor N s‖ ≤ (N : ℝ) / y + 1 / 2 + (1 + y) / (12 * (N : ℝ)) +
      cubM / (720 * (N : ℝ) ^ 3) := by
    unfold em6Factor
    have t1 : ‖(N : ℂ) / (s - 1)‖ ≤ (N : ℝ) / y := by
      rw [norm_div, Complex.norm_natCast]; exact div_le_div_of_nonneg_left (by positivity) hy hs1
    have t2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have t3 : ‖s / (12 * (N : ℂ))‖ ≤ (1 + y) / (12 * (N : ℝ)) := by
      rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]; gcongr
    have t4 : ‖s * (s + 1) * (s + 2) / (720 * (N : ℂ) ^ 3)‖ ≤ cubM / (720 * (N : ℝ) ^ 3) := by
      have hden : ‖(720 : ℂ) * (N : ℂ) ^ 3‖ = 720 * (N : ℝ) ^ 3 := by
        rw [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_natCast]
      rw [norm_div, hden]; gcongr
    refine ((norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans ?_
    linarith
  have herr' : ‖riemannZeta s - em6Main N s‖ ≤ p6M / (151200 * ((N - 1 : ℕ) : ℝ) ^ 5) := by
    have hNm1_ge1 : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - 1)
    have hpow : (((N - 1 : ℕ) : ℝ)) ^ (-(σ + 5)) ≤ (((N - 1 : ℕ) : ℝ) ^ 5)⁻¹ := by
      calc (((N - 1 : ℕ) : ℝ)) ^ (-(σ + 5))
          ≤ (((N - 1 : ℕ) : ℝ)) ^ (-((5 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hNm1_ge1 (by push_cast; linarith)
        _ = (((N - 1 : ℕ) : ℝ) ^ 5)⁻¹ := by
            rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    have hden : (151200 : ℝ) ≤ 30240 * (σ + 5) := by linarith
    calc ‖riemannZeta s - em6Main N s‖
        ≤ ‖P6 s‖ / (30240 * (σ + 5)) * (((N - 1 : ℕ) : ℝ) ^ 5)⁻¹ := by
          exact herr.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
      _ ≤ p6M / 151200 * (((N - 1 : ℕ) : ℝ) ^ 5)⁻¹ := by
          gcongr
      _ = p6M / (151200 * ((N - 1 : ℕ) : ℝ) ^ 5) := by ring
  have htri : ‖riemannZeta s‖ ≤ ‖em6Main N s‖ + ‖riemannZeta s - em6Main N s‖ := by
    have := norm_add_le (em6Main N s) (riemannZeta s - em6Main N s)
    simpa [add_sub_cancel] using this
  have hmain : ‖em6Main N s‖ ≤ ((N - 1 : ℕ) : ℝ) + ((N : ℝ) / y + 1 / 2 +
      (1 + y) / (12 * (N : ℝ)) + cubM / (720 * (N : ℝ) ^ 3)) := by
    unfold em6Main
    refine (norm_add_le _ _).trans (add_le_add hsum_le ?_)
    rw [norm_mul]
    calc ‖(N : ℂ) ^ (-s)‖ * ‖em6Factor N s‖
        ≤ 1 * ‖em6Factor N s‖ := mul_le_mul_of_nonneg_right (hcpow_le N (by omega)) (norm_nonneg _)
      _ = ‖em6Factor N s‖ := one_mul _
      _ ≤ _ := hfac_le
  exact htri.trans (add_le_add hmain herr')

private lemma zeta_bottom_le {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    ‖riemannZeta ((σ : ℂ) + 2 * I)‖ ≤ 3 := by
  have hb := norm_zeta_horizontal (N := 2) le_rfl hσ0 hσ1 (y := 2) (cubM := 23)
    (p6M := 6200) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact hb.trans (by norm_num)

private lemma zeta_top_le {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    ‖riemannZeta ((σ : ℂ) + 300 * I)‖ ≤ 70 := by
  have hb := norm_zeta_horizontal (N := 60) (by norm_num) hσ0 hσ1 (y := 300) (cubM := 27010000)
    (p6M := 730000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact hb.trans (by norm_num)

/-! ### Section 3: Uniform Gaussian Maximum Modulus on `[11, 115]` -/

private lemma gaussian_max_modulus_bound {t c d ycut maxBl : ℝ}
    (ht1 : 11 ≤ t) (ht2 : t ≤ 115) (hc : 0 < c) (_hyc1 : 2 ≤ ycut) (hyc2 : ycut ≤ t)
    (hB_right : ∀ y ∈ Set.Icc ycut 300, ‖riemannZeta (1 + y * I)‖ ≤ Real.log y - d)
    (hB_left : ∀ y ∈ Set.Icc 2 ycut, ‖riemannZeta (1 + y * I)‖ ≤ maxBl)
    (hlog_pos : 0 < Real.log t - d)
    (hleft_dom : maxBl * Real.exp (-c * (t - ycut) ^ 2) ≤ Real.log t - d)
    (hbot_dom : 3 * Real.exp (-c * (t - 2) ^ 2) ≤ Real.log t - d)
    (htop_dom : 70 * Real.exp (-c * (300 - t) ^ 2) ≤ Real.log t - d) :
    ‖riemannZeta (1 / 2 + t * I)‖ ≤
      (t / (2 * π)) ^ ((1 : ℝ) / 4) *
        Real.exp (c / 4 + (1 / (2 * t) + 1 / (t * (Real.log t - d))) ^ 2 / (4 * c)) *
        (Real.log t - d) := by
  have ht0 : 0 < t := by linarith
  have h2pi_lt : 2 * π < t := by linarith [Real.pi_lt_d4]
  have hrat_gt1 : 1 < t / (2 * π) := (one_lt_div (by positivity)).2 h2pi_lt
  have hrat_pos : 0 < t / (2 * π) := by positivity
  set L : ℝ := Real.log (t / (2 * π))
  set A : ℝ := 1 / (2 * t) + 1 / (t * (Real.log t - d))
  set M : ℝ := (t / (2 * π)) ^ ((1 : ℝ) / 4) * Real.exp (c / 4 + A ^ 2 / (4 * c)) *
      (Real.log t - d)
  set U : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ 2 < z.im ∧ z.im < 300}
  set R : Set ℂ := {z | 0 ≤ z.re ∧ z.re ≤ 1 ∧ 2 ≤ z.im ∧ z.im ≤ 300}
  have hU_open : IsOpen U := by
    have h : IsOpen (({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < 1}) ∩
        ({z : ℂ | 2 < z.im} ∩ {z : ℂ | z.im < 300})) :=
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))
    convert h using 1; ext z; simp [U, and_assoc]
  have hR_closed : IsClosed R := by
    have h : IsClosed (({z : ℂ | 0 ≤ z.re} ∩ {z : ℂ | z.re ≤ 1}) ∩
        ({z : ℂ | 2 ≤ z.im} ∩ {z : ℂ | z.im ≤ 300})) :=
      ((isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le Complex.continuous_re continuous_const)).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const))
    convert h using 1; ext z; simp [R, and_assoc]
  have hUR : U ⊆ R := fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩
  have hcl_sub : closure U ⊆ R := closure_minimal hUR hR_closed
  have hU_bdd : Bornology.IsBounded U := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 301)).subset fun z hz => ?_
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_def, Complex.normSq_apply]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    nlinarith only [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]
  set g : ℂ → ℂ := fun z =>
    Complex.exp ((z - 1 / 2) * ((L / 2 : ℝ) : ℂ) +
      (c : ℂ) * (z - (1 / 2 + t * I)) ^ 2) * riemannZeta z
  have hdiffR : ∀ z ∈ R, DifferentiableAt ℂ g z := fun z hz => by
    have hne1 : z ≠ 1 := by
      rintro rfl; simp only [R, Set.mem_ofPred_eq, one_im] at hz; linarith [hz.2.2.1]
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (w - 1 / 2) * ((L / 2 : ℝ) : ℂ) +
        (c : ℂ) * (w - (1 / 2 + t * I)) ^ 2) z :=
      ((differentiableAt_id.sub (differentiableAt_const _)).mul_const _).add
        (((differentiableAt_id.sub (differentiableAt_const _)).pow 2).const_mul _)
    exact h1.cexp.mul (differentiableAt_riemannZeta hne1)
  have hd : DiffContOnCl ℂ g U :=
    ⟨fun z hz => (hdiffR z (hUR hz)).differentiableWithinAt,
      fun z hz => (hdiffR z (hcl_sub hz)).continuousAt.continuousWithinAt⟩
  have hnorm_g : ∀ z : ℂ, ‖g z‖ =
      (t / (2 * π)) ^ ((z.re - 1 / 2) / 2) *
        Real.exp (c * (z.re - 1 / 2) ^ 2 - c * (z.im - t) ^ 2) * ‖riemannZeta z‖ := fun z => by
    dsimp [g]
    rw [norm_mul, Complex.norm_exp]
    have hre_arg : ((z - 1 / 2) * ((L / 2 : ℝ) : ℂ) +
        (c : ℂ) * (z - (1 / 2 + t * I)) ^ 2).re =
        L * ((z.re - 1 / 2) / 2) + (c * (z.re - 1 / 2) ^ 2 - c * (z.im - t) ^ 2) := by
      simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, sq, Complex.add_im,
        Complex.mul_im]
      ring
    rw [hre_arg, Real.exp_add, ← Real.rpow_def_of_pos hrat_pos]
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (A ^ 2 / (4 * c)) := Real.one_le_exp (by positivity)
  have hfr : ∀ z ∈ frontier U, ‖g z‖ ≤ M := fun z hz => by
    have hzR : z ∈ R := hcl_sub hz.1
    have hnotU : z ∉ U := by have h2 := hz.2; rwa [hU_open.interior_eq] at h2
    have hre_sq : c * (z.re - 1 / 2) ^ 2 ≤ c / 4 := by
      have hsq : (z.re - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith only [hzR.1, hzR.2.1]
      nlinarith only [hc, hsq]
    have hpow_le : (t / (2 * π)) ^ ((z.re - 1 / 2) / 2) ≤ (t / (2 * π)) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hrat_gt1.le (by linarith only [hzR.2.1])
    have hedge : z.re = 0 ∨ z.re = 1 ∨ z.im = 2 ∨ z.im = 300 := by
      by_contra h
      push Not at h
      exact hnotU ⟨lt_of_le_of_ne hzR.1 (Ne.symm h.1), lt_of_le_of_ne hzR.2.1 h.2.1,
        lt_of_le_of_ne hzR.2.2.1 (Ne.symm h.2.2.1), lt_of_le_of_ne hzR.2.2.2 h.2.2.2⟩
    -- Helper for right/left vertical edge after reducing to y ∈ [2, 300]
    have hvert : ∀ y ∈ Set.Icc (2 : ℝ) 300,
        max 1 (Real.sqrt (y / t)) * Real.exp (-c * (y - t) ^ 2) *
          ‖riemannZeta (1 + y * I)‖ ≤
          Real.exp (A ^ 2 / (4 * c)) * (Real.log t - d) := fun y hy => by
      by_cases hyc : y ≤ ycut
      · have hsq : Real.sqrt (y / t) ≤ 1 := Real.sqrt_le_one.2 ((div_le_one ht0).2 (hyc.trans hyc2))
        have hmax : max 1 (Real.sqrt (y / t)) = 1 := max_eq_left hsq
        have hdist : (t - ycut) ^ 2 ≤ (y - t) ^ 2 := by nlinarith only [hyc, hyc2]
        have hexp : Real.exp (-c * (y - t) ^ 2) ≤ Real.exp (-c * (t - ycut) ^ 2) :=
          Real.exp_le_exp.2 (by nlinarith only [hc, hdist])
        have hB := hB_left y ⟨hy.1, hyc⟩
        calc max 1 (Real.sqrt (y / t)) * Real.exp (-c * (y - t) ^ 2) * ‖riemannZeta (1 + y * I)‖
            = ‖riemannZeta (1 + y * I)‖ * Real.exp (-c * (y - t) ^ 2) := by rw [hmax]; ring
          _ ≤ maxBl * Real.exp (-c * (t - ycut) ^ 2) :=
              mul_le_mul hB hexp (Real.exp_pos _).le ((norm_nonneg _).trans hB)
          _ ≤ 1 * (Real.log t - d) := by linarith only [hleft_dom]
          _ ≤ Real.exp (A ^ 2 / (4 * c)) * (Real.log t - d) := by gcongr
      push Not at hyc
      have hB := hB_right y ⟨hyc.le, hy.2⟩
      by_cases hyt : y ≤ t
      · have hsq : Real.sqrt (y / t) ≤ 1 := Real.sqrt_le_one.2 ((div_le_one ht0).2 hyt)
        have hmax : max 1 (Real.sqrt (y / t)) = 1 := max_eq_left hsq
        have hexp : Real.exp (-c * (y - t) ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith only [hc, sq_nonneg (y - t)])
        have hlog : Real.log y - d ≤ Real.log t - d := by
          linarith only [Real.log_le_log (by linarith only [hy.1]) hyt]
        calc max 1 (Real.sqrt (y / t)) * Real.exp (-c * (y - t) ^ 2) * ‖riemannZeta (1 + y * I)‖
            ≤ 1 * 1 * (Real.log t - d) := by
              rw [hmax, one_mul, one_mul]
              exact mul_le_mul hexp (hB.trans hlog) (norm_nonneg _) zero_le_one
          _ ≤ Real.exp (A ^ 2 / (4 * c)) * (Real.log t - d) := by
              nlinarith only [hexp_ge1, hlog_pos]
      push Not at hyt
      set u : ℝ := y - t
      have hu : 0 ≤ u := by linarith only [hyt]
      have hsq_ge1 : 1 ≤ Real.sqrt (y / t) := Real.one_le_sqrt.2 ((one_le_div ht0).2 hyt.le)
      have hmax : max 1 (Real.sqrt (y / t)) = Real.sqrt (y / t) := max_eq_right hsq_ge1
      have hsq_le : Real.sqrt (y / t) ≤ Real.exp (u / (2 * t)) := by
        have h1 : Real.sqrt (y / t) ≤ 1 + u / (2 * t) := by
          refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
          have hyt_eq : y / t = 1 + u / t := by
            dsimp [u]; rw [sub_div, div_self ht0.ne']; ring
          have hsq_eq : (1 + u / (2 * t)) ^ 2 = 1 + u / t + (u / (2 * t)) ^ 2 := by ring
          rw [hyt_eq, hsq_eq]
          linarith only [sq_nonneg (u / (2 * t))]
        exact h1.trans (by simpa [add_comm] using Real.add_one_le_exp (u / (2 * t)))
      have hlog_le : Real.log y - d ≤ (Real.log t - d) * Real.exp (u / (t * (Real.log t - d))) := by
        have hlin := log_le_linear_at (by linarith only [hy.1]) ht0
        have hlin' : Real.log y - d ≤ (Real.log t - d) + u / t := by
          have hsub : y / t - 1 = u / t := by dsimp [u]; rw [sub_div, div_self ht0.ne']
          linarith only [hlin, hsub]
        have hfac : (Real.log t - d) + u / t =
            (Real.log t - d) * (1 + u / (t * (Real.log t - d))) := by
          rw [mul_add, mul_one, ← mul_div_assoc, mul_comm (Real.log t - d) u,
            mul_div_mul_right u t hlog_pos.ne']
        rw [hfac] at hlin'
        exact hlin'.trans (mul_le_mul_of_nonneg_left
          (by simpa [add_comm] using Real.add_one_le_exp (u / (t * (Real.log t - d)))) hlog_pos.le)
      have hcomp : -c * u ^ 2 + A * u ≤ A ^ 2 / (4 * c) := by
        have hdiff : A ^ 2 / (4 * c) - (-c * u ^ 2 + A * u) = c * (u - A / (2 * c)) ^ 2 := by
          field_simp [hc.ne']; ring
        nlinarith only [hdiff, hc, sq_nonneg (u - A / (2 * c))]
      rw [hmax]
      calc Real.sqrt (y / t) * Real.exp (-c * u ^ 2) * ‖riemannZeta (1 + y * I)‖
          ≤ Real.exp (u / (2 * t)) * Real.exp (-c * u ^ 2) *
              ((Real.log t - d) * Real.exp (u / (t * (Real.log t - d)))) := by
            have h1 : Real.sqrt (y / t) * Real.exp (-c * u ^ 2) ≤
                Real.exp (u / (2 * t)) * Real.exp (-c * u ^ 2) :=
              mul_le_mul_of_nonneg_right hsq_le (Real.exp_pos _).le
            exact mul_le_mul h1 (hB.trans hlog_le) (norm_nonneg _) (by positivity)
        _ = (Real.exp (u / (2 * t)) * Real.exp (-c * u ^ 2) *
              Real.exp (u / (t * (Real.log t - d)))) * (Real.log t - d) := by ring
        _ = Real.exp (-c * u ^ 2 + A * u) * (Real.log t - d) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; dsimp [A]; ring
        _ ≤ Real.exp (A ^ 2 / (4 * c)) * (Real.log t - d) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hcomp) hlog_pos.le
    rcases hedge with hre0 | hre1 | him2 | him300
    · -- Left edge z.re = 0
      set y : ℝ := z.im
      have hz_eq : z = (y : ℂ) * I := by apply Complex.ext <;> simp [hre0, y]
      have hy_mem : y ∈ Set.Icc (2 : ℝ) 300 := ⟨hzR.2.2.1, hzR.2.2.2⟩
      have hfe := norm_riemannZeta_pure_imag_le (t := y) (by linarith only [hy_mem.1])
      rw [hnorm_g, hre0, show z.im = y from rfl, hz_eq]
      have hpow_comb : (t / (2 * π)) ^ (((0 : ℝ) - 1 / 2) / 2) * Real.sqrt (y / (2 * π)) =
          (t / (2 * π)) ^ ((1 : ℝ) / 4) * Real.sqrt (y / t) := by
        have hsqrt1 : Real.sqrt (y / (2 * π)) =
            (t / (2 * π)) ^ ((1 : ℝ) / 2) * Real.sqrt (y / t) := by
          rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul hrat_pos.le]
          congr 1; field_simp
        rw [hsqrt1, ← mul_assoc, ← Real.rpow_add hrat_pos]
        congr 2; norm_num
      have hexp_eq : Real.exp (c * ((0 : ℝ) - 1 / 2) ^ 2 - c * (y - t) ^ 2) =
          Real.exp (c / 4) * Real.exp (-c * (y - t) ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (t / (2 * π)) ^ (((0 : ℝ) - 1 / 2) / 2) *
              Real.exp (c * ((0 : ℝ) - 1 / 2) ^ 2 - c * (y - t) ^ 2) * ‖riemannZeta (y * I)‖
          ≤ (t / (2 * π)) ^ (((0 : ℝ) - 1 / 2) / 2) *
              (Real.exp (c / 4) * Real.exp (-c * (y - t) ^ 2)) *
              (Real.sqrt (y / (2 * π)) * ‖riemannZeta (1 + y * I)‖) := by
            rw [hexp_eq]; gcongr
        _ = (t / (2 * π)) ^ ((1 : ℝ) / 4) * Real.exp (c / 4) *
              (Real.sqrt (y / t) * Real.exp (-c * (y - t) ^ 2) * ‖riemannZeta (1 + y * I)‖) := by
            calc _ = ((t / (2 * π)) ^ (((0 : ℝ) - 1 / 2) / 2) * Real.sqrt (y / (2 * π))) *
                  Real.exp (c / 4) * (Real.exp (-c * (y - t) ^ 2) * ‖riemannZeta (1 + y * I)‖) := by
                  ring
              _ = _ := by rw [hpow_comb]; ring
        _ ≤ (t / (2 * π)) ^ ((1 : ℝ) / 4) * Real.exp (c / 4) *
              (max 1 (Real.sqrt (y / t)) * Real.exp (-c * (y - t) ^ 2) *
                ‖riemannZeta (1 + y * I)‖) := by
            gcongr; exact le_max_right _ _
        _ ≤ (t / (2 * π)) ^ ((1 : ℝ) / 4) * Real.exp (c / 4) *
              (Real.exp (A ^ 2 / (4 * c)) * (Real.log t - d)) := by
            exact mul_le_mul_of_nonneg_left (hvert y hy_mem)
              (mul_nonneg (Real.rpow_nonneg hrat_pos.le _) (Real.exp_pos _).le)
        _ = M := by dsimp [M]; rw [Real.exp_add]; ring
    · -- Right edge z.re = 1
      set y : ℝ := z.im
      have hz_eq : z = 1 + (y : ℂ) * I := by apply Complex.ext <;> simp [hre1, y]
      have hy_mem : y ∈ Set.Icc (2 : ℝ) 300 := ⟨hzR.2.2.1, hzR.2.2.2⟩
      rw [hnorm_g, hre1, show z.im = y from rfl, hz_eq]
      have hexp_eq : Real.exp (c * ((1 : ℝ) - 1 / 2) ^ 2 - c * (y - t) ^ 2) =
          Real.exp (c / 4) * Real.exp (-c * (y - t) ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [show ((1 : ℝ) - 1 / 2) / 2 = (1 : ℝ) / 4 by norm_num, hexp_eq]
      calc (t / (2 * π)) ^ ((1 : ℝ) / 4) * (Real.exp (c / 4) * Real.exp (-c * (y - t) ^ 2)) *
              ‖riemannZeta (1 + y * I)‖
          = (t / (2 * π)) ^ ((1 : ℝ) / 4) * Real.exp (c / 4) *
              (1 * Real.exp (-c * (y - t) ^ 2) * ‖riemannZeta (1 + y * I)‖) := by ring
        _ ≤ (t / (2 * π)) ^ ((1 : ℝ) / 4) * Real.exp (c / 4) *
              (max 1 (Real.sqrt (y / t)) * Real.exp (-c * (y - t) ^ 2) *
                ‖riemannZeta (1 + y * I)‖) := by
            gcongr; exact le_max_left _ _
        _ ≤ (t / (2 * π)) ^ ((1 : ℝ) / 4) * Real.exp (c / 4) *
              (Real.exp (A ^ 2 / (4 * c)) * (Real.log t - d)) := by
            exact mul_le_mul_of_nonneg_left (hvert y hy_mem)
              (mul_nonneg (Real.rpow_nonneg hrat_pos.le _) (Real.exp_pos _).le)
        _ = M := by dsimp [M]; rw [Real.exp_add]; ring
    · -- Bottom edge z.im = 2
      have hz_eq : z = (z.re : ℂ) + 2 * I := by apply Complex.ext <;> simp [him2]
      have hzb : ‖riemannZeta z‖ ≤ 3 := by rw [hz_eq]; exact zeta_bottom_le hzR.1 hzR.2.1
      rw [hnorm_g, him2]
      have hexp_le : Real.exp (c * (z.re - 1 / 2) ^ 2 - c * (2 - t) ^ 2) ≤
          Real.exp (c / 4) * Real.exp (-c * (t - 2) ^ 2) := by
        rw [← Real.exp_add]
        have hsq : c * (2 - t) ^ 2 = c * (t - 2) ^ 2 := by ring
        exact Real.exp_le_exp.2 (by linarith only [hre_sq, hsq])
      calc (t / (2 * π)) ^ ((z.re - 1 / 2) / 2) *
              Real.exp (c * (z.re - 1 / 2) ^ 2 - c * (2 - t) ^ 2) * ‖riemannZeta z‖
          ≤ (t / (2 * π)) ^ ((1 : ℝ) / 4) *
              (Real.exp (c / 4) * Real.exp (-c * (t - 2) ^ 2)) * 3 := by
            gcongr
        _ = (t / (2 * π)) ^ ((1 : ℝ) / 4) * Real.exp (c / 4) *
              (3 * Real.exp (-c * (t - 2) ^ 2)) := by
            ring
        _ ≤ (t / (2 * π)) ^ ((1 : ℝ) / 4) * Real.exp (c / 4) *
              (Real.exp (A ^ 2 / (4 * c)) * (Real.log t - d)) := by
            refine mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (Real.rpow_nonneg hrat_pos.le _) (Real.exp_pos _).le)
            nlinarith only [hbot_dom, hexp_ge1, hlog_pos]
        _ = M := by dsimp [M]; rw [Real.exp_add]; ring
    · -- Top edge z.im = 300
      have hz_eq : z = (z.re : ℂ) + 300 * I := by apply Complex.ext <;> simp [him300]
      have hzt : ‖riemannZeta z‖ ≤ 70 := by rw [hz_eq]; exact zeta_top_le hzR.1 hzR.2.1
      rw [hnorm_g, him300]
      have hexp_le : Real.exp (c * (z.re - 1 / 2) ^ 2 - c * (300 - t) ^ 2) ≤
          Real.exp (c / 4) * Real.exp (-c * (300 - t) ^ 2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith only [hre_sq])
      calc (t / (2 * π)) ^ ((z.re - 1 / 2) / 2) *
              Real.exp (c * (z.re - 1 / 2) ^ 2 - c * (300 - t) ^ 2) * ‖riemannZeta z‖
          ≤ (t / (2 * π)) ^ ((1 : ℝ) / 4) * (Real.exp (c / 4) * Real.exp (-c * (300 - t) ^ 2)) *
              70 := by gcongr
        _ = (t / (2 * π)) ^ ((1 : ℝ) / 4) * Real.exp (c / 4) *
              (70 * Real.exp (-c * (300 - t) ^ 2)) := by ring
        _ ≤ (t / (2 * π)) ^ ((1 : ℝ) / 4) * Real.exp (c / 4) *
              (Real.exp (A ^ 2 / (4 * c)) * (Real.log t - d)) := by
            refine mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (Real.rpow_nonneg hrat_pos.le _) (Real.exp_pos _).le)
            nlinarith only [htop_dom, hexp_ge1, hlog_pos]
        _ = M := by dsimp [M]; rw [Real.exp_add]; ring
  have hz0_mem : ((1 / 2 : ℂ) + t * I) ∈ closure U := subset_closure (by
    simp only [U, Set.mem_ofPred_eq, add_re, div_ofNat_re, one_re, mul_re, ofReal_re, I_re,
      ofReal_im, I_im, add_im, div_ofNat_im, one_im, mul_im]
    refine ⟨by norm_num, by norm_num, by linarith, by linarith⟩)
  have hres := Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hd hfr hz0_mem
  have hg0 : ‖g (1 / 2 + t * I)‖ = ‖riemannZeta (1 / 2 + t * I)‖ := by
    rw [hnorm_g]; simp
  rwa [hg0] at hres

private lemma gaussian_interval_bound {t t0 t1 c d ycut maxBl lo0 hi1 r12 E : ℝ}
    (ht0_11 : 11 ≤ t0) (ht0 : t0 ≤ t) (ht1 : t ≤ t1) (ht1_115 : t1 ≤ 115)
    (hc : 0 < c) (hd : 0 ≤ d) (hyc1 : 2 ≤ ycut) (hyc2 : ycut ≤ t0)
    (hB_right : ∀ y ∈ Set.Icc ycut 300, ‖riemannZeta (1 + y * I)‖ ≤ Real.log y - d)
    (hB_left : ∀ y ∈ Set.Icc 2 ycut, ‖riemannZeta (1 + y * I)‖ ≤ maxBl)
    (hlo0 : lo0 ≤ Real.log t0) (hhi1 : Real.log t1 ≤ hi1)
    (hlod : 0 < lo0 - d) (hhi_pos : 0 < hi1)
    (hleft : maxBl ≤ (lo0 - d) * (1 + c * (t0 - ycut) ^ 2 + (c * (t0 - ycut) ^ 2) ^ 2 / 2 +
      (c * (t0 - ycut) ^ 2) ^ 3 / 6 + (c * (t0 - ycut) ^ 2) ^ 4 / 24 +
      (c * (t0 - ycut) ^ 2) ^ 5 / 120))
    (hbot : 3 ≤ (lo0 - d) * (1 + c * (t0 - 2) ^ 2 + (c * (t0 - 2) ^ 2) ^ 2 / 2 +
      (c * (t0 - 2) ^ 2) ^ 3 / 6 + (c * (t0 - 2) ^ 2) ^ 4 / 24 +
      (c * (t0 - 2) ^ 2) ^ 5 / 120))
    (htop : 70 ≤ (lo0 - d) * (1 + c * (300 - t1) ^ 2 + (c * (300 - t1) ^ 2) ^ 2 / 2 +
      (c * (300 - t1) ^ 2) ^ 3 / 6 + (c * (300 - t1) ^ 2) ^ 4 / 24 +
      (c * (300 - t1) ^ 2) ^ 5 / 120))
    (hr12_0 : 0 ≤ r12) (hr12 : t1 ≤ r12 ^ 12)
    (hE_arg : c / 4 + (1 / (2 * t0) + 1 / (t0 * (lo0 - d))) ^ 2 / (4 * c) ≤ 1)
    (hE : 1 + (c / 4 + (1 / (2 * t0) + 1 / (t0 * (lo0 - d))) ^ 2 / (4 * c)) +
      (c / 4 + (1 / (2 * t0) + 1 / (t0 * (lo0 - d))) ^ 2 / (4 * c)) ^ 2 / 2 +
      (c / 4 + (1 / (2 * t0) + 1 / (t0 * (lo0 - d))) ^ 2 / (4 * c)) ^ 3 / 6 +
      (c / 4 + (1 / (2 * t0) + 1 / (t0 * (lo0 - d))) ^ 2 / (4 * c)) ^ 4 / 24 +
      (c / 4 + (1 / (2 * t0) + 1 / (t0 * (lo0 - d))) ^ 2 / (4 * c)) ^ 5 / 120 +
      (c / 4 + (1 / (2 * t0) + 1 / (t0 * (lo0 - d))) ^ 2 / (4 * c)) ^ 6 / 600 ≤ E)
    (hprod : 0.6317 * r12 * E * (1 - d / hi1) ≤ 0.77) :
    ‖riemannZeta (1 / 2 + t * I)‖ ≤ 0.77 * t ^ ((1 : ℝ) / 6) * Real.log t := by
  have ht0_pos : 0 < t0 := by linarith only [ht0_11]
  have ht_pos : 0 < t := by linarith only [ht0_pos, ht0]
  have ht1_pos : 0 < t1 := by linarith only [ht_pos, ht1]
  have hlogt_ge : lo0 ≤ Real.log t := hlo0.trans (Real.log_le_log ht0_pos ht0)
  have hlogt_le : Real.log t ≤ hi1 := (Real.log_le_log ht_pos ht1).trans hhi1
  have hlogt_pos : 0 < Real.log t := by linarith only [hlod, hd, hlogt_ge]
  have hlog_pos : 0 < Real.log t - d := by linarith only [hlod, hlogt_ge]
  have hexp_neg_mul : ∀ B r : ℝ, 0 ≤ B → 0 ≤ r →
      B ≤ (lo0 - d) * (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120) →
      B * Real.exp (-r) ≤ Real.log t - d := fun B r hB hr hpoly => by
    rcases eq_or_lt_of_le hB with rfl | hBpos
    · simp [hlog_pos.le]
    · have h1 := exp_neg_le_poly5 (r := r) (M := (lo0 - d) / B) hr (div_pos hlod hBpos) (by
        rw [div_mul_eq_mul_div, one_le_div hBpos]; exact hpoly)
      have h2 := mul_le_mul_of_nonneg_left h1 hBpos.le
      rw [mul_div_cancel₀ _ hBpos.ne'] at h2
      linarith only [h2, hlogt_ge]
  have hmaxBl_nn : 0 ≤ maxBl := by
    have := hB_left 2 ⟨le_rfl, hyc1⟩; exact (norm_nonneg _).trans this
  have hleft_dom : maxBl * Real.exp (-c * (t - ycut) ^ 2) ≤ Real.log t - d := by
    have hsq : (t0 - ycut) ^ 2 ≤ (t - ycut) ^ 2 := by nlinarith only [hyc2, ht0]
    have h1 : Real.exp (-c * (t - ycut) ^ 2) ≤ Real.exp (-(c * (t0 - ycut) ^ 2)) :=
      Real.exp_le_exp.2 (by nlinarith only [hc, hsq])
    exact (mul_le_mul_of_nonneg_left h1 hmaxBl_nn).trans
      (hexp_neg_mul maxBl (c * (t0 - ycut) ^ 2) hmaxBl_nn (by positivity) hleft)
  have hbot_dom : 3 * Real.exp (-c * (t - 2) ^ 2) ≤ Real.log t - d := by
    have hsq : (t0 - 2) ^ 2 ≤ (t - 2) ^ 2 := by nlinarith only [ht0_11, ht0]
    have h1 : Real.exp (-c * (t - 2) ^ 2) ≤ Real.exp (-(c * (t0 - 2) ^ 2)) :=
      Real.exp_le_exp.2 (by nlinarith only [hc, hsq])
    exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans
      (hexp_neg_mul 3 (c * (t0 - 2) ^ 2) (by norm_num) (by positivity) hbot)
  have htop_dom : 70 * Real.exp (-c * (300 - t) ^ 2) ≤ Real.log t - d := by
    have hsq : (300 - t1) ^ 2 ≤ (300 - t) ^ 2 := by nlinarith only [ht1, ht1_115]
    have h1 : Real.exp (-c * (300 - t) ^ 2) ≤ Real.exp (-(c * (300 - t1) ^ 2)) :=
      Real.exp_le_exp.2 (by nlinarith only [hc, hsq])
    exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans
      (hexp_neg_mul 70 (c * (300 - t1) ^ 2) (by norm_num) (by positivity) htop)
  have hgm := gaussian_max_modulus_bound (by linarith only [ht0_11, ht0])
    (by linarith only [ht1, ht1_115]) hc hyc1 (hyc2.trans ht0)
    hB_right hB_left hlog_pos hleft_dom hbot_dom htop_dom
  -- Monotone upper bounds for the 4 factors
  have h2pi_inv : (2 * π) ^ (-(1 : ℝ) / 4) ≤ 0.6317 := by
    have hpi : (3.1415 : ℝ) < π := Real.pi_gt_d4
    have h4 : (1 : ℝ) ≤ (0.6317 : ℝ) ^ 4 * (2 * π) := by nlinarith only [hpi]
    have h1 : (2 * π)⁻¹ ≤ (0.6317 : ℝ) ^ 4 :=
      (inv_le_iff_one_le_mul₀ (by positivity)).2 (by linarith only [h4])
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (0.6317 : ℝ) 4, ← Real.rpow_mul (by norm_num),
      show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one,
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)] at h2
    simpa [neg_div] using h2
  have ht12 : t ^ ((1 : ℝ) / 12) ≤ r12 := by
    have h1 : t ^ ((1 : ℝ) / 12) ≤ t1 ^ ((1 : ℝ) / 12) :=
      Real.rpow_le_rpow ht_pos.le ht1 (by norm_num)
    have h2 : t1 ^ ((1 : ℝ) / 12) ≤ r12 := by
      rw [← Real.rpow_natCast r12 12] at hr12
      have h := Real.rpow_le_rpow ht1_pos.le hr12 (by norm_num : (0 : ℝ) ≤ 1 / 12)
      rwa [← Real.rpow_mul hr12_0, show ((12 : ℕ) : ℝ) * (1 / 12) = 1 by norm_num,
        Real.rpow_one] at h
    exact h1.trans h2
  have hA_le : 1 / (2 * t) + 1 / (t * (Real.log t - d)) ≤
      1 / (2 * t0) + 1 / (t0 * (lo0 - d)) := by
    have h1 : 1 / (2 * t) ≤ 1 / (2 * t0) := by gcongr
    have h2 : 1 / (t * (Real.log t - d)) ≤ 1 / (t0 * (lo0 - d)) := by gcongr
    linarith only [h1, h2]
  have hE_le : Real.exp (c / 4 + (1 / (2 * t) + 1 / (t * (Real.log t - d))) ^ 2 / (4 * c)) ≤ E := by
    have harg_le : c / 4 + (1 / (2 * t) + 1 / (t * (Real.log t - d))) ^ 2 / (4 * c) ≤
        c / 4 + (1 / (2 * t0) + 1 / (t0 * (lo0 - d))) ^ 2 / (4 * c) := by
      have hsq := pow_le_pow_left₀ (by positivity) hA_le 2
      gcongr
    exact (Real.exp_le_exp.2 harg_le).trans (exp_le_poly6 (by positivity) hE_arg hE)
  have hlog_fac : Real.log t - d ≤ (1 - d / hi1) * Real.log t := by
    have : d / hi1 ≤ d / Real.log t := by gcongr
    have hmul : d / hi1 * Real.log t ≤ d := by
      calc d / hi1 * Real.log t ≤ d / Real.log t * Real.log t := by gcongr
        _ = d := div_mul_cancel₀ d hlogt_pos.ne'
    linarith only [hmul]
  have hpow_split : (t / (2 * π)) ^ ((1 : ℝ) / 4) =
      (2 * π) ^ (-(1 : ℝ) / 4) * t ^ ((1 : ℝ) / 12) * t ^ ((1 : ℝ) / 6) := by
    rw [Real.div_rpow ht_pos.le (by positivity), div_eq_mul_inv,
      ← Real.rpow_neg (by positivity), ← neg_div, mul_comm (t ^ ((1 : ℝ) / 4)),
      mul_assoc, ← Real.rpow_add ht_pos]
    congr 2; norm_num
  have hE0 : 0 ≤ E := le_trans (Real.exp_pos _).le hE_le
  have h1d : 0 ≤ 1 - d / hi1 := by
    have : d < hi1 := by linarith only [hlog_pos, hlogt_le]
    rw [sub_nonneg, div_le_one hhi_pos]; linarith only [this]
  calc ‖riemannZeta (1 / 2 + t * I)‖
      ≤ (t / (2 * π)) ^ ((1 : ℝ) / 4) *
          Real.exp (c / 4 + (1 / (2 * t) + 1 / (t * (Real.log t - d))) ^ 2 / (4 * c)) *
          (Real.log t - d) := hgm
    _ = ((2 * π) ^ (-(1 : ℝ) / 4) * t ^ ((1 : ℝ) / 12) *
          Real.exp (c / 4 + (1 / (2 * t) + 1 / (t * (Real.log t - d))) ^ 2 / (4 * c))) *
          t ^ ((1 : ℝ) / 6) * (Real.log t - d) := by rw [hpow_split]; ring
    _ ≤ (0.6317 * r12 * E) * t ^ ((1 : ℝ) / 6) * ((1 - d / hi1) * Real.log t) := by
        have h1 : (2 * π) ^ (-(1 : ℝ) / 4) * t ^ ((1 : ℝ) / 12) *
            Real.exp (c / 4 + (1 / (2 * t) + 1 / (t * (Real.log t - d))) ^ 2 / (4 * c)) ≤
            0.6317 * r12 * E := by
          gcongr
        exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht_pos.le _))
          hlog_fac hlog_pos.le (by positivity)
    _ = (0.6317 * r12 * E * (1 - d / hi1)) * t ^ ((1 : ℝ) / 6) * Real.log t := by ring
    _ ≤ 0.77 * t ^ ((1 : ℝ) / 6) * Real.log t := by gcongr

private lemma zeta_bound_med {t : ℝ} (ht1 : 11 ≤ t) (ht2 : t ≤ 115) :
    ‖riemannZeta (1 / 2 + t * I)‖ ≤ 0.77 * t ^ ((1 : ℝ) / 6) * Real.log t := by
  have hB10 : ∀ y ∈ Set.Icc (2 : ℝ) 10, ‖riemannZeta (1 + y * I)‖ ≤ 1.92 := fun y hy =>
    zeta_one_le_192 hy.1 hy.2
  have hB25 : ∀ y ∈ Set.Icc (2 : ℝ) 25, ‖riemannZeta (1 + y * I)‖ ≤ 2.87 := fun y hy => by
    rcases le_total y 10 with h | h
    · exact (zeta_one_le_192 hy.1 h).trans (by norm_num)
    · have hlog : Real.log y ≤ 3.220 := (Real.log_le_log (by linarith) hy.2).trans
        (log_le_step (q := 1.4955) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num))
      linarith [zeta_one_ge10 h]
  have hB40 : ∀ y ∈ Set.Icc (2 : ℝ) 40, ‖riemannZeta (1 + y * I)‖ ≤ 3.04 := fun y hy => by
    rcases le_total y 25 with h | h
    · exact (hB25 y ⟨hy.1, h⟩).trans (by norm_num)
    · have hlog : Real.log y ≤ 3.690 := (Real.log_le_log (by linarith) hy.2).trans
        (log_le_step (q := 1.586) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num))
      linarith [zeta_one_ge25 h]
  have hB70 : ∀ y ∈ Set.Icc (2 : ℝ) 70, ‖riemannZeta (1 + y * I)‖ ≤ 3.48 := fun y hy => by
    rcases le_total y 40 with h | h
    · exact (hB40 y ⟨hy.1, h⟩).trans (by norm_num)
    · have hlog : Real.log y ≤ 4.250 := (Real.log_le_log (by linarith) hy.2).trans
        (log_le_step (q := 1.701) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num))
      linarith [zeta_one_ge40 h]
  have hB100 : ∀ y ∈ Set.Icc (2 : ℝ) 100, ‖riemannZeta (1 + y * I)‖ ≤ 3.76 := fun y hy => by
    rcases le_total y 70 with h | h
    · exact (hB70 y ⟨hy.1, h⟩).trans (by norm_num)
    · have hlog : Real.log y ≤ 4.606 := (Real.log_le_log (by linarith) hy.2).trans
        (log_le_step (q := 1.7784) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num))
      linarith [zeta_one_ge70 h]
  by_cases h1 : t ≤ 18
  · exact gaussian_interval_bound (t0 := 11) (t1 := 18) (c := 0.04) (d := 0.35) (ycut := 10)
      (maxBl := 1.92) (lo0 := 2.397) (hi1 := 2.891) (r12 := 1.2724) (E := 1.063)
      le_rfl ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun y hy => zeta_one_ge10 hy.1) hB10
      (log_ge_step (q := 1.3494) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (log_le_step (q := 1.4352) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push Not at h1
  by_cases h2 : t ≤ 24
  · exact gaussian_interval_bound (t0 := 18) (t1 := 24) (c := 0.03) (d := 0.35) (ycut := 10)
      (maxBl := 1.92) (lo0 := 2.890) (hi1 := 3.179) (r12 := 1.3033) (E := 1.029)
      (by norm_num) h1.le h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun y hy => zeta_one_ge10 hy.1) hB10
      (log_ge_step (q := 1.43513) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (log_le_step (q := 1.4879) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push Not at h2
  by_cases h3 : t ≤ 29
  · exact gaussian_interval_bound (t0 := 24) (t1 := 29) (c := 0.03) (d := 0.35) (ycut := 10)
      (maxBl := 1.92) (lo0 := 3.178) (hi1 := 3.368) (r12 := 1.3240) (E := 1.019)
      (by norm_num) h2.le h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun y hy => zeta_one_ge10 hy.1) hB10
      (log_ge_step (q := 1.48773) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (log_le_step (q := 1.5234) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push Not at h3
  by_cases h4 : t ≤ 44
  · exact gaussian_interval_bound (t0 := 29) (t1 := 44) (c := 0.03) (d := 0.65) (ycut := 25)
      (maxBl := 2.87) (lo0 := 3.367) (hi1 := 3.785) (r12 := 1.3708) (E := 1.016)
      (by norm_num) h3.le h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun y hy => zeta_one_ge25 hy.1) hB25
      (log_ge_step (q := 1.5233) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (log_le_step (q := 1.6049) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push Not at h4
  by_cases h5 : t ≤ 73
  · exact gaussian_interval_bound (t0 := 44) (t1 := 73) (c := 0.025) (d := 0.77) (ycut := 40)
      (maxBl := 3.04) (lo0 := 3.784) (hi1 := 4.291) (r12 := 1.4299) (E := 1.010)
      (by norm_num) h4.le h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun y hy => zeta_one_ge40 hy.1) hB40
      (log_ge_step (q := 1.60481) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (log_le_step (q := 1.7097) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push Not at h5
  by_cases h6 : t ≤ 104
  · exact gaussian_interval_bound (t0 := 73) (t1 := 104) (c := 0.02) (d := 0.85) (ycut := 70)
      (maxBl := 3.48) (lo0 := 4.290) (hi1 := 4.645) (r12 := 1.4727) (E := 1.007)
      (by norm_num) h5.le h6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun y hy => zeta_one_ge70 hy.1) hB70
      (log_ge_step (q := 1.7096) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (log_le_step (q := 1.78709) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push Not at h6
  exact gaussian_interval_bound (t0 := 104) (t1 := 115) (c := 0.015) (d := 0.89) (ycut := 100)
    (maxBl := 3.76) (lo0 := 4.644) (hi1 := 4.746) (r12 := 1.4850) (E := 1.005)
    (by norm_num) h6.le ht2 le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun y hy => zeta_one_ge100 hy.1) hB100
    (log_ge_step (q := 1.787) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (log_le_step (q := 1.8097) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### Main exported theorem -/

/-- Explicit critical-line bound on `3 ≤ t ≤ 115`. -/
theorem zeta_bound_range1 {t : ℝ} (ht1 : 3 ≤ t) (ht2 : t ≤ 115) :
    ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤ 0.77 * t ^ ((1 : ℝ) / 6) * Real.log t := by
  rcases le_total t 11 with h | h
  · exact zeta_bound_low ht1 h
  · exact zeta_bound_med h ht2

end Hiary
