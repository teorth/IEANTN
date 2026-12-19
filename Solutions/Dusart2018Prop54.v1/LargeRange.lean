/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import IEANTN.Nodes.BKLNW.v2.Conclusions
import IEANTN.Nodes.ButheNumerics.v1.Conclusions
import IEANTN.Nodes.Dusart2018Prop54.v1.Conclusions
import IEANTN.Nodes.FKS.v3.Conclusions

/-!
# Analytic large-range proof for `Dusart2018Prop54.v1`: `x ≥ 1.1 × 10⁸`

Proves `IEANTN.HasPrimeInInterval x (x / (Real.log x) ^ (3 : ℝ))` for all `x ≥ 110000000`
in three clean sub-ranges:
1. `[1.1 × 10⁸, e²⁴]` via `ButheNumerics.v1.eq_6_2`;
2. `[e²⁴, e²⁴⁹⁹⁹]` via four rows (`b = 24, 40, 200, 6000`) of `BKLNW.v2.table8_psi_bound_above`;
3. `[e²⁴⁹⁹⁹, ∞)` via `FKS.v3.psi_classical_bound`.
-/

namespace Dusart2018Prop54.LargeRange

open Real Finset

/-! ### Elementary exponential, logarithm, and power helpers -/

private theorem pow_div_factorial_le_exp (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    t ^ n / (n.factorial : ℝ) ≤ Real.exp t := by
  have hsum := Real.sum_le_exp_of_nonneg ht (n + 1)
  have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  have hle : t ^ n / (n.factorial : ℝ) ≤ ∑ k ∈ Finset.range (n + 1), t ^ k / (k.factorial : ℝ) :=
    Finset.single_le_sum (f := fun k => t ^ k / (k.factorial : ℝ)) (fun k _ => by positivity) hmem
  exact hle.trans hsum

private theorem nat_pow_sub_ge :
    ∀ (n : ℕ) (u v : ℝ), 1 ≤ n → 0 ≤ u → u ≤ v →
      (n : ℝ) * u ^ (n - 1) * (v - u) ≤ v ^ n - u ^ n := by
  intro n
  induction n with
  | zero => intro _ _ hn; omega
  | succ n ih =>
    intro u v _ hu huv
    cases n with
    | zero =>
      simp
    | succ m =>
      have hih := ih u v (by omega) hu huv
      have h1 : (0 : ℝ) ≤ v ^ (m + 1) - u ^ (m + 1) :=
        sub_nonneg.mpr (pow_le_pow_left₀ hu huv (m + 1))
      have hmul : u * ((m + 1 : ℕ) * u ^ m * (v - u)) ≤ v * (v ^ (m + 1) - u ^ (m + 1)) := by
        have hnonneg : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * u ^ m * (v - u) := by
          have : 0 ≤ v - u := sub_nonneg.mpr huv
          positivity
        calc u * (((m + 1 : ℕ) : ℝ) * u ^ m * (v - u))
            ≤ v * (((m + 1 : ℕ) : ℝ) * u ^ m * (v - u)) :=
              mul_le_mul_of_nonneg_right huv hnonneg
          _ ≤ v * (v ^ (m + 1) - u ^ (m + 1)) :=
              mul_le_mul_of_nonneg_left (by simpa using hih) (hu.trans huv)
      have hid : v ^ (m + 2) - u ^ (m + 2) =
          v * (v ^ (m + 1) - u ^ (m + 1)) + u ^ (m + 1) * (v - u) := by ring
      have hlhs : ((m + 2 : ℕ) : ℝ) * u ^ (m + 1) * (v - u) =
          u * (((m + 1 : ℕ) : ℝ) * u ^ m * (v - u)) + u ^ (m + 1) * (v - u) := by
        push_cast
        ring
      simp only [Nat.add_sub_cancel]
      linarith

private theorem rpow_inv_sub_le {x y : ℝ} {k : ℕ} (hx : 0 < x) (hxy : x ≤ y) (hk : 1 ≤ k) :
    y ^ ((1 : ℝ) / (k : ℝ)) - x ^ ((1 : ℝ) / (k : ℝ)) ≤
      x ^ ((1 : ℝ) / (k : ℝ)) * (y - x) / ((k : ℝ) * x) := by
  set u := x ^ ((1 : ℝ) / (k : ℝ))
  set v := y ^ ((1 : ℝ) / (k : ℝ))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hx _
  have huv : u ≤ v := Real.rpow_le_rpow hx.le hxy (by positivity)
  have huk : u ^ k = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    have h1 : (1 : ℝ) / (k : ℝ) * (k : ℝ) = 1 := by field_simp
    rw [h1, Real.rpow_one]
  have hvk : v ^ k = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hx.le.trans hxy)]
    have h1 : (1 : ℝ) / (k : ℝ) * (k : ℝ) = 1 := by field_simp
    rw [h1, Real.rpow_one]
  have hge := nat_pow_sub_ge k u v hk hu_pos.le huv
  rw [huk, hvk] at hge
  have hmul : u * ((k : ℝ) * u ^ (k - 1) * (v - u)) ≤ u * (y - x) :=
    mul_le_mul_of_nonneg_left hge hu_pos.le
  have hu_pow : u * u ^ (k - 1) = x := by
    rw [← pow_succ', show k - 1 + 1 = k by omega, huk]
  have hlhs : (k : ℝ) * x * (v - u) ≤ u * (y - x) := by
    have : u * ((k : ℝ) * u ^ (k - 1) * (v - u)) = (k : ℝ) * (u * u ^ (k - 1)) * (v - u) := by ring
    rw [this, hu_pow] at hmul
    exact hmul
  rw [le_div_iff₀ (mul_pos hk_pos hx)]
  linarith

/-! ### Chebyshev `θ` vs `ψ` difference bounds -/

private theorem hasPrimeInInterval_of_theta_lt {x h : ℝ}
    (htheta : Chebyshev.theta x < Chebyshev.theta (x + h)) :
    IEANTN.HasPrimeInInterval x h := by
  have hxh : x < x + h := by
    by_contra hle
    have hmono : Chebyshev.theta (x + h) ≤ Chebyshev.theta x :=
      Chebyshev.theta_mono (le_of_not_gt hle)
    linarith
  let s : Finset ℕ := (Finset.Icc 0 ⌊x⌋₊).filter Nat.Prime
  let t : Finset ℕ := (Finset.Icc 0 ⌊x + h⌋₊).filter Nat.Prime
  have hs : s ⊆ t := by
    intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq.1).1,
      le_trans (Finset.mem_Icc.mp hq.1).2 (Nat.floor_mono hxh.le)⟩, hq.2⟩
  have hstrict : (∑ q ∈ s, Real.log q) < ∑ q ∈ t, Real.log q := by
    simpa [Chebyshev.theta_eq_sum_Icc, s, t] using htheta
  have hne : s ≠ t := fun heq => absurd (heq ▸ hstrict) (lt_irrefl _)
  obtain ⟨p, hp_in_t, hp_notin_s⟩ := Finset.exists_of_ssubset (hs.ssubset_of_ne hne)
  rw [Finset.mem_filter, Finset.mem_Icc] at hp_in_t
  have hp_gt : ⌊x⌋₊ < p := by
    by_contra hle
    exact hp_notin_s (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le p, not_lt.mp hle⟩, hp_in_t.2⟩)
  have hxh_pos : 0 < ⌊x + h⌋₊ := lt_of_lt_of_le hp_in_t.2.pos hp_in_t.1.2
  have hxh_ge1 : (1 : ℝ) ≤ x + h := Nat.floor_pos.mp hxh_pos
  refine ⟨p, hp_in_t.2, ?_, ?_⟩
  · calc x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      _ ≤ (p : ℝ) := by exact_mod_cast hp_gt
  · calc (p : ℝ) ≤ (⌊x + h⌋₊ : ℝ) := by exact_mod_cast hp_in_t.1.2
      _ ≤ x + h := Nat.floor_le (by linarith)

private theorem theta_eq_zero_of_lt_two {t : ℝ} (ht : t < 2) : Chebyshev.theta t = 0 := by
  rw [Chebyshev.theta_eq_sum_Icc]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Finset.mem_filter, Finset.mem_Icc] at hp
  exfalso
  have h2p : 2 ≤ p := hp.2.two_le
  have hfl : 2 ≤ ⌊t⌋₊ := h2p.trans hp.1.2
  have ht2 : (2 : ℝ) ≤ t := by
    have h1 : (2 : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast hfl
    have hpos : 0 ≤ t := by
      have : 0 < ⌊t⌋₊ := by omega
      linarith [Nat.floor_pos.mp this]
    exact h1.trans (Nat.floor_le hpos)
  linarith

private theorem theta_sub_le {a b : ℝ} (_ha : 0 ≤ a) (hab : a ≤ b) (hb1 : 1 ≤ b) :
    Chebyshev.theta b - Chebyshev.theta a ≤ (b - a + 1) * Real.log b := by
  let s : Finset ℕ := (Finset.Icc 0 ⌊a⌋₊).filter Nat.Prime
  let t : Finset ℕ := (Finset.Icc 0 ⌊b⌋₊).filter Nat.Prime
  have hs : s ⊆ t := by
    intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq.1).1,
      le_trans (Finset.mem_Icc.mp hq.1).2 (Nat.floor_mono hab)⟩, hq.2⟩
  have hdiff : Chebyshev.theta b - Chebyshev.theta a = ∑ p ∈ t \ s, Real.log (p : ℝ) := by
    rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc]
    have := Finset.sum_sdiff hs (f := fun p : ℕ => Real.log (p : ℝ))
    linarith
  rw [hdiff]
  have hterm : ∀ p ∈ t \ s, Real.log (p : ℝ) ≤ Real.log b := by
    intro p hp
    have hpt : p ∈ t := (Finset.mem_sdiff.mp hp).1
    rw [Finset.mem_filter, Finset.mem_Icc] at hpt
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpt.2.pos
    have hp_le_b : (p : ℝ) ≤ b :=
      (by exact_mod_cast hpt.1.2 : (p : ℝ) ≤ (⌊b⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
    exact Real.log_le_log hp_pos hp_le_b
  have hsub_ioc : t \ s ⊆ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ := by
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hpt, hpns⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hpt
    rw [Finset.mem_Ioc]
    refine ⟨?_, hpt.1.2⟩
    by_contra hle
    exact hpns (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le p, not_lt.mp hle⟩, hpt.2⟩)
  have hsum_le : ∑ p ∈ t \ s, Real.log (p : ℝ) ≤ ((t \ s).card : ℝ) * Real.log b := by
    calc ∑ p ∈ t \ s, Real.log (p : ℝ)
        ≤ ∑ _p ∈ t \ s, Real.log b := Finset.sum_le_sum hterm
      _ = ((t \ s).card : ℝ) * Real.log b := by simp
  have hcard : ((t \ s).card : ℝ) ≤ b - a + 1 := by
    have hc1 : (t \ s).card ≤ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).card := Finset.card_le_card hsub_ioc
    rw [Nat.card_Ioc] at hc1
    have hc2 : ((t \ s).card : ℝ) ≤ ((⌊b⌋₊ - ⌊a⌋₊ : ℕ) : ℝ) := by exact_mod_cast hc1
    rw [Nat.cast_sub (Nat.floor_mono hab)] at hc2
    have hfb : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le (by linarith)
    have hfa : a < (⌊a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one a
    linarith
  exact hsum_le.trans (mul_le_mul_of_nonneg_right hcard (Real.log_nonneg hb1))

private theorem psi_sub_theta_diff_le {x : ℝ} (hx : 110000000 ≤ x) :
    let u := Real.log x
    let y := x + x / u ^ (3 : ℕ)
    (Chebyshev.psi y - Chebyshev.psi x) - (Chebyshev.theta y - Chebyshev.theta x) ≤
      (Real.sqrt x / (2 * u ^ (3 : ℕ)) + 1) * (Real.log y / 2) +
        (Real.log y / Real.log 2) * (x ^ ((1 : ℝ) / 3) / (3 * u ^ (3 : ℕ)) + 1) * (Real.log y / 3) := by
  intro u y
  have hxpos : 0 < x := by linarith
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu_pos : 0 < u := Real.log_pos (by linarith)
  have hxy : x ≤ y := by
    have : 0 ≤ x / u ^ (3 : ℕ) := by positivity
    linarith
  have hy2 : (2 : ℝ) ≤ y := hx2.trans hxy
  have hypos : 0 < y := by linarith
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  set Nx := ⌊u / Real.log 2⌋₊
  set Ny := ⌊Real.log y / Real.log 2⌋₊
  have hNx_le_Ny : Nx ≤ Ny := Nat.floor_mono (div_le_div_of_nonneg_right (Real.log_le_log hxpos hxy) hlog2_pos.le)
  have hNy_ge2 : 2 ≤ Ny := by
    apply Nat.le_floor
    rw [le_div_iff₀ hlog2_pos]
    have h4y : (2 : ℝ) ^ (2 : ℕ) ≤ y := by linarith
    have hlog := Real.log_le_log (by positivity) h4y
    rw [Real.log_pow] at hlog
    simp only [Nat.cast_ofNat] at hlog ⊢
    linarith
  have hpsi_x := Chebyshev.psi_eq_theta_add_sum_theta hx2
  have hpsi_y := Chebyshev.psi_eq_theta_add_sum_theta hy2
  have hsum_x_ext : ∑ k ∈ Finset.Icc 2 Nx, Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ))) =
      ∑ k ∈ Finset.Icc 2 Ny, Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ))) := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hNx_le_Ny) ?_
    intro k hk hkn
    rw [Finset.mem_Icc] at hk hkn
    have hk_gt : Nx < k := by omega
    have hk_real : u / Real.log 2 < (k : ℝ) := by
      have h1 : u / Real.log 2 < (Nx : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (Nx : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_gt
      linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : 0 < k := by omega
      positivity
    have hxpow_lt2 : x ^ ((1 : ℝ) / (k : ℝ)) < 2 := by
      rw [Real.rpow_def_of_pos hxpos]
      have hlt : u * ((1 : ℝ) / (k : ℝ)) < Real.log 2 := by
        rw [mul_one_div, div_lt_iff₀ hk_pos]
        have := (div_lt_iff₀ hlog2_pos).mp hk_real
        linarith
      calc Real.exp (u * ((1 : ℝ) / (k : ℝ))) < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hlt
        _ = 2 := Real.exp_log (by norm_num)
    exact theta_eq_zero_of_lt_two hxpow_lt2
  have hdiff_eq : (Chebyshev.psi y - Chebyshev.psi x) - (Chebyshev.theta y - Chebyshev.theta x) =
      ∑ k ∈ Finset.Icc 2 Ny, (Chebyshev.theta (y ^ ((1 : ℝ) / (k : ℝ))) -
        Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ)))) := by
    rw [hpsi_y, hpsi_x, hsum_x_ext, Finset.sum_sub_distrib]
    ring
  rw [hdiff_eq]
  have hsplit : ∑ k ∈ Finset.Icc 2 Ny, (Chebyshev.theta (y ^ ((1 : ℝ) / (k : ℝ))) -
        Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ)))) =
      (Chebyshev.theta (y ^ ((1 : ℝ) / 2)) - Chebyshev.theta (x ^ ((1 : ℝ) / 2))) +
        ∑ k ∈ Finset.Icc 3 Ny, (Chebyshev.theta (y ^ ((1 : ℝ) / (k : ℝ))) -
          Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ)))) := by
    rw [← Finset.add_sum_Ioc_eq_sum_Icc hNy_ge2, ← Finset.Icc_add_one_left_eq_Ioc]
    simp only [Nat.cast_ofNat, Nat.reduceAdd]
  rw [hsplit]
  have hterm_k : ∀ k ∈ Finset.Icc 2 Ny,
      Chebyshev.theta (y ^ ((1 : ℝ) / (k : ℝ))) - Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ))) ≤
        (x ^ ((1 : ℝ) / (k : ℝ)) / ((k : ℝ) * u ^ (3 : ℕ)) + 1) * (Real.log y / (k : ℝ)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : 0 < k := by omega
      positivity
    have hyk_ge1 : (1 : ℝ) ≤ y ^ ((1 : ℝ) / (k : ℝ)) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have hxk_le_yk : x ^ ((1 : ℝ) / (k : ℝ)) ≤ y ^ ((1 : ℝ) / (k : ℝ)) :=
      Real.rpow_le_rpow hxpos.le hxy (by positivity)
    have h1 := theta_sub_le (Real.rpow_nonneg hxpos.le _) hxk_le_yk hyk_ge1
    have h2 := rpow_inv_sub_le hxpos hxy (by omega : 1 ≤ k)
    have hgap : x ^ ((1 : ℝ) / (k : ℝ)) * (y - x) / ((k : ℝ) * x) =
        x ^ ((1 : ℝ) / (k : ℝ)) / ((k : ℝ) * u ^ (3 : ℕ)) := by
      have hyx : y - x = x / u ^ (3 : ℕ) := by dsimp only [y]; ring
      rw [hyx]
      field_simp [hxpos.ne', hk_pos.ne', (pow_pos hu_pos 3).ne']
    have hlog_yk : Real.log (y ^ ((1 : ℝ) / (k : ℝ))) = Real.log y / (k : ℝ) := by
      rw [Real.log_rpow hypos]
      ring
    rw [hlog_yk] at h1
    rw [hgap] at h2
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hk2 : Chebyshev.theta (y ^ ((1 : ℝ) / 2)) - Chebyshev.theta (x ^ ((1 : ℝ) / 2)) ≤
      (Real.sqrt x / (2 * u ^ (3 : ℕ)) + 1) * (Real.log y / 2) := by
    have h := hterm_k 2 (Finset.mem_Icc.mpr ⟨le_rfl, hNy_ge2⟩)
    rw [Nat.cast_ofNat] at h
    rwa [Real.sqrt_eq_rpow]
  have hk3 : ∑ k ∈ Finset.Icc 3 Ny, (Chebyshev.theta (y ^ ((1 : ℝ) / (k : ℝ))) -
        Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ)))) ≤
      (Real.log y / Real.log 2) * (x ^ ((1 : ℝ) / 3) / (3 * u ^ (3 : ℕ)) + 1) * (Real.log y / 3) := by
    have heach : ∀ k ∈ Finset.Icc 3 Ny,
        Chebyshev.theta (y ^ ((1 : ℝ) / (k : ℝ))) - Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ))) ≤
          (x ^ ((1 : ℝ) / 3) / (3 * u ^ (3 : ℕ)) + 1) * (Real.log y / 3) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have h := hterm_k k (Finset.mem_Icc.mpr ⟨by omega, hk.2⟩)
      have hk3_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
      have hpow : x ^ ((1 : ℝ) / (k : ℝ)) ≤ x ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith)
          (one_div_le_one_div_of_le (by norm_num) hk3_r)
      have hfrac1 : x ^ ((1 : ℝ) / (k : ℝ)) / ((k : ℝ) * u ^ (3 : ℕ)) ≤
          x ^ ((1 : ℝ) / 3) / (3 * u ^ (3 : ℕ)) := by
        apply div_le_div₀ (by positivity) hpow (by positivity)
        exact mul_le_mul_of_nonneg_right hk3_r (by positivity)
      have hfrac2 : Real.log y / (k : ℝ) ≤ Real.log y / 3 :=
        div_le_div_of_nonneg_left hlogy_pos.le (by norm_num) hk3_r
      exact h.trans (mul_le_mul (by linarith) hfrac2 (by positivity) (by positivity))
    calc ∑ k ∈ Finset.Icc 3 Ny, (Chebyshev.theta (y ^ ((1 : ℝ) / (k : ℝ))) -
            Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ))))
        ≤ ∑ _k ∈ Finset.Icc 3 Ny, (x ^ ((1 : ℝ) / 3) / (3 * u ^ (3 : ℕ)) + 1) * (Real.log y / 3) :=
          Finset.sum_le_sum heach
      _ = ((Finset.Icc 3 Ny).card : ℝ) * ((x ^ ((1 : ℝ) / 3) / (3 * u ^ (3 : ℕ)) + 1) * (Real.log y / 3)) := by
          simp
      _ ≤ (Real.log y / Real.log 2) * ((x ^ ((1 : ℝ) / 3) / (3 * u ^ (3 : ℕ)) + 1) * (Real.log y / 3)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hc : (Finset.Icc 3 Ny).card ≤ Ny := by simp
          have hc_r : ((Finset.Icc 3 Ny).card : ℝ) ≤ (Ny : ℝ) := by exact_mod_cast hc
          exact hc_r.trans (Nat.floor_le (by positivity))
      _ = (Real.log y / Real.log 2) * (x ^ ((1 : ℝ) / 3) / (3 * u ^ (3 : ℕ)) + 1) * (Real.log y / 3) := by
          ring
  linarith

/-! ### Explicit numeric bounds on `exp` and `log` -/

private theorem log_110m_gt_18 : (18 : ℝ) < Real.log 110000000 := by
  rw [lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 110000000)]
  have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  calc Real.exp 18 = Real.exp ((18 : ℕ) * (1 : ℝ)) := by norm_num
    _ = (Real.exp 1) ^ 18 := Real.exp_nat_mul 1 18
    _ < (2.72 : ℝ) ^ 18 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    _ < 110000000 := by norm_num

private theorem log_110m_le_1852 : Real.log 110000000 ≤ 18.52 := by
  rw [log_le_iff_le_exp (by norm_num : (0 : ℝ) < 110000000)]
  have he1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he18 : (2.718 : ℝ) ^ 18 ≤ Real.exp 18 := by
    rw [show (18 : ℝ) = (18 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) he1.le 18
  have he052 : (1.68 : ℝ) ≤ Real.exp 0.52 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.52) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hsplit : Real.exp 18.52 = Real.exp 18 * Real.exp 0.52 := by
    rw [← Real.exp_add]; norm_num
  rw [hsplit]
  have hprod : (2.718 : ℝ) ^ 18 * 1.68 ≤ Real.exp 18 * Real.exp 0.52 :=
    mul_le_mul he18 he052 (by norm_num) (Real.exp_pos 18).le
  have hnum : (110000000 : ℝ) ≤ (2.718 : ℝ) ^ 18 * 1.68 := by norm_num
  linarith

private theorem exp_24_lt_265e8 : Real.exp 24 < 2.7e10 := by
  have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  calc Real.exp 24 = Real.exp ((24 : ℕ) * (1 : ℝ)) := by norm_num
    _ = (Real.exp 1) ^ 24 := Real.exp_nat_mul 1 24
    _ < (2.72 : ℝ) ^ 24 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    _ < 2.7e10 := by norm_num

private theorem exp_6_ge_400 : (400 : ℝ) ≤ Real.exp 6 := by
  have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc (400 : ℝ) ≤ (2.718 : ℝ) ^ 6 := by norm_num
    _ ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) he.le 6
    _ = Real.exp ((6 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 6).symm
    _ = Real.exp 6 := by norm_num

private theorem exp_24_gt_110m : (110000000 : ℝ) < Real.exp 24 := by
  have h400 := exp_6_ge_400
  calc (110000000 : ℝ) < 400 ^ 4 := by norm_num
    _ ≤ (Real.exp 6) ^ 4 := pow_le_pow_left₀ (by norm_num) h400 4
    _ = Real.exp ((4 : ℕ) * (6 : ℝ)) := (Real.exp_nat_mul 6 4).symm
    _ = Real.exp 24 := by norm_num

private theorem log_y_le {x : ℝ} (hx : 110000000 ≤ x) :
    Real.log (x + x / (Real.log x) ^ (3 : ℕ)) ≤ Real.log x + 1 / (Real.log x) ^ (3 : ℕ) := by
  have hxpos : 0 < x := by linarith
  have hu : 18 < Real.log x := lt_of_lt_of_le log_110m_gt_18 (Real.log_le_log (by norm_num) hx)
  have hfac : x + x / (Real.log x) ^ (3 : ℕ) = x * (1 + 1 / (Real.log x) ^ (3 : ℕ)) := by ring
  rw [hfac, Real.log_mul hxpos.ne' (by positivity)]
  have hle := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (Real.log x) ^ (3 : ℕ))
  linarith

/-! ### Sub-range 1: `[1.1 × 10⁸, e²⁴]` via `ButheNumerics.v1.eq_6_2` -/

private theorem sqrt_gt_164_cube {x : ℝ} (hx_lo : 110000000 ≤ x) (hx_hi : x ≤ Real.exp 24) :
    1.64 * (Real.log x) ^ (3 : ℕ) < Real.sqrt x := by
  set u0 := Real.log 110000000
  set u := Real.log x
  have hx_pos : 0 < x := by linarith
  have hu_lo : u0 ≤ u := Real.log_le_log (by norm_num) hx_lo
  have hu_hi : u ≤ 24 := by
    simpa [Real.log_exp] using Real.log_le_log hx_pos hx_hi
  have hsqrt_eq : Real.sqrt x = Real.exp (u / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]
    congr 1; ring
  have hsqrt0_eq : Real.sqrt 110000000 = Real.exp (u0 / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num)]
    congr 1; ring
  rw [hsqrt_eq]
  have hf_mono : MonotoneOn (fun t : ℝ => Real.exp (t / 2) - 1.64 * t ^ (3 : ℕ))
      (Set.Icc u0 24) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc u0 24)
    · exact ((Real.continuous_exp.comp (continuous_id.div_const 2)).sub
        (continuous_const.mul (continuous_id.pow 3))).continuousOn
    · intro t _
      have hd1 : HasDerivAt (fun s : ℝ => Real.exp (s / 2)) (Real.exp (t / 2) * (1 / 2)) t := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_exp (t / 2)).comp t ((hasDerivAt_id t).div_const 2)
      have hd2 : HasDerivAt (fun s : ℝ => 1.64 * s ^ (3 : ℕ)) (1.64 * (3 * t ^ (2 : ℕ))) t := by
        simpa using ((hasDerivAt_id t).pow 3).const_mul (1.64 : ℝ)
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hd1 : HasDerivAt (fun s : ℝ => Real.exp (s / 2)) (Real.exp (t / 2) * (1 / 2)) t := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_exp (t / 2)).comp t ((hasDerivAt_id t).div_const 2)
      have hd2 : HasDerivAt (fun s : ℝ => 1.64 * s ^ (3 : ℕ)) (1.64 * (3 * t ^ (2 : ℕ))) t := by
        simpa using ((hasDerivAt_id t).pow 3).const_mul (1.64 : ℝ)
      have hd : HasDerivAt (fun s : ℝ => Real.exp (s / 2) - 1.64 * s ^ (3 : ℕ))
          (Real.exp (t / 2) * (1 / 2) - 1.64 * (3 * t ^ (2 : ℕ))) t := hd1.sub hd2
      rw [hd.deriv]
      have hexp_ge : (10488 : ℝ) ≤ Real.exp (t / 2) := by
        have h1 : (10488 : ℝ) ≤ Real.sqrt 110000000 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]
          norm_num
        have h2 : Real.exp (u0 / 2) ≤ Real.exp (t / 2) :=
          Real.exp_le_exp.mpr (by linarith [ht.1])
        linarith [hsqrt0_eq]
      have ht_pos : 0 < t := lt_trans (by linarith [log_110m_gt_18]) ht.1
      have ht_sq : t ^ (2 : ℕ) ≤ 24 ^ (2 : ℕ) :=
        pow_le_pow_left₀ ht_pos.le ht.2.le 2
      nlinarith
  have hu0_mem : u0 ∈ Set.Icc u0 24 := ⟨le_rfl, by linarith [log_110m_le_1852]⟩
  have hu_mem : u ∈ Set.Icc u0 24 := ⟨hu_lo, hu_hi⟩
  have hge := hf_mono hu0_mem hu_mem hu_lo
  have h0_pos : 0 < Real.exp (u0 / 2) - 1.64 * u0 ^ (3 : ℕ) := by
    have hsq : (10488 : ℝ) ≤ Real.sqrt 110000000 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have hu0_pos : 0 < u0 := by linarith [log_110m_gt_18]
    have hcube : u0 ^ (3 : ℕ) ≤ (18.52 : ℝ) ^ (3 : ℕ) :=
      pow_le_pow_left₀ hu0_pos.le log_110m_le_1852 3
    have hnum : 1.64 * (18.52 : ℝ) ^ (3 : ℕ) < 10488 := by norm_num
    linarith [hsqrt0_eq]
  linarith

theorem range_buthe
    (hbuthe : ButheNumerics.v1.eq_6_2)
    {x : ℝ} (hx_lo : 110000000 ≤ x) (hx_hi : x ≤ Real.exp 24) :
    IEANTN.HasPrimeInInterval x (x / (Real.log x) ^ (3 : ℝ)) := by
  have hrpow : (Real.log x) ^ (3 : ℝ) = (Real.log x) ^ (3 : ℕ) := by
    simp
  rw [hrpow]
  set u := Real.log x
  set h := x / u ^ (3 : ℕ)
  set y := x + h
  have hx_pos : 0 < x := by linarith
  have hu_gt18 : (18 : ℝ) < u := lt_of_lt_of_le log_110m_gt_18 (Real.log_le_log (by norm_num) hx_lo)
  have hu_le24 : u ≤ 24 := by simpa [Real.log_exp] using Real.log_le_log hx_pos hx_hi
  have hu3_ge : (5832 : ℝ) ≤ u ^ (3 : ℕ) := by
    have : (18 : ℝ) ^ (3 : ℕ) ≤ u ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hu_gt18.le 3
    linarith
  have hh_pos : 0 < h := div_pos hx_pos (pow_pos (by linarith) 3)
  have hy_le : y ≤ 5 * 10 ^ (10 : ℕ) := by
    have hx_lt : x < 2.7e10 := lt_of_le_of_lt hx_hi exp_24_lt_265e8
    have hh_le : h ≤ x / 5832 := div_le_div_of_nonneg_left hx_pos.le (by norm_num) hu3_ge
    dsimp only [y]
    linarith
  have hbx := hbuthe x (by linarith) (by linarith [exp_24_lt_265e8])
  have hby := hbuthe y (by linarith) hy_le
  have hsqx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hsqy_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr (by linarith)
  have hpsi_x_ub : Chebyshev.psi x ≤ x + 0.8 * Real.sqrt x := by
    have h1 := (le_div_iff₀ hsqx_pos).mp hbx.1
    linarith
  have hpsi_y_lb : y - 0.81 * Real.sqrt y ≤ Chebyshev.psi y := by
    have h1 := (div_le_iff₀ hsqy_pos).mp hby.2
    linarith
  have hsqy_le : Real.sqrt y ≤ 1.0001 * Real.sqrt x := by
    have hh_le : h ≤ x / 5832 := div_le_div_of_nonneg_left hx_pos.le (by norm_num) hu3_ge
    have hy_le_sq : y ≤ (1.0001 : ℝ) ^ 2 * x := by
      dsimp only [y]; nlinarith
    calc Real.sqrt y ≤ Real.sqrt ((1.0001 : ℝ) ^ 2 * x) := Real.sqrt_le_sqrt hy_le_sq
      _ = Real.sqrt ((1.0001 : ℝ) ^ 2) * Real.sqrt x := Real.sqrt_mul (by norm_num) x
      _ = 1.0001 * Real.sqrt x := by rw [Real.sqrt_sq (by norm_num)]
  have hpsi_diff : h - 1.6101 * Real.sqrt x ≤ Chebyshev.psi y - Chebyshev.psi x := by
    dsimp only [y] at hpsi_y_lb
    nlinarith
  have hdiff := psi_sub_theta_diff_le hx_lo
  change (Chebyshev.psi y - Chebyshev.psi x) - (Chebyshev.theta y - Chebyshev.theta x) ≤
    (Real.sqrt x / (2 * u ^ (3 : ℕ)) + 1) * (Real.log y / 2) +
      (Real.log y / Real.log 2) * (x ^ ((1 : ℝ) / 3) / (3 * u ^ (3 : ℕ)) + 1) * (Real.log y / 3) at hdiff
  have hsqx_ge : (10488 : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx_pos.le]
    linarith
  have h1_le_sqx : (1 : ℝ) ≤ Real.sqrt x / 10488 := by linarith
  have hx13_le : x ^ ((1 : ℝ) / 3) ≤ Real.sqrt x / 21 := by
    have hx16_ge : (21 : ℝ) ≤ x ^ ((1 : ℝ) / 6) := by
      have h21 : (21 : ℝ) ^ (6 : ℕ) ≤ x := by norm_num; linarith
      calc (21 : ℝ) = ((21 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ x ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow (by positivity) h21 (by norm_num)
    have hsplit : Real.sqrt x = x ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / 6) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]
      congr 1; norm_num
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 21), hsplit]
    exact mul_le_mul_of_nonneg_left hx16_ge (Real.rpow_nonneg hx_pos.le _)
  have hlogy_le : Real.log y ≤ 24.001 := by
    have h1 := log_y_le hx_lo
    have hinv : 1 / u ^ (3 : ℕ) ≤ 1 / 5832 := one_div_le_one_div_of_le (by norm_num) hu3_ge
    dsimp only [y, h]
    linarith
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogy_div_log2 : Real.log y / Real.log 2 ≤ 35 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hterm1 : (Real.sqrt x / (2 * u ^ (3 : ℕ)) + 1) * (Real.log y / 2) ≤ 0.0022 * Real.sqrt x := by
    have ha : Real.sqrt x / (2 * u ^ (3 : ℕ)) ≤ Real.sqrt x / 11664 :=
      div_le_div_of_nonneg_left hsqx_pos.le (by norm_num) (by linarith)
    have hb : Real.sqrt x / (2 * u ^ (3 : ℕ)) + 1 ≤ (1 / 11664 + 1 / 10488) * Real.sqrt x := by
      linarith
    calc (Real.sqrt x / (2 * u ^ (3 : ℕ)) + 1) * (Real.log y / 2)
        ≤ ((1 / 11664 + 1 / 10488) * Real.sqrt x) * (24.001 / 2) :=
          mul_le_mul hb (by linarith) (by positivity) (by positivity)
      _ ≤ 0.0022 * Real.sqrt x := by nlinarith
  have hterm2 : (Real.log y / Real.log 2) * (x ^ ((1 : ℝ) / 3) / (3 * u ^ (3 : ℕ)) + 1) *
      (Real.log y / 3) ≤ 0.0277 * Real.sqrt x := by
    have ha : x ^ ((1 : ℝ) / 3) / (3 * u ^ (3 : ℕ)) ≤ (Real.sqrt x / 21) / (3 * 5832) :=
      div_le_div₀ (by positivity) hx13_le (by norm_num) (by linarith)
    have hb : x ^ ((1 : ℝ) / 3) / (3 * u ^ (3 : ℕ)) + 1 ≤
        (1 / (21 * 3 * 5832) + 1 / 10488) * Real.sqrt x := by linarith
    have hc : (Real.log y / Real.log 2) * (x ^ ((1 : ℝ) / 3) / (3 * u ^ (3 : ℕ)) + 1) ≤
        35 * ((1 / (21 * 3 * 5832) + 1 / 10488) * Real.sqrt x) :=
      mul_le_mul hlogy_div_log2 hb (by positivity) (by norm_num)
    calc (Real.log y / Real.log 2) * (x ^ ((1 : ℝ) / 3) / (3 * u ^ (3 : ℕ)) + 1) * (Real.log y / 3)
        ≤ (35 * ((1 / (21 * 3 * 5832) + 1 / 10488) * Real.sqrt x)) * (24.001 / 3) :=
          mul_le_mul hc (by linarith) (by positivity) (by positivity)
      _ ≤ 0.0277 * Real.sqrt x := by nlinarith
  have hsq_vs_h : 1.64 * Real.sqrt x < h := by
    have hlt := sqrt_gt_164_cube hx_lo hx_hi
    have hu3_pos : 0 < u ^ (3 : ℕ) := pow_pos (by linarith) 3
    dsimp only [h]
    rw [lt_div_iff₀ hu3_pos]
    have hmul : 1.64 * Real.sqrt x * u ^ (3 : ℕ) < Real.sqrt x * Real.sqrt x := by
      have : 1.64 * Real.sqrt x * u ^ (3 : ℕ) = Real.sqrt x * (1.64 * u ^ (3 : ℕ)) := by ring
      rw [this]
      exact mul_lt_mul_of_pos_left hlt hsqx_pos
    rwa [Real.mul_self_sqrt hx_pos.le] at hmul
  apply hasPrimeInInterval_of_theta_lt
  linarith

/-! ### Higher prime-power bound for all `x ≥ e²⁴` -/

private theorem higher_powers_le_ge_exp24 {x : ℝ} (hx : Real.exp 24 ≤ x) :
    let u := Real.log x
    let y := x + x / u ^ (3 : ℕ)
    (Chebyshev.psi y - Chebyshev.psi x) - (Chebyshev.theta y - Chebyshev.theta x) ≤
      0.01 * (x / u ^ (3 : ℕ)) := by
  intro u y
  have hx_110m : (110000000 : ℝ) ≤ x := le_of_lt (lt_of_lt_of_le exp_24_gt_110m hx)
  have hx_pos : 0 < x := by linarith
  have hu_ge24 : (24 : ℝ) ≤ u := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 24) hx
  have hu_pos : 0 < u := by linarith
  have hu3_pos : 0 < u ^ (3 : ℕ) := pow_pos hu_pos 3
  have hdiff := psi_sub_theta_diff_le hx_110m
  change (Chebyshev.psi y - Chebyshev.psi x) - (Chebyshev.theta y - Chebyshev.theta x) ≤
    (Real.sqrt x / (2 * u ^ (3 : ℕ)) + 1) * (Real.log y / 2) +
      (Real.log y / Real.log 2) * (x ^ ((1 : ℝ) / 3) / (3 * u ^ (3 : ℕ)) + 1) * (Real.log y / 3) at hdiff
  have hlogy_le : Real.log y ≤ 1.001 * u := by
    have h1 := log_y_le hx_110m
    have h2 : 1 / u ^ (3 : ℕ) ≤ 0.001 * u := by
      rw [div_le_iff₀ hu3_pos]
      have : (24 : ℝ) ^ (4 : ℕ) ≤ u ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) hu_ge24 4
      nlinarith [show u ^ (4 : ℕ) = u * u ^ (3 : ℕ) by ring]
    linarith
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by
    dsimp only [y]
    have : 0 < x / u ^ (3 : ℕ) := div_pos hx_pos hu3_pos
    linarith)
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hdiv_log2 : Real.log y / Real.log 2 ≤ 1.45 * u := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  -- Key exponential lower bounds for u ≥ 24
  have hexp_q : (400 : ℝ) ≤ Real.exp (u / 4) :=
    exp_6_ge_400.trans (Real.exp_le_exp.mpr (by linarith))
  have hexp_h_ge : (160000 : ℝ) ≤ Real.exp (u / 2) := by
    have : Real.exp (u / 2) = Real.exp (u / 4) * Real.exp (u / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; nlinarith
  have hsqrt_eq : Real.sqrt x = Real.exp (u / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]; congr 1; ring
  have hx_eq : x = Real.exp u := (Real.exp_log hx_pos).symm
  -- Bound 1: exp(u/2) ≥ 250 * u
  have h1_exp : 250 * u ≤ Real.exp (u / 2) := by
    have h2 : (u / 4) ^ 2 / ((2 : ℕ).factorial : ℝ) ≤ Real.exp (u / 4) :=
      pow_div_factorial_le_exp (u / 4) (by linarith) 2
    have hsplit : Real.exp (u / 2) = Real.exp (u / 4) * Real.exp (u / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have h2' : u ^ 2 / 32 ≤ Real.exp (u / 4) := by
      norm_num [Nat.factorial] at h2; linarith
    have hu_sq : 24 * u ≤ u ^ 2 := by nlinarith
    nlinarith
  -- Bound 2: exp(u) ≥ 500 * u^5 (handles both u and u^2 terms!)
  have h2_exp : 500 * u ^ (5 : ℕ) ≤ x := by
    rw [hx_eq]
    have h5 : (u / 4) ^ 5 / ((5 : ℕ).factorial : ℝ) ≤ Real.exp (u / 4) :=
      pow_div_factorial_le_exp (u / 4) (by linarith) 5
    have h5' : u ^ (5 : ℕ) / 122880 ≤ Real.exp (u / 4) := by
      norm_num [Nat.factorial] at h5
      linarith [show (u / 4) ^ 5 / 120 = u ^ (5 : ℕ) / 122880 by ring]
    have hsplit : Real.exp u = Real.exp (u / 4) * (Real.exp (u / 4) * (Real.exp (u / 4) * Real.exp (u / 4))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have h3 : (400 : ℝ) ^ 3 ≤ Real.exp (u / 4) * (Real.exp (u / 4) * Real.exp (u / 4)) := by
      have hsq : (400 : ℝ) ^ 2 ≤ Real.exp (u / 4) * Real.exp (u / 4) := by nlinarith
      nlinarith
    have hprod : (u ^ (5 : ℕ) / 122880) * (400 : ℝ) ^ 3 ≤
        Real.exp (u / 4) * (Real.exp (u / 4) * (Real.exp (u / 4) * Real.exp (u / 4))) :=
      mul_le_mul h5' h3 (by positivity) (Real.exp_pos _).le
    have hu5_nn : 0 ≤ u ^ (5 : ℕ) := by positivity
    nlinarith
  -- Bound 3: x^(2/3) ≥ 500 * u^2
  have h3_exp : 500 * u ^ (2 : ℕ) ≤ x ^ ((2 : ℝ) / 3) := by
    have hpow : x ^ ((2 : ℝ) / 3) = Real.exp (u / 2) * Real.exp (u / 6) := by
      rw [Real.rpow_def_of_pos hx_pos, ← Real.exp_add]
      congr 1; ring
    rw [hpow]
    have h2 : (u / 6) ^ 2 / ((2 : ℕ).factorial : ℝ) ≤ Real.exp (u / 6) :=
      pow_div_factorial_le_exp (u / 6) (by linarith) 2
    have h2' : u ^ (2 : ℕ) / 72 ≤ Real.exp (u / 6) := by
      norm_num [Nat.factorial] at h2
      linarith [show (u / 6) ^ 2 / 2 = u ^ (2 : ℕ) / 72 by ring]
    have hprod : (160000 : ℝ) * (u ^ (2 : ℕ) / 72) ≤ Real.exp (u / 2) * Real.exp (u / 6) :=
      mul_le_mul hexp_h_ge h2' (by positivity) (Real.exp_pos _).le
    have hu2_nn : 0 ≤ u ^ (2 : ℕ) := by positivity
    linarith
  -- Now bound each of the 4 sub-terms by 0.0025 * (x / u^3)
  have ht1 : Real.sqrt x / (2 * u ^ (3 : ℕ)) * (Real.log y / 2) ≤ 0.002 * (x / u ^ (3 : ℕ)) := by
    have hsq_le : Real.sqrt x * u ≤ x / 250 := by
      have hmul := mul_le_mul_of_nonneg_left h1_exp (Real.sqrt_nonneg x)
      rw [← hsqrt_eq, Real.mul_self_sqrt hx_pos.le] at hmul
      linarith
    have hle1 : Real.sqrt x / (2 * u ^ (3 : ℕ)) * (Real.log y / 2) ≤
        Real.sqrt x * (1.001 * u) / (4 * u ^ (3 : ℕ)) := by
      have : Real.sqrt x / (2 * u ^ (3 : ℕ)) * (Real.log y / 2) =
          Real.sqrt x * Real.log y / (4 * u ^ (3 : ℕ)) := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogy_le (Real.sqrt_nonneg x)) (by positivity)
    have hle2 : Real.sqrt x * (1.001 * u) / (4 * u ^ (3 : ℕ)) ≤ 0.002 * (x / u ^ (3 : ℕ)) := by
      rw [show 0.002 * (x / u ^ (3 : ℕ)) = (0.008 * x) / (4 * u ^ (3 : ℕ)) by ring]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hsq_u : Real.sqrt x * (1.001 * u) = 1.001 * (Real.sqrt x * u) := by ring
      linarith
    exact hle1.trans hle2
  have ht2 : (1 : ℝ) * (Real.log y / 2) ≤ 0.002 * (x / u ^ (3 : ℕ)) := by
    rw [one_mul]
    have hle : Real.log y / 2 ≤ 0.501 * u := by linarith
    have hu4 : 0.501 * u * u ^ (3 : ℕ) ≤ 0.002 * x := by
      have hpow : 0.501 * u * u ^ (3 : ℕ) = 0.501 * u ^ (4 : ℕ) := by ring
      have hu5 : 24 * u ^ (4 : ℕ) ≤ u ^ (5 : ℕ) := by
        have h54 : u ^ (5 : ℕ) = u * u ^ (4 : ℕ) := by ring
        have h4nn : 0 ≤ u ^ (4 : ℕ) := pow_nonneg hu_pos.le 4
        nlinarith only [hu_ge24, h54, h4nn]
      linarith only [h2_exp, hpow, hu5, hx_pos]
    have hdiv : 0.501 * u ≤ 0.002 * (x / u ^ (3 : ℕ)) := by
      rw [show 0.002 * (x / u ^ (3 : ℕ)) = (0.002 * x) / u ^ (3 : ℕ) by ring, le_div_iff₀ hu3_pos]
      exact hu4
    linarith only [hle, hdiv]
  have ht3 : (Real.log y / Real.log 2) * (x ^ ((1 : ℝ) / 3) / (3 * u ^ (3 : ℕ))) * (Real.log y / 3) ≤
      0.002 * (x / u ^ (3 : ℕ)) := by
    have hx13_prod : x ^ ((1 : ℝ) / 3) * (500 * u ^ (2 : ℕ)) ≤ x := by
      have h1 := mul_le_mul_of_nonneg_left h3_exp (Real.rpow_nonneg hx_pos.le ((1 : ℝ) / 3))
      have h2 : x ^ ((1 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) = x := by
        rw [← Real.rpow_add hx_pos]; norm_num
      rwa [h2] at h1
    have hbound1 : (Real.log y / Real.log 2) * (Real.log y / 3) ≤ 0.5 * u ^ (2 : ℕ) := by
      have hmul : (Real.log y / Real.log 2) * (Real.log y / 3) ≤ (1.45 * u) * (1.001 * u / 3) :=
        mul_le_mul hdiv_log2 (by linarith only [hlogy_le]) (by positivity) (by positivity)
      have hu2_nn : 0 ≤ u ^ (2 : ℕ) := by positivity
      have hsimp : (1.45 * u) * (1.001 * u / 3) = (1.45 * 1.001 / 3) * u ^ (2 : ℕ) := by ring
      linarith only [hmul, hu2_nn, hsimp]
    have hrearr : (Real.log y / Real.log 2) * (x ^ ((1 : ℝ) / 3) / (3 * u ^ (3 : ℕ))) * (Real.log y / 3) =
        ((Real.log y / Real.log 2) * (Real.log y / 3)) * x ^ ((1 : ℝ) / 3) / (3 * u ^ (3 : ℕ)) := by ring
    rw [hrearr, show 0.002 * (x / u ^ (3 : ℕ)) = (0.006 * x) / (3 * u ^ (3 : ℕ)) by ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hbound1 (Real.rpow_nonneg hx_pos.le ((1 : ℝ) / 3))
    have hcomm : 0.5 * u ^ (2 : ℕ) * x ^ ((1 : ℝ) / 3) = 0.001 * (x ^ ((1 : ℝ) / 3) * (500 * u ^ (2 : ℕ))) := by ring
    linarith only [hmul, hcomm, hx13_prod, hx_pos]
  have ht4 : (Real.log y / Real.log 2) * 1 * (Real.log y / 3) ≤ 0.002 * (x / u ^ (3 : ℕ)) := by
    have hbound1 : (Real.log y / Real.log 2) * 1 * (Real.log y / 3) ≤ 0.5 * u ^ (2 : ℕ) := by
      rw [mul_one]
      have hmul : (Real.log y / Real.log 2) * (Real.log y / 3) ≤ (1.45 * u) * (1.001 * u / 3) :=
        mul_le_mul hdiv_log2 (by linarith only [hlogy_le]) (by positivity) (by positivity)
      have hu2_nn : 0 ≤ u ^ (2 : ℕ) := by positivity
      have hsimp : (1.45 * u) * (1.001 * u / 3) = (1.45 * 1.001 / 3) * u ^ (2 : ℕ) := by ring
      linarith only [hmul, hu2_nn, hsimp]
    have hdiv : 0.5 * u ^ (2 : ℕ) ≤ 0.002 * (x / u ^ (3 : ℕ)) := by
      rw [show 0.002 * (x / u ^ (3 : ℕ)) = (0.002 * x) / u ^ (3 : ℕ) by ring, le_div_iff₀ hu3_pos]
      have h23 : 0.5 * u ^ (2 : ℕ) * u ^ (3 : ℕ) = 0.5 * u ^ (5 : ℕ) := by ring
      linarith only [h2_exp, h23, hx_pos]
    exact hbound1.trans hdiv
  have hexpand : (Real.sqrt x / (2 * u ^ (3 : ℕ)) + 1) * (Real.log y / 2) +
        (Real.log y / Real.log 2) * (x ^ ((1 : ℝ) / 3) / (3 * u ^ (3 : ℕ)) + 1) * (Real.log y / 3) =
      Real.sqrt x / (2 * u ^ (3 : ℕ)) * (Real.log y / 2) + (1 : ℝ) * (Real.log y / 2) +
        (Real.log y / Real.log 2) * (x ^ ((1 : ℝ) / 3) / (3 * u ^ (3 : ℕ))) * (Real.log y / 3) +
        (Real.log y / Real.log 2) * 1 * (Real.log y / 3) := by ring
  have hpos_rhs : 0 ≤ x / u ^ (3 : ℕ) := by positivity
  linarith only [hdiff, hexpand, ht1, ht2, ht3, ht4, hpos_rhs]

/-! ### Sub-range 2: `[e²⁴, e²⁴⁹⁹⁹]` via 4 rows of `BKLNW.v2.table8_psi_bound_above` -/

private theorem table8_interval
    (htable8 : BKLNW.v2.table8_psi_bound_above)
    {b : ℕ} {eps c : ℝ}
    (hmem : (b, eps) ∈ BKLNW.v1.table8)
    (hb24 : 24 ≤ b) (hc_hi : c ≤ 24999)
    (hcond : 2.0001 * eps * c ^ (3 : ℕ) < 0.99)
    {x : ℝ} (hx_lo : Real.exp (b : ℝ) ≤ x) (hx_hi : x ≤ Real.exp c) :
    IEANTN.HasPrimeInInterval x (x / (Real.log x) ^ (3 : ℝ)) := by
  have hrpow : (Real.log x) ^ (3 : ℝ) = (Real.log x) ^ (3 : ℕ) := by
    simp
  rw [hrpow]
  set u := Real.log x
  set h := x / u ^ (3 : ℕ)
  set y := x + h
  have hx_exp24 : Real.exp 24 ≤ x :=
    (Real.exp_le_exp.mpr (by exact_mod_cast hb24)).trans hx_lo
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 24) hx_exp24
  have hu_ge24 : (24 : ℝ) ≤ u := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 24) hx_exp24
  have hu_lec : u ≤ c := by
    simpa [Real.log_exp] using Real.log_le_log hx_pos hx_hi
  have hu_pos : 0 < u := by linarith
  have hu3_pos : 0 < u ^ (3 : ℕ) := pow_pos hu_pos 3
  have hh_pos : 0 < h := div_pos hx_pos hu3_pos
  have hu3_ge : (13824 : ℝ) ≤ u ^ (3 : ℕ) := by
    have : (24 : ℝ) ^ (3 : ℕ) ≤ u ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hu_ge24 3
    linarith
  have hy_le_10001 : y ≤ 1.0001 * x := by
    have hh_le : h ≤ x / 13824 := div_le_div_of_nonneg_left hx_pos.le (by norm_num) hu3_ge
    dsimp only [y]; linarith
  have hy_le_exp25000 : y ≤ Real.exp 25000 := by
    have h1 : Real.exp c ≤ Real.exp 24999 := Real.exp_le_exp.mpr hc_hi
    have h2 : (1.0001 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc y ≤ 1.0001 * x := hy_le_10001
      _ ≤ Real.exp 1 * Real.exp 24999 :=
          mul_le_mul h2 (hx_hi.trans h1) hx_pos.le (Real.exp_pos 1).le
      _ = Real.exp 25000 := by rw [← Real.exp_add]; norm_num
  have hpsix := htable8 (b, eps) hmem x hx_lo (le_trans (by linarith) hy_le_exp25000)
  have hpsiy := htable8 (b, eps) hmem y (hx_lo.trans (by linarith)) hy_le_exp25000
  have heps_nn : 0 ≤ eps := by
    have := (abs_nonneg (Chebyshev.psi x - x)).trans hpsix
    nlinarith
  have hpsix_ub : Chebyshev.psi x ≤ x + eps * x := by linarith [(abs_le.mp hpsix).2]
  have hpsiy_lb : y - eps * y ≤ Chebyshev.psi y := by linarith [(abs_le.mp hpsiy).1]
  have hpsi_diff : h - 2.0001 * eps * x ≤ Chebyshev.psi y - Chebyshev.psi x := by
    have hxy_sum : eps * x + eps * y ≤ 2.0001 * eps * x := by nlinarith
    dsimp only [y] at hpsiy_lb
    linarith
  have hhigher := higher_powers_le_ge_exp24 hx_exp24
  have hstrict : 2.0001 * eps * x < 0.99 * h := by
    have hu3_le : u ^ (3 : ℕ) ≤ c ^ (3 : ℕ) := pow_le_pow_left₀ hu_pos.le hu_lec 3
    have hcond_u : 2.0001 * eps * u ^ (3 : ℕ) < 0.99 := by
      have : 2.0001 * eps * u ^ (3 : ℕ) ≤ 2.0001 * eps * c ^ (3 : ℕ) :=
        mul_le_mul_of_nonneg_left hu3_le (by positivity)
      linarith
    dsimp only [h]
    rw [show 0.99 * (x / u ^ (3 : ℕ)) = (0.99 * x) / u ^ (3 : ℕ) by ring, lt_div_iff₀ hu3_pos]
    have hmul := mul_lt_mul_of_pos_right hcond_u hx_pos
    linarith
  apply hasPrimeInInterval_of_theta_lt
  linarith

theorem range_table8
    (htable8 : BKLNW.v2.table8_psi_bound_above)
    {x : ℝ} (hx_lo : Real.exp 24 ≤ x) (hx_hi : x ≤ Real.exp 24999) :
    IEANTN.HasPrimeInInterval x (x / (Real.log x) ^ (3 : ℝ)) := by
  by_cases h40 : x ≤ Real.exp 40
  · exact table8_interval htable8 (b := 24) (eps := 5.77556e-6) (c := 40)
      (List.getElem_mem (l := BKLNW.v1.table8) (n := 4) (by decide))
      (by omega) (by norm_num) (by norm_num) hx_lo h40
  · push Not at h40
    by_cases h200 : x ≤ Real.exp 200
    · exact table8_interval htable8 (b := 40) (eps := 1.93378e-8) (c := 200)
        (List.getElem_mem (l := BKLNW.v1.table8) (n := 8) (by decide))
        (by omega) (by norm_num) (by norm_num) h40.le h200
    · push Not at h200
      by_cases h6000 : x ≤ Real.exp 6000
      · exact table8_interval htable8 (b := 200) (eps := 2.18154e-12) (c := 6000)
          (List.getElem_mem (l := BKLNW.v1.table8) (n := 12) (by decide))
          (by omega) (by norm_num) (by norm_num) h200.le h6000
      · push Not at h6000
        exact table8_interval htable8 (b := 6000) (eps := 2.94288e-21) (c := 24999)
          (List.getElem_mem (l := BKLNW.v1.table8) (n := 30) (by decide))
          (by omega) (by norm_num) (by norm_num) h6000.le hx_hi

/-! ### Sub-range 3: `[e²⁴⁹⁹⁹, ∞)` via `FKS.v3.psi_classical_bound` -/

private theorem fks_err_le {t : ℝ}
    (hfks : FKS.v3.psi_classical_bound) (ht : Real.exp 24999 ≤ t) :
    |Chebyshev.psi t - t| ≤ (0.4 / (Real.log t) ^ (3 : ℕ)) * t := by
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 24999) ht
  have ht2 : (2 : ℝ) ≤ t := by
    have h1 : (2 : ℝ) ≤ Real.exp 24 := by linarith [exp_24_gt_110m]
    exact h1.trans ((Real.exp_le_exp.mpr (by norm_num : (24 : ℝ) ≤ 24999)).trans ht)
  have hlogt : (24999 : ℝ) ≤ Real.log t := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 24999) ht
  have hE := hfks t ht2
  unfold IEANTN.Eψ IEANTN.admissibleBound at hE
  rw [div_le_iff₀ ht_pos] at hE
  refine hE.trans (mul_le_mul_of_nonneg_right ?_ ht_pos.le)
  set R : ℝ := 5.5666305
  have hR_pos : 0 < R := by norm_num [R]
  set z := Real.log t / R
  have hz_pos : 0 < z := div_pos (by linarith) hR_pos
  set w := z ^ ((1 : ℝ) / 2)
  have hw_pos : 0 < w := Real.rpow_pos_of_pos hz_pos _
  have hw_sq : w ^ (2 : ℕ) = z := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le]
    norm_num
  have hw_cube : z ^ ((3 : ℝ) / 2) = w ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le]
    congr 1; norm_num
  have hw_ge67 : (67 : ℝ) ≤ w := by
    have hsq : (67 : ℝ) ^ (2 : ℕ) ≤ z := by
      dsimp only [z, R]
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 5.5666305)]
      linarith
    have h1 : (67 : ℝ) ^ (2 : ℕ) ≤ w ^ (2 : ℕ) := by rwa [hw_sq]
    nlinarith
  have hlogt_eq : Real.log t = R * w ^ (2 : ℕ) := by
    rw [hw_sq]; dsimp only [z]; field_simp [hR_pos.ne']
  rw [hw_cube, hlogt_eq]
  have hden_pos : 0 < (R * w ^ (2 : ℕ)) ^ (3 : ℕ) := by positivity
  rw [le_div_iff₀ hden_pos]
  have hexp18 : (2 * w) ^ (18 : ℕ) / ((18 : ℕ).factorial : ℝ) ≤ Real.exp (2 * w) :=
    pow_div_factorial_le_exp (2 * w) (by positivity) 18
  have hexp_inv : Real.exp (-2 * w) = (Real.exp (2 * w))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hexp_inv]
  have hgoal : 121.096 * w ^ (3 : ℕ) * (R * w ^ (2 : ℕ)) ^ (3 : ℕ) ≤ 0.4 * Real.exp (2 * w) := by
    have hw9_ge : (67 : ℝ) ^ (9 : ℕ) ≤ w ^ (9 : ℕ) := pow_le_pow_left₀ (by norm_num) hw_ge67 9
    have hpoly : 121.096 * w ^ (3 : ℕ) * (R * w ^ (2 : ℕ)) ^ (3 : ℕ) =
        (121.096 * R ^ (3 : ℕ)) * w ^ (9 : ℕ) := by ring
    have hrhs : 0.4 * ((2 * w) ^ (18 : ℕ) / ((18 : ℕ).factorial : ℝ)) =
        (0.4 * (2 : ℝ) ^ (18 : ℕ) / ((18 : ℕ).factorial : ℝ)) * w ^ (9 : ℕ) * w ^ (9 : ℕ) := by
      ring
    have hcoef : 121.096 * R ^ (3 : ℕ) ≤
        (0.4 * (2 : ℝ) ^ (18 : ℕ) / ((18 : ℕ).factorial : ℝ)) * (67 : ℝ) ^ (9 : ℕ) := by
      have h18 : (18 : ℕ).factorial = 6402373705728000 := by decide
      rw [h18]
      dsimp only [R]
      norm_num
    have hw9_nn : 0 ≤ w ^ (9 : ℕ) := by positivity
    have h1 : (121.096 * R ^ (3 : ℕ)) * w ^ (9 : ℕ) ≤
        (0.4 * (2 : ℝ) ^ (18 : ℕ) / ((18 : ℕ).factorial : ℝ)) * w ^ (9 : ℕ) * w ^ (9 : ℕ) := by
      have hconst_pos : 0 ≤ 0.4 * (2 : ℝ) ^ (18 : ℕ) / ((18 : ℕ).factorial : ℝ) := by positivity
      have hmid : (0.4 * (2 : ℝ) ^ (18 : ℕ) / ((18 : ℕ).factorial : ℝ)) * (67 : ℝ) ^ (9 : ℕ) ≤
          (0.4 * (2 : ℝ) ^ (18 : ℕ) / ((18 : ℕ).factorial : ℝ)) * w ^ (9 : ℕ) :=
        mul_le_mul_of_nonneg_left hw9_ge hconst_pos
      exact mul_le_mul_of_nonneg_right (hcoef.trans hmid) hw9_nn
    have h2 : 0.4 * ((2 * w) ^ (18 : ℕ) / ((18 : ℕ).factorial : ℝ)) ≤ 0.4 * Real.exp (2 * w) :=
      mul_le_mul_of_nonneg_left hexp18 (by norm_num)
    linarith
  have hexp_pos : 0 < Real.exp (2 * w) := Real.exp_pos _
  have hlhs_eq : 121.096 * w ^ (3 : ℕ) * (Real.exp (2 * w))⁻¹ * (R * w ^ (2 : ℕ)) ^ (3 : ℕ) =
      (121.096 * w ^ (3 : ℕ) * (R * w ^ (2 : ℕ)) ^ (3 : ℕ)) / Real.exp (2 * w) := by
    rw [div_eq_mul_inv]; ring
  rw [hlhs_eq, div_le_iff₀ hexp_pos]
  exact hgoal

theorem range_fks
    (hfks : FKS.v3.psi_classical_bound)
    {x : ℝ} (hx_lo : Real.exp 24999 ≤ x) :
    IEANTN.HasPrimeInInterval x (x / (Real.log x) ^ (3 : ℝ)) := by
  have hrpow : (Real.log x) ^ (3 : ℝ) = (Real.log x) ^ (3 : ℕ) := by
    simp
  rw [hrpow]
  set u := Real.log x
  set h := x / u ^ (3 : ℕ)
  set y := x + h
  have hx_exp24 : Real.exp 24 ≤ x :=
    (Real.exp_le_exp.mpr (by norm_num : (24 : ℝ) ≤ 24999)).trans hx_lo
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 24) hx_exp24
  have hu_ge24 : (24 : ℝ) ≤ u := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 24) hx_exp24
  have hu_pos : 0 < u := by linarith
  have hu3_pos : 0 < u ^ (3 : ℕ) := pow_pos hu_pos 3
  have hh_pos : 0 < h := div_pos hx_pos hu3_pos
  have hu3_ge : (13824 : ℝ) ≤ u ^ (3 : ℕ) := by
    have : (24 : ℝ) ^ (3 : ℕ) ≤ u ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hu_ge24 3
    linarith
  have hy_le : y ≤ 1.0001 * x := by
    have hh_le : h ≤ x / 13824 := div_le_div_of_nonneg_left hx_pos.le (by norm_num) hu3_ge
    dsimp only [y]; linarith
  have hxy : x ≤ y := by dsimp only [y]; linarith
  have hpsix := fks_err_le hfks hx_lo
  have hpsiy := fks_err_le hfks (hx_lo.trans hxy)
  have hlogy_ge : u ≤ Real.log y := Real.log_le_log hx_pos hxy
  have hinv_le : 0.4 / (Real.log y) ^ (3 : ℕ) ≤ 0.4 / u ^ (3 : ℕ) :=
    div_le_div_of_nonneg_left (by norm_num) hu3_pos (pow_le_pow_left₀ hu_pos.le hlogy_ge 3)
  have hpsiy' : |Chebyshev.psi y - y| ≤ (0.4 / u ^ (3 : ℕ)) * y :=
    hpsiy.trans (mul_le_mul_of_nonneg_right hinv_le (by linarith))
  have hpsix_ub : Chebyshev.psi x ≤ x + (0.4 / u ^ (3 : ℕ)) * x := by
    linarith [(abs_le.mp hpsix).2]
  have hpsiy_lb : y - (0.4 / u ^ (3 : ℕ)) * y ≤ Chebyshev.psi y := by
    linarith [(abs_le.mp hpsiy').1]
  have herr_sum : (0.4 / u ^ (3 : ℕ)) * x + (0.4 / u ^ (3 : ℕ)) * y ≤ 0.8001 * h := by
    have hmul : (0.4 / u ^ (3 : ℕ)) * (x + y) ≤ (0.4 / u ^ (3 : ℕ)) * (2.0001 * x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h1 : (0.4 / u ^ (3 : ℕ)) * (2.0001 * x) = 0.80004 * h := by dsimp only [h]; ring
    linarith
  have hhigher := higher_powers_le_ge_exp24 hx_exp24
  apply hasPrimeInInterval_of_theta_lt
  dsimp only [y] at hpsiy_lb
  linarith

/-! ### Combined large range `x ≥ 1.1 × 10⁸` -/

theorem large_range_bound
    (hbuthe : ButheNumerics.v1.eq_6_2)
    (htable8 : BKLNW.v2.table8_psi_bound_above)
    (hfks : FKS.v3.psi_classical_bound)
    {x : ℝ} (hx : 110000000 ≤ x) :
    IEANTN.HasPrimeInInterval x (x / (Real.log x) ^ (3 : ℝ)) := by
  by_cases h24 : x ≤ Real.exp 24
  · exact range_buthe hbuthe hx h24
  · push Not at h24
    by_cases h24999 : x ≤ Real.exp 24999
    · exact range_table8 htable8 h24.le h24999
    · push Not at h24999
      exact range_fks hfks h24999.le

end Dusart2018Prop54.LargeRange
