/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Shultsev
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Weighted Large Sieve Inequality with Individual Spacings

We prove the Montgomery–Vaughan weighted large sieve inequality with individual torus spacings
`δ r > 0` and constant `12 / 5`.
-/

namespace MontgomeryVaughan1973.v1.WeightedLargeSieve

open Real Finset

noncomputable section

/-! ### 1. Torus signed representative and Jordan sine bound -/

def centeredFract (x : ℝ) : ℝ :=
  x - ((⌊x + 1 / 2⌋ : ℤ) : ℝ)

lemma centeredFract_ge (x : ℝ) : -(1 / 2 : ℝ) ≤ centeredFract x := by
  unfold centeredFract
  have h := Int.floor_le (x + 1 / 2)
  linarith

lemma centeredFract_lt (x : ℝ) : centeredFract x < 1 / 2 := by
  unfold centeredFract
  have h := Int.lt_floor_add_one (x + 1 / 2)
  linarith

lemma abs_centeredFract_le (x : ℝ) : |centeredFract x| ≤ 1 / 2 := by
  rw [abs_le]
  exact ⟨centeredFract_ge x, le_of_lt (centeredFract_lt x)⟩

lemma neg_one_zpow_sq (k : ℤ) : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : (-1 : ℝ) ^ (m + m) = 1 := by
      rw [zpow_add₀ (by norm_num), ← sq]
      have : ((-1 : ℝ) ^ m) ^ 2 = ((-1 : ℝ) ^ (2 : ℕ)) ^ m := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      rw [this]; norm_num
    rw [h1]; norm_num
  · have h1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      rw [zpow_add₀ (by norm_num), zpow_one]
      have : (-1 : ℝ) ^ (2 * m) = ((-1 : ℝ) ^ (2 : ℤ)) ^ m := by
        rw [zpow_mul]
      rw [this]; norm_num
    rw [h1]; norm_num

lemma sin_pi_add_int_mul_pi_sq (y : ℝ) (k : ℤ) :
    Real.sin (Real.pi * (y + (k : ℝ))) ^ 2 = Real.sin (Real.pi * y) ^ 2 := by
  have h1 : Real.pi * (y + (k : ℝ)) = Real.pi * y + (k : ℝ) * Real.pi := by ring
  rw [h1, Real.sin_add_int_mul_pi]
  calc ((-1 : ℝ) ^ k * Real.sin (Real.pi * y)) ^ 2
      = ((-1 : ℝ) ^ k) ^ 2 * Real.sin (Real.pi * y) ^ 2 := by ring
    _ = Real.sin (Real.pi * y) ^ 2 := by rw [neg_one_zpow_sq, one_mul]

lemma four_mul_centeredFract_sq_le_sin_sq (x : ℝ) :
    4 * (centeredFract x) ^ 2 ≤ Real.sin (Real.pi * x) ^ 2 := by
  have hx : x = centeredFract x + ((⌊x + 1 / 2⌋ : ℤ) : ℝ) := by
    unfold centeredFract; ring
  conv_rhs => rw [hx, sin_pi_add_int_mul_pi_sq]
  have habs : |centeredFract x| ≤ 1 / 2 := abs_centeredFract_le x
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have harg : |Real.pi * centeredFract x| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hpi_pos]
    nlinarith
  have hj := Real.mul_abs_le_abs_sin harg
  rw [abs_mul, abs_of_pos hpi_pos] at hj
  have hj2 : 2 * |centeredFract x| ≤ |Real.sin (Real.pi * centeredFract x)| := by
    have hcancel : 2 / Real.pi * (Real.pi * |centeredFract x|) = 2 * |centeredFract x| := by
      field_simp [ne_of_gt hpi_pos]
    linarith
  have hsq : (2 * |centeredFract x|) ^ 2 ≤ |Real.sin (Real.pi * centeredFract x)| ^ 2 :=
    pow_le_pow_left₀ (by positivity) hj2 2
  have hA : (2 * |centeredFract x|) ^ 2 = 4 * (centeredFract x) ^ 2 := by
    calc (2 * |centeredFract x|) ^ 2 = 4 * |centeredFract x| ^ 2 := by ring
      _ = 4 * (centeredFract x) ^ 2 := by rw [sq_abs]
  have hB : |Real.sin (Real.pi * centeredFract x)| ^ 2 =
      Real.sin (Real.pi * centeredFract x) ^ 2 := sq_abs _
  linarith

/-! ### 2. One-sided midpoint telescoping sum -/

lemma sum_div_sq_le_inv_of_sep {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (u d : ι → ℝ) (a : ℝ) (ha : 0 < a)
    (hd_pos : ∀ s ∈ S, 0 < d s)
    (hu_lo : ∀ s ∈ S, a ≤ u s - d s / 2)
    (hsep : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → d s₁ ≤ |u s₁ - u s₂|) :
    ∑ s ∈ S, d s / (u s) ^ 2 ≤ 1 / a := by
  induction hn : S.card generalizing S a with
  | zero =>
    rw [Finset.card_eq_zero.mp hn, Finset.sum_empty]
    positivity
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨s₀, hs₀, hmin⟩ := S.exists_min_image u hne
    rw [← Finset.add_sum_erase S _ hs₀]
    have hd₀ : 0 < d s₀ := hd_pos s₀ hs₀
    have ha₀ : a ≤ u s₀ - d s₀ / 2 := hu_lo s₀ hs₀
    have hlo₀_pos : 0 < u s₀ - d s₀ / 2 := by linarith
    have hhi₀_pos : 0 < u s₀ + d s₀ / 2 := by linarith
    have hterm : d s₀ / (u s₀) ^ 2 ≤ 1 / a - 1 / (u s₀ + d s₀ / 2) := by
      have h1 : d s₀ / (u s₀) ^ 2 ≤ d s₀ / ((u s₀ - d s₀ / 2) * (u s₀ + d s₀ / 2)) := by
        apply div_le_div_of_nonneg_left (le_of_lt hd₀) (by positivity)
        nlinarith
      have h2 : 1 / (u s₀ - d s₀ / 2) - 1 / (u s₀ + d s₀ / 2) =
          d s₀ / ((u s₀ - d s₀ / 2) * (u s₀ + d s₀ / 2)) := by
        rw [div_sub_div _ _ (ne_of_gt hlo₀_pos) (ne_of_gt hhi₀_pos)]
        congr 1
        ring
      have h3 : 1 / (u s₀ - d s₀ / 2) ≤ 1 / a :=
        one_div_le_one_div_of_le ha ha₀
      linarith
    have hrest : ∑ s ∈ S.erase s₀, d s / (u s) ^ 2 ≤ 1 / (u s₀ + d s₀ / 2) := by
      apply ih (S.erase s₀) (u s₀ + d s₀ / 2) hhi₀_pos
      · intro s hs; exact hd_pos s (Finset.mem_of_mem_erase hs)
      · intro s hs
        have hmem : s ∈ S := Finset.mem_of_mem_erase hs
        have hne_s : s ≠ s₀ := Finset.ne_of_mem_erase hs
        have hle : u s₀ ≤ u s := hmin s hmem
        have hds : d s ≤ |u s - u s₀| := hsep s hmem s₀ hs₀ hne_s
        have hds₀ : d s₀ ≤ |u s₀ - u s| := hsep s₀ hs₀ s hmem hne_s.symm
        rw [abs_of_nonneg (by linarith)] at hds
        rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hds₀
        linarith
      · intro s₁ hs₁ s₂ hs₂ h12
        exact hsep s₁ (Finset.mem_of_mem_erase hs₁) s₂ (Finset.mem_of_mem_erase hs₂) h12
      · have hcard := Finset.card_erase_of_mem hs₀
        omega
    linarith

lemma one_sided_weighted_sum_le {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (u d : ι → ℝ) (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hd_pos : ∀ s ∈ S, 0 < d s)
    (hu_δ : ∀ s ∈ S, δ₀ ≤ u s)
    (hu_d : ∀ s ∈ S, d s ≤ u s)
    (hsep : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → d s₁ ≤ |u s₁ - u s₂|) :
    δ₀ * ∑ s ∈ S, d s / (u s) ^ 2 ≤ 5 / 3 := by
  by_cases hne : S.Nonempty
  · obtain ⟨s₀, hs₀, hmin⟩ := S.exists_min_image u hne
    rw [← Finset.add_sum_erase S _ hs₀, mul_add]
    have hd₀ : 0 < d s₀ := hd_pos s₀ hs₀
    have hu₀_ge : δ₀ ≤ u s₀ := hu_δ s₀ hs₀
    have hd₀_le : d s₀ ≤ u s₀ := hu_d s₀ hs₀
    have hu₀_pos : 0 < u s₀ := by linarith
    have ha_pos : 0 < u s₀ + d s₀ / 2 := by linarith
    have htail : ∑ s ∈ S.erase s₀, d s / (u s) ^ 2 ≤ 1 / (u s₀ + d s₀ / 2) := by
      apply sum_div_sq_le_inv_of_sep (S.erase s₀) u d (u s₀ + d s₀ / 2) ha_pos
      · intro s hs; exact hd_pos s (Finset.mem_of_mem_erase hs)
      · intro s hs
        have hmem := Finset.mem_of_mem_erase hs
        have hne_s := Finset.ne_of_mem_erase hs
        have hle : u s₀ ≤ u s := hmin s hmem
        have h1 : d s ≤ |u s - u s₀| := hsep s hmem s₀ hs₀ hne_s
        have h2 : d s₀ ≤ |u s₀ - u s| := hsep s₀ hs₀ s hmem hne_s.symm
        rw [abs_of_nonneg (by linarith)] at h1
        rw [abs_sub_comm, abs_of_nonneg (by linarith)] at h2
        linarith
      · intro s₁ hs₁ s₂ hs₂ h12
        exact hsep s₁ (Finset.mem_of_mem_erase hs₁) s₂ (Finset.mem_of_mem_erase hs₂) h12
    have hmul_tail : δ₀ * ∑ s ∈ S.erase s₀, d s / (u s) ^ 2 ≤ δ₀ / (u s₀ + d s₀ / 2) := by
      have := mul_le_mul_of_nonneg_left htail (le_of_lt hδ₀)
      simpa [div_eq_mul_inv] using this
    have hcomb : δ₀ * (d s₀ / (u s₀) ^ 2) + δ₀ / (u s₀ + d s₀ / 2) ≤ 5 / 3 := by
      have h1 : δ₀ * (d s₀ / (u s₀) ^ 2) ≤ u s₀ * (d s₀ / (u s₀) ^ 2) :=
        mul_le_mul_of_nonneg_right hu₀_ge (by positivity)
      have h2 : δ₀ / (u s₀ + d s₀ / 2) ≤ u s₀ / (u s₀ + d s₀ / 2) :=
        div_le_div_of_nonneg_right hu₀_ge (by positivity)
      have hden : 0 < 3 * (u s₀) ^ 2 * (u s₀ + d s₀ / 2) := by positivity
      have h3 : u s₀ * (d s₀ / (u s₀) ^ 2) + u s₀ / (u s₀ + d s₀ / 2) ≤ 5 / 3 := by
        rw [← mul_le_mul_iff_of_pos_right hden]
        have heq1 : (u s₀ * (d s₀ / (u s₀) ^ 2) + u s₀ / (u s₀ + d s₀ / 2)) *
            (3 * (u s₀) ^ 2 * (u s₀ + d s₀ / 2)) =
            3 * u s₀ * d s₀ * (u s₀ + d s₀ / 2) + 3 * (u s₀) ^ 3 := by
          field_simp [ne_of_gt hu₀_pos, ne_of_gt ha_pos]
        have heq2 : (5 / 3 : ℝ) * (3 * (u s₀) ^ 2 * (u s₀ + d s₀ / 2)) =
            5 * (u s₀) ^ 2 * (u s₀ + d s₀ / 2) := by ring
        rw [heq1, heq2]
        have hfactor : 5 * (u s₀) ^ 2 * (u s₀ + d s₀ / 2) -
            (3 * u s₀ * d s₀ * (u s₀ + d s₀ / 2) + 3 * (u s₀) ^ 3) =
            (1 / 2 : ℝ) * u s₀ * (u s₀ - d s₀) * (4 * u s₀ + 3 * d s₀) := by ring
        have hnn : 0 ≤ (1 / 2 : ℝ) * u s₀ * (u s₀ - d s₀) * (4 * u s₀ + 3 * d s₀) :=
          mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hd₀_le)) (by positivity)
        linarith
      linarith
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, mul_zero]
    norm_num

/-! ### 2B. Sharp `1 / (9 u²) + 1` sine bound and circle spacing sum `≤ 1 - δ r` -/

lemma inv_sin_sq_le_nine_inv_add_one {x : ℝ} (hcf : centeredFract x ≠ 0) :
    1 / Real.sin (Real.pi * x) ^ 2 ≤ 1 / (9 * (centeredFract x) ^ 2) + 1 := by
  have hx : x = centeredFract x + ((⌊x + 1 / 2⌋ : ℤ) : ℝ) := by
    unfold centeredFract; ring
  have hper : Real.sin (Real.pi * x) ^ 2 = Real.sin (Real.pi * centeredFract x) ^ 2 := by
    conv_lhs => rw [hx, sin_pi_add_int_mul_pi_sq]
  rw [hper]
  set u : ℝ := |centeredFract x| with hu_def
  have hu_pos : 0 < u := abs_pos.mpr hcf
  have hu_le : u ≤ 1 / 2 := abs_centeredFract_le x
  have hu_sq : u ^ 2 = (centeredFract x) ^ 2 := sq_abs _
  have hsin_abs : Real.sin (Real.pi * centeredFract x) ^ 2 = Real.sin (Real.pi * u) ^ 2 := by
    rcases le_or_gt 0 (centeredFract x) with hnn | hneg
    · rw [hu_def, abs_of_nonneg hnn]
    · rw [hu_def, abs_of_neg hneg, show Real.pi * -centeredFract x = -(Real.pi * centeredFract x) by ring,
        Real.sin_neg, neg_sq]
  rw [← hu_sq, hsin_abs]
  have hpi_lo : (314 / 100 : ℝ) < Real.pi := by
    simpa [ show (3.14 : ℝ) = 314 / 100 by norm_num ] using Real.pi_gt_d2
  have hpi_hi : Real.pi < (315 / 100 : ℝ) := by
    simpa [ show (3.15 : ℝ) = 315 / 100 by norm_num ] using Real.pi_lt_d2
  have hpu_pos : 0 < Real.pi * u := mul_pos Real.pi_pos hu_pos
  have hpu_hi : Real.pi * u < 2 := by
    calc Real.pi * u ≤ Real.pi * (1 / 2) := mul_le_mul_of_nonneg_left hu_le (le_of_lt Real.pi_pos)
      _ < (315 / 100) * (1 / 2) := by linarith
      _ < 2 := by norm_num
  have hcub := Real.sin_ge_sub_cube (le_of_lt hpu_pos)
  have hpoly_pos : 0 < Real.pi * u - (Real.pi * u) ^ 3 / 6 := by
    have hsq_lt : (Real.pi * u) ^ 2 < 4 := by nlinarith
    have hfac : Real.pi * u - (Real.pi * u) ^ 3 / 6 =
        (Real.pi * u) * (1 - (Real.pi * u) ^ 2 / 6) := by ring
    rw [hfac]
    exact mul_pos hpu_pos (by linarith)
  have hsin_pos : 0 < Real.sin (Real.pi * u) := lt_of_lt_of_le hpoly_pos hcub
  have hsin_sq_ge : (Real.pi * u - (Real.pi * u) ^ 3 / 6) ^ 2 ≤ Real.sin (Real.pi * u) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hpoly_pos) hcub 2
  have hmain : 9 * u ^ 2 ≤ (1 + 9 * u ^ 2) * Real.sin (Real.pi * u) ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsin_sq_ge (by positivity))
    set t : ℝ := u ^ 2 with ht_def
    have ht_nn : 0 ≤ t := sq_nonneg u
    have ht_le : t ≤ 1 / 4 := by
      rw [ht_def]
      calc u ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt hu_pos) hu_le 2
        _ = 1 / 4 := by norm_num
    have hfactor : (1 + 9 * t) * (Real.pi * u - (Real.pi * u) ^ 3 / 6) ^ 2 =
        t * ((1 + 9 * t) * Real.pi ^ 2 * (1 - Real.pi ^ 2 * t / 6) ^ 2) := by
      rw [ht_def]; ring
    rw [hfactor]
    suffices h1 : 9 ≤ (1 + 9 * t) * Real.pi ^ 2 * (1 - Real.pi ^ 2 * t / 6) ^ 2 by
      have hm := mul_le_mul_of_nonneg_left h1 ht_nn
      linarith
    have hP_lo : (157 / 50 : ℝ) ^ 2 ≤ Real.pi ^ 2 := by
      have : (157 / 50 : ℝ) ≤ Real.pi := by linarith
      exact pow_le_pow_left₀ (by norm_num) this 2
    have hP_hi : Real.pi ^ 2 ≤ (63 / 20 : ℝ) ^ 2 := by
      have : Real.pi ≤ (63 / 20 : ℝ) := by linarith
      exact pow_le_pow_left₀ (le_of_lt Real.pi_pos) this 2
    have hbase_ge : 1 - (83 / 50 : ℝ) * t ≤ 1 - Real.pi ^ 2 * t / 6 := by
      have hcoef : Real.pi ^ 2 / 6 ≤ (83 / 50 : ℝ) := by linarith
      have hm := mul_le_mul_of_nonneg_right hcoef ht_nn
      linarith
    have hbase_nn : 0 ≤ 1 - (83 / 50 : ℝ) * t := by linarith
    have hsq_ge : (1 - (83 / 50 : ℝ) * t) ^ 2 ≤ (1 - Real.pi ^ 2 * t / 6) ^ 2 :=
      pow_le_pow_left₀ hbase_nn hbase_ge 2
    -- Bernstein decomposition on [0, 1/4] with r = 1 - 4*t >= 0 and s = 4*t >= 0
    have hbern : (1 : ℝ) ≤ (1 + 9 * t) * (1 - (83 / 50 : ℝ) * t) ^ 2 := by
      let r_b : ℝ := 1 - 4 * t
      let s_b : ℝ := 4 * t
      have hr_nn : 0 ≤ r_b := by dsimp [r_b]; linarith
      have hs_nn : 0 ≤ s_b := by dsimp [s_b]; linarith
      have hid : (1 + 9 * t) * (1 - (83 / 50 : ℝ) * t) ^ 2 - 1 =
          (71 / 50 : ℝ) * r_b ^ 2 * s_b + (45789 / 40000 : ℝ) * r_b * s_b ^ 2 +
          (17957 / 160000 : ℝ) * s_b ^ 3 := by
        dsimp [r_b, s_b]; ring
      have hdiff_nn : 0 ≤ (1 + 9 * t) * (1 - (83 / 50 : ℝ) * t) ^ 2 - 1 := by
        rw [hid]; positivity
      linarith
    calc (9 : ℝ) ≤ (157 / 50 : ℝ) ^ 2 * 1 := by norm_num
      _ ≤ (157 / 50 : ℝ) ^ 2 * ((1 + 9 * t) * (1 - (83 / 50 : ℝ) * t) ^ 2) :=
          mul_le_mul_of_nonneg_left hbern (by norm_num)
      _ ≤ Real.pi ^ 2 * ((1 + 9 * t) * (1 - (83 / 50 : ℝ) * t) ^ 2) :=
          mul_le_mul_of_nonneg_right hP_lo (by positivity)
      _ = (1 + 9 * t) * Real.pi ^ 2 * (1 - (83 / 50 : ℝ) * t) ^ 2 := by ring
      _ ≤ (1 + 9 * t) * Real.pi ^ 2 * (1 - Real.pi ^ 2 * t / 6) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_ge (by positivity)
  have hden_pos : 0 < (9 * u ^ 2) * Real.sin (Real.pi * u) ^ 2 := by positivity
  rw [← mul_le_mul_iff_of_pos_right hden_pos]
  have hL : (1 / Real.sin (Real.pi * u) ^ 2) * ((9 * u ^ 2) * Real.sin (Real.pi * u) ^ 2) =
      9 * u ^ 2 := by field_simp [ne_of_gt (sq_pos_of_pos hsin_pos)]
  have hR : (1 / (9 * u ^ 2) + 1) * ((9 * u ^ 2) * Real.sin (Real.pi * u) ^ 2) =
      (1 + 9 * u ^ 2) * Real.sin (Real.pi * u) ^ 2 := by
    field_simp [ne_of_gt hu_pos]
  rw [hL, hR]
  exact hmain

lemma sum_weights_le_interval {ι : Type*} [DecidableEq ι]
    (T : Finset ι) (g d : ι → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hlo : ∀ s ∈ T, a + d s / 2 ≤ g s)
    (hhi : ∀ s ∈ T, g s + d s / 2 ≤ b)
    (hsep : ∀ s₁ ∈ T, ∀ s₂ ∈ T, s₁ ≠ s₂ → (d s₁ + d s₂) / 2 ≤ |g s₁ - g s₂|) :
    ∑ s ∈ T, d s ≤ b - a := by
  induction hn : T.card generalizing T a with
  | zero =>
    rw [Finset.card_eq_zero.mp hn, Finset.sum_empty]
    linarith
  | succ k ih =>
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨s₀, hs₀, hmin⟩ := T.exists_min_image g hne
    rw [← Finset.add_sum_erase T _ hs₀]
    have ha₀ : a + d s₀ / 2 ≤ g s₀ := hlo s₀ hs₀
    have hb₀ : g s₀ + d s₀ / 2 ≤ b := hhi s₀ hs₀
    have hrest : ∑ s ∈ T.erase s₀, d s ≤ b - (g s₀ + d s₀ / 2) := by
      apply ih (T.erase s₀) (g s₀ + d s₀ / 2) hb₀
      · intro s hs
        have hmem := Finset.mem_of_mem_erase hs
        have hne_s := Finset.ne_of_mem_erase hs
        have hle : g s₀ ≤ g s := hmin s hmem
        have h1 := hsep s hmem s₀ hs₀ hne_s
        rw [abs_of_nonneg (by linarith)] at h1
        linarith
      · intro s hs; exact hhi s (Finset.mem_of_mem_erase hs)
      · intro s₁ hs₁ s₂ hs₂ h12
        exact hsep s₁ (Finset.mem_of_mem_erase hs₁) s₂ (Finset.mem_of_mem_erase hs₂) h12
      · have hcard := Finset.card_erase_of_mem hs₀
        omega
    linarith

lemma delta_mul_sum_erase_le_quarter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α δ : ι → ℝ) (hδ_pos : ∀ r, 0 < δ r)
    (hsep : ∀ r s, r ≠ s → ∀ k : ℤ, δ r ≤ |α r - α s - (k : ℝ)|)
    (r : ι) :
    δ r * ∑ s ∈ Finset.univ.erase r, δ s ≤ 1 / 4 := by
  set T := Finset.univ.erase r
  by_cases hne : T.Nonempty
  · obtain ⟨s₁, hs₁⟩ := hne
    have hrs₁ : r ≠ s₁ := (Finset.ne_of_mem_erase hs₁).symm
    have hδr_half : δ r ≤ 1 / 2 := by
      have hk := hsep r s₁ hrs₁ (⌊α r - α s₁ + 1 / 2⌋ : ℤ)
      exact le_trans hk (abs_centeredFract_le _)
    let g : ι → ℝ := fun s => Int.fract (α s - α r)
    have hsum_le : ∑ s ∈ T, δ s ≤ (1 - δ r / 2) - (δ r / 2) := by
      apply sum_weights_le_interval T g δ (δ r / 2) (1 - δ r / 2) (by linarith)
      · intro s hs
        have hsr : s ≠ r := Finset.ne_of_mem_erase hs
        have h1 := hsep s r hsr (⌊α s - α r⌋ : ℤ)
        have h2 := hsep r s hsr.symm (-(⌊α s - α r⌋ : ℤ))
        have hg_nn : 0 ≤ g s := Int.fract_nonneg _
        have heq1 : α s - α r - ((⌊α s - α r⌋ : ℤ) : ℝ) = g s := rfl
        have heq2 : α r - α s - ((-(⌊α s - α r⌋ : ℤ) : ℤ) : ℝ) = -g s := by
          dsimp only [g, Int.fract]; push_cast; ring
        rw [heq1, abs_of_nonneg hg_nn] at h1
        rw [heq2, abs_neg, abs_of_nonneg hg_nn] at h2
        linarith
      · intro s hs
        have hsr : s ≠ r := Finset.ne_of_mem_erase hs
        have h1 := hsep s r hsr ((⌊α s - α r⌋ : ℤ) + 1)
        have h2 := hsep r s hsr.symm (-((⌊α s - α r⌋ : ℤ) + 1))
        have hg_lt : g s < 1 := Int.fract_lt_one _
        have heq1 : α s - α r - (((⌊α s - α r⌋ : ℤ) + 1 : ℤ) : ℝ) = g s - 1 := by
          dsimp only [g, Int.fract]; push_cast; ring
        have heq2 : α r - α s - ((-((⌊α s - α r⌋ : ℤ) + 1) : ℤ) : ℝ) = 1 - g s := by
          dsimp only [g, Int.fract]; push_cast; ring
        rw [heq1, abs_of_neg (by linarith)] at h1
        rw [heq2, abs_of_pos (by linarith)] at h2
        linarith
      · intro s₁ _ s₂ _ h12
        let k_diff : ℤ := (⌊α s₁ - α r⌋ : ℤ) - (⌊α s₂ - α r⌋ : ℤ)
        have h1 := hsep s₁ s₂ h12 k_diff
        have h2 := hsep s₂ s₁ h12.symm (-k_diff)
        have heq1 : α s₁ - α s₂ - (k_diff : ℝ) = g s₁ - g s₂ := by
          dsimp only [g, Int.fract, k_diff]; push_cast; ring
        have heq2 : α s₂ - α s₁ - ((-k_diff : ℤ) : ℝ) = -(g s₁ - g s₂) := by
          dsimp only [g, Int.fract, k_diff]; push_cast; ring
        rw [heq1] at h1
        rw [heq2, abs_neg] at h2
        linarith
    have hm := mul_le_mul_of_nonneg_left hsum_le (le_of_lt (hδ_pos r))
    nlinarith [sq_nonneg (δ r - 1 / 2)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, mul_zero]
    norm_num

/-! ### 3. Two-sided torus sine sums (`c₂ = 5/6` and `c₄ = 5/24`) -/

lemma sin_pi_diff_ne_zero {ι : Type*}
    (α δ : ι → ℝ) (hδ_pos : ∀ r, 0 < δ r)
    (hsep : ∀ r s, r ≠ s → ∀ k : ℤ, δ r ≤ |α r - α s - (k : ℝ)|)
    {r s : ι} (hrs : r ≠ s) :
    Real.sin (Real.pi * (α r - α s)) ≠ 0 := by
  intro h0
  have hsq : Real.sin (Real.pi * (α r - α s)) ^ 2 = 0 := by rw [h0]; norm_num
  have hge := four_mul_centeredFract_sq_le_sin_sq (α r - α s)
  have hk := hsep r s hrs (⌊α r - α s + 1 / 2⌋ : ℤ)
  have hdr := hδ_pos r
  have hcf_pos : 0 < |centeredFract (α r - α s)| := lt_of_lt_of_le hdr hk
  have hcf_sq : 0 < (centeredFract (α r - α s)) ^ 2 := by
    rw [← sq_abs]; positivity
  linarith

lemma two_sided_sin_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α δ : ι → ℝ) (hδ_pos : ∀ r, 0 < δ r)
    (hsep : ∀ r s, r ≠ s → ∀ k : ℤ, δ r ≤ |α r - α s - (k : ℝ)|)
    (r : ι) :
    δ r * ∑ s ∈ Finset.univ.erase r, δ s / Real.sin (Real.pi * (α r - α s)) ^ 2 ≤ 67 / 108 := by
  let S₀ := Finset.univ.erase r
  let f : ι → ℝ := fun s => centeredFract (α s - α r)
  have hf_ne : ∀ s ∈ S₀, f s ≠ 0 := by
    intro s hs hzero
    have hne : s ≠ r := Finset.ne_of_mem_erase hs
    have hge : δ s ≤ |f s| := by
      unfold f centeredFract
      exact hsep s r hne _
    rw [hzero, abs_zero] at hge
    linarith [hδ_pos s]
  have hstep1 : ∑ s ∈ S₀, δ s / Real.sin (Real.pi * (α r - α s)) ^ 2 ≤
      (1 / 9 : ℝ) * (∑ s ∈ S₀, δ s / (f s) ^ 2) + ∑ s ∈ S₀, δ s := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro s hs
    have hneg : Real.sin (Real.pi * (α r - α s)) ^ 2 = Real.sin (Real.pi * (α s - α r)) ^ 2 := by
      have : Real.pi * (α r - α s) = -(Real.pi * (α s - α r)) := by ring
      rw [this, Real.sin_neg, neg_sq]
    rw [hneg]
    have hinv := inv_sin_sq_le_nine_inv_add_one (hf_ne s hs)
    have hm := mul_le_mul_of_nonneg_left hinv (le_of_lt (hδ_pos s))
    calc δ s / Real.sin (Real.pi * (α s - α r)) ^ 2
        = δ s * (1 / Real.sin (Real.pi * (α s - α r)) ^ 2) := by ring
      _ ≤ δ s * (1 / (9 * (f s) ^ 2) + 1) := hm
      _ = (1 / 9 : ℝ) * (δ s / (f s) ^ 2) + δ s := by ring
  let S_pos := S₀.filter (fun s => 0 < f s)
  let S_neg := S₀.filter (fun s => f s < 0)
  have hunion : S₀ = S_pos ∪ S_neg := by
    ext s
    simp only [S_pos, S_neg, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hs
      rcases lt_trichotomy (f s) 0 with hlt | heq | hgt
      · exact Or.inr ⟨hs, hlt⟩
      · exact (hf_ne s hs heq).elim
      · exact Or.inl ⟨hs, hgt⟩
    · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
  have hdisj : Disjoint S_pos S_neg := by
    rw [Finset.disjoint_filter]
    intro s _ h1 h2; linarith
  have hpos_le : δ r * ∑ s ∈ S_pos, δ s / (f s) ^ 2 ≤ 5 / 3 := by
    apply one_sided_weighted_sum_le S_pos f δ (δ r) (hδ_pos r)
    · intro s _; exact hδ_pos s
    · intro s hs
      have hs_mem := (Finset.mem_filter.mp hs).1
      have hs_pos := (Finset.mem_filter.mp hs).2
      have hne : r ≠ s := (Finset.ne_of_mem_erase hs_mem).symm
      have hk := hsep r s hne (-(⌊α s - α r + 1 / 2⌋ : ℤ))
      have heq : α r - α s - ((-(⌊α s - α r + 1 / 2⌋ : ℤ) : ℤ) : ℝ) = -f s := by
        unfold f centeredFract; push_cast; ring
      rw [heq, abs_neg, abs_of_pos hs_pos] at hk
      exact hk
    · intro s hs
      have hs_mem := (Finset.mem_filter.mp hs).1
      have hs_pos := (Finset.mem_filter.mp hs).2
      have hk := hsep s r (Finset.ne_of_mem_erase hs_mem) (⌊α s - α r + 1 / 2⌋ : ℤ)
      rw [show α s - α r - ((⌊α s - α r + 1 / 2⌋ : ℤ) : ℝ) = f s from rfl,
        abs_of_pos hs_pos] at hk
      exact hk
    · intro s₁ _ s₂ _ h12
      have hk := hsep s₁ s₂ h12 ((⌊α s₁ - α r + 1 / 2⌋ : ℤ) - (⌊α s₂ - α r + 1 / 2⌋ : ℤ))
      have heq : α s₁ - α s₂ - (((⌊α s₁ - α r + 1 / 2⌋ : ℤ) - (⌊α s₂ - α r + 1 / 2⌋ : ℤ) : ℤ) : ℝ) =
          f s₁ - f s₂ := by
        unfold f centeredFract; push_cast; ring
      rw [heq] at hk
      exact hk
  have hneg_le : δ r * ∑ s ∈ S_neg, δ s / (-f s) ^ 2 ≤ 5 / 3 := by
    apply one_sided_weighted_sum_le S_neg (fun s => -f s) δ (δ r) (hδ_pos r)
    · intro s _; exact hδ_pos s
    · intro s hs
      have hs_mem := (Finset.mem_filter.mp hs).1
      have hs_neg := (Finset.mem_filter.mp hs).2
      have hne : r ≠ s := (Finset.ne_of_mem_erase hs_mem).symm
      have hk := hsep r s hne (-(⌊α s - α r + 1 / 2⌋ : ℤ))
      have heq : α r - α s - ((-(⌊α s - α r + 1 / 2⌋ : ℤ) : ℤ) : ℝ) = -f s := by
        unfold f centeredFract; push_cast; ring
      rw [heq, abs_of_pos (by linarith)] at hk
      exact hk
    · intro s hs
      have hs_mem := (Finset.mem_filter.mp hs).1
      have hs_neg := (Finset.mem_filter.mp hs).2
      have hk := hsep s r (Finset.ne_of_mem_erase hs_mem) (⌊α s - α r + 1 / 2⌋ : ℤ)
      rw [show α s - α r - ((⌊α s - α r + 1 / 2⌋ : ℤ) : ℝ) = f s from rfl,
        abs_of_neg hs_neg] at hk
      exact hk
    · intro s₁ _ s₂ _ h12
      have hk := hsep s₁ s₂ h12 ((⌊α s₁ - α r + 1 / 2⌋ : ℤ) - (⌊α s₂ - α r + 1 / 2⌋ : ℤ))
      have heq : α s₁ - α s₂ - (((⌊α s₁ - α r + 1 / 2⌋ : ℤ) - (⌊α s₂ - α r + 1 / 2⌋ : ℤ) : ℤ) : ℝ) =
          f s₁ - f s₂ := by
        unfold f centeredFract; push_cast; ring
      rw [heq] at hk
      have habs : |(-f s₁) - (-f s₂)| = |f s₁ - f s₂| := by
        rw [show (-f s₁) - (-f s₂) = -(f s₁ - f s₂) by ring, abs_neg]
      rw [habs]
      exact hk
  have hneg_sq : ∑ s ∈ S_neg, δ s / (f s) ^ 2 = ∑ s ∈ S_neg, δ s / (-f s) ^ 2 := by
    apply Finset.sum_congr rfl; intro s _; rw [neg_sq]
  have hsplit : ∑ s ∈ S₀, δ s / (f s) ^ 2 =
      (∑ s ∈ S_pos, δ s / (f s) ^ 2) + ∑ s ∈ S_neg, δ s / (-f s) ^ 2 := by
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj, hneg_sq]
  have hmul := mul_le_mul_of_nonneg_left hstep1 (le_of_lt (hδ_pos r))
  have hcirc : δ r * ∑ s ∈ S₀, δ s ≤ 1 / 4 := delta_mul_sum_erase_le_quarter α δ hδ_pos hsep r
  change δ r * ∑ s ∈ S₀, δ s / Real.sin (Real.pi * (α r - α s)) ^ 2 ≤ 67 / 108
  rw [hsplit] at hmul
  linarith

lemma sin_sq_ge_four_delta_sq {ι : Type*}
    (α δ : ι → ℝ) (hδ_pos : ∀ r, 0 < δ r)
    (hsep : ∀ r s, r ≠ s → ∀ k : ℤ, δ r ≤ |α r - α s - (k : ℝ)|)
    {r s : ι} (hrs : r ≠ s) :
    4 * (δ r) ^ 2 ≤ Real.sin (Real.pi * (α r - α s)) ^ 2 := by
  have h1 := four_mul_centeredFract_sq_le_sin_sq (α r - α s)
  have hk := hsep r s hrs (⌊α r - α s + 1 / 2⌋ : ℤ)
  have hsq : (δ r) ^ 2 ≤ |centeredFract (α r - α s)| ^ 2 :=
    pow_le_pow_left₀ (le_of_lt (hδ_pos r)) hk 2
  rw [sq_abs] at hsq
  linarith

lemma two_sided_sin_pow_four_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α δ : ι → ℝ) (hδ_pos : ∀ r, 0 < δ r)
    (hsep : ∀ r s, r ≠ s → ∀ k : ℤ, δ r ≤ |α r - α s - (k : ℝ)|)
    (r : ι) :
    (δ r) ^ 3 * ∑ s ∈ Finset.univ.erase r, δ s / Real.sin (Real.pi * (α r - α s)) ^ 4 ≤ 67 / 432 := by
  have hbase := two_sided_sin_sq_le α δ hδ_pos hsep r
  have hle : ∑ s ∈ Finset.univ.erase r, δ s / Real.sin (Real.pi * (α r - α s)) ^ 4 ≤
      (1 / (4 * (δ r) ^ 2)) *
        ∑ s ∈ Finset.univ.erase r, δ s / Real.sin (Real.pi * (α r - α s)) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s hs
    have hrs : r ≠ s := (Finset.ne_of_mem_erase hs).symm
    have hsin2 : 4 * (δ r) ^ 2 ≤ Real.sin (Real.pi * (α r - α s)) ^ 2 :=
      sin_sq_ge_four_delta_sq α δ hδ_pos hsep hrs
    have hsin2_pos : 0 < Real.sin (Real.pi * (α r - α s)) ^ 2 := by
      have := hδ_pos r; nlinarith
    have hpow4 : Real.sin (Real.pi * (α r - α s)) ^ 4 =
        Real.sin (Real.pi * (α r - α s)) ^ 2 * Real.sin (Real.pi * (α r - α s)) ^ 2 := by ring
    rw [hpow4]
    have hd : δ s / (Real.sin (Real.pi * (α r - α s)) ^ 2 * Real.sin (Real.pi * (α r - α s)) ^ 2) ≤
        δ s / (4 * (δ r) ^ 2 * Real.sin (Real.pi * (α r - α s)) ^ 2) := by
      apply div_le_div_of_nonneg_left (le_of_lt (hδ_pos s))
      · have := hδ_pos r; positivity
      · exact mul_le_mul_of_nonneg_right hsin2 (le_of_lt hsin2_pos)
    calc δ s / (Real.sin (Real.pi * (α r - α s)) ^ 2 * Real.sin (Real.pi * (α r - α s)) ^ 2)
        ≤ δ s / (4 * (δ r) ^ 2 * Real.sin (Real.pi * (α r - α s)) ^ 2) := hd
      _ = 1 / (4 * (δ r) ^ 2) * (δ s / Real.sin (Real.pi * (α r - α s)) ^ 2) := by ring
  have hmul := mul_le_mul_of_nonneg_left hle (by have := hδ_pos r; positivity : 0 ≤ (δ r) ^ 3)
  have hsimp : (δ r) ^ 3 * (1 / (4 * (δ r) ^ 2) *
      ∑ s ∈ Finset.univ.erase r, δ s / Real.sin (Real.pi * (α r - α s)) ^ 2) =
      (1 / 4 : ℝ) * (δ r * ∑ s ∈ Finset.univ.erase r, δ s / Real.sin (Real.pi * (α r - α s)) ^ 2) := by
    have hdr : δ r ≠ 0 := ne_of_gt (hδ_pos r)
    field_simp [hdr]
  linarith

/-! ### 4. Self-bounding quadratic estimate and skew-symmetric torus operator norm `≤ 3` -/

lemma one_div_sin_mul_sin {A B : ℝ} (hA : Real.sin A ≠ 0) (hB : Real.sin B ≠ 0)
    (hBA : Real.sin (B - A) ≠ 0) :
    1 / (Real.sin A * Real.sin B) =
      (1 / Real.sin (B - A)) * (Real.cos A / Real.sin A - Real.cos B / Real.sin B) := by
  rw [div_sub_div _ _ hA hB]
  have hsub : Real.cos A * Real.sin B - Real.sin A * Real.cos B = Real.sin (B - A) := by
    rw [Real.sin_sub]; ring
  rw [hsub]
  field_simp [hA, hB, hBA]

lemma inv_sin_sq_mul_sin_sq_le {x y z : ℝ}
    (h1 : Real.sin (Real.pi * (z - x)) ≠ 0)
    (h2 : Real.sin (Real.pi * (z - y)) ≠ 0)
    (h3 : Real.sin (Real.pi * (x - y)) ≠ 0) :
    1 / (Real.sin (Real.pi * (z - x)) ^ 2 * Real.sin (Real.pi * (z - y)) ^ 2) ≤
      (2 / Real.sin (Real.pi * (x - y)) ^ 2) *
        (1 / Real.sin (Real.pi * (z - x)) ^ 2 + 1 / Real.sin (Real.pi * (z - y)) ^ 2) := by
  have hadd : Real.pi * (x - y) = Real.pi * (x - z) + Real.pi * (z - y) := by ring
  have hsin_le : |Real.sin (Real.pi * (x - y))| ≤
      |Real.sin (Real.pi * (z - x))| + |Real.sin (Real.pi * (z - y))| := by
    rw [hadd, Real.sin_add]
    have htri := abs_add_le (Real.sin (Real.pi * (x - z)) * Real.cos (Real.pi * (z - y)))
      (Real.cos (Real.pi * (x - z)) * Real.sin (Real.pi * (z - y)))
    rw [abs_mul, abs_mul] at htri
    have hc1 : |Real.cos (Real.pi * (z - y))| ≤ 1 := Real.abs_cos_le_one _
    have hc2 : |Real.cos (Real.pi * (x - z))| ≤ 1 := Real.abs_cos_le_one _
    have hs1 : |Real.sin (Real.pi * (x - z))| = |Real.sin (Real.pi * (z - x))| := by
      rw [show Real.pi * (x - z) = -(Real.pi * (z - x)) by ring, Real.sin_neg, abs_neg]
    have hm1 : |Real.sin (Real.pi * (x - z))| * |Real.cos (Real.pi * (z - y))| ≤
        |Real.sin (Real.pi * (z - x))| := by
      rw [hs1]; exact mul_le_of_le_one_right (abs_nonneg _) hc1
    have hm2 : |Real.cos (Real.pi * (x - z))| * |Real.sin (Real.pi * (z - y))| ≤
        |Real.sin (Real.pi * (z - y))| :=
      mul_le_of_le_one_left (abs_nonneg _) hc2
    linarith
  have hsq_le : Real.sin (Real.pi * (x - y)) ^ 2 ≤
      2 * (Real.sin (Real.pi * (z - x)) ^ 2 + Real.sin (Real.pi * (z - y)) ^ 2) := by
    have hp := pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
    rw [sq_abs] at hp
    have h2 : (|Real.sin (Real.pi * (z - x))| + |Real.sin (Real.pi * (z - y))|) ^ 2 ≤
        2 * (|Real.sin (Real.pi * (z - x))| ^ 2 + |Real.sin (Real.pi * (z - y))| ^ 2) := by
      nlinarith [sq_nonneg (|Real.sin (Real.pi * (z - x))| - |Real.sin (Real.pi * (z - y))|)]
    rw [sq_abs, sq_abs] at h2
    linarith
  have hp1 : 0 < Real.sin (Real.pi * (z - x)) ^ 2 := sq_pos_of_ne_zero h1
  have hp2 : 0 < Real.sin (Real.pi * (z - y)) ^ 2 := sq_pos_of_ne_zero h2
  have hp3 : 0 < Real.sin (Real.pi * (x - y)) ^ 2 := sq_pos_of_ne_zero h3
  have hden_pos : 0 < Real.sin (Real.pi * (z - x)) ^ 2 *
      Real.sin (Real.pi * (z - y)) ^ 2 * Real.sin (Real.pi * (x - y)) ^ 2 := by positivity
  rw [← mul_le_mul_iff_of_pos_right hden_pos]
  have heqL : 1 / (Real.sin (Real.pi * (z - x)) ^ 2 * Real.sin (Real.pi * (z - y)) ^ 2) *
      (Real.sin (Real.pi * (z - x)) ^ 2 * Real.sin (Real.pi * (z - y)) ^ 2 *
        Real.sin (Real.pi * (x - y)) ^ 2) = Real.sin (Real.pi * (x - y)) ^ 2 := by
    field_simp [ne_of_gt hp1, ne_of_gt hp2]
  have heqR : (2 / Real.sin (Real.pi * (x - y)) ^ 2) *
      (1 / Real.sin (Real.pi * (z - x)) ^ 2 + 1 / Real.sin (Real.pi * (z - y)) ^ 2) *
      (Real.sin (Real.pi * (z - x)) ^ 2 * Real.sin (Real.pi * (z - y)) ^ 2 *
        Real.sin (Real.pi * (x - y)) ^ 2) =
      2 * (Real.sin (Real.pi * (z - y)) ^ 2 + Real.sin (Real.pi * (z - x)) ^ 2) := by
    field_simp [ne_of_gt hp1, ne_of_gt hp2, ne_of_gt hp3]
  rw [heqL, heqR]
  linarith

lemma self_bounding_U_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α δ : ι → ℝ) (hδ_pos : ∀ r, 0 < δ r)
    (hsep : ∀ r s, r ≠ s → ∀ k : ℤ, δ r ≤ |α r - α s - (k : ℝ)|)
    (t : ι → ℝ) (ht_nn : ∀ r, 0 ≤ t r) (ht_sq : ∑ r : ι, t r ^ 2 = 1) :
    (∑ m : ι, ∑ n : ι,
      if m = n then (0 : ℝ)
      else Real.sqrt (δ m) ^ 3 * Real.sqrt (δ n) * t m * t n /
        Real.sin (Real.pi * (α m - α n)) ^ 2) ≤ 51 / 20 := by
  let h : ι → ℝ := fun r => Real.sqrt (δ r)
  have hh_nn : ∀ r, 0 ≤ h r := fun r => Real.sqrt_nonneg _
  have hh_sq : ∀ r, h r ^ 2 = δ r := fun r => Real.sq_sqrt (le_of_lt (hδ_pos r))
  set U : ℝ := ∑ m : ι, ∑ n : ι,
      if m = n then (0 : ℝ)
      else h m ^ 3 * h n * t m * t n / Real.sin (Real.pi * (α m - α n)) ^ 2 with hU_def
  have hU_nn : 0 ≤ U := by
    rw [hU_def]
    apply Finset.sum_nonneg; intro m _
    apply Finset.sum_nonneg; intro n _
    split_ifs
    · norm_num
    · have := hh_nn m; have := hh_nn n; have := ht_nn m; have := ht_nn n; positivity
  have hU_swap : U = ∑ n : ι, t n * (∑ m : ι,
      if m = n then (0 : ℝ)
      else h m ^ 3 * h n * t m / Real.sin (Real.pi * (α m - α n)) ^ 2) := by
    rw [hU_def, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro n _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m _
    split_ifs <;> ring
  have hCS : U ^ 2 ≤ (∑ n : ι, t n ^ 2) * ∑ n : ι,
      (∑ m : ι, if m = n then (0 : ℝ)
        else h m ^ 3 * h n * t m / Real.sin (Real.pi * (α m - α n)) ^ 2) ^ 2 := by
    conv_lhs => rw [hU_swap]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ t _
  rw [ht_sq, one_mul] at hCS
  -- Expand the inner square into diagonal (ℓ = m) and off-diagonal (ℓ ≠ m)
  have hexp : ∑ n : ι,
      (∑ m : ι, if m = n then (0 : ℝ)
        else h m ^ 3 * h n * t m / Real.sin (Real.pi * (α m - α n)) ^ 2) ^ 2 =
      (∑ m : ι, t m ^ 2 * ((δ m) ^ 3 * ∑ n ∈ Finset.univ.erase m,
        δ n / Real.sin (Real.pi * (α m - α n)) ^ 4)) +
      ∑ ℓ : ι, ∑ m : ι, if ℓ = m then (0 : ℝ) else
        h ℓ ^ 3 * h m ^ 3 * t ℓ * t m *
          ∑ n : ι, (if n = ℓ ∨ n = m then (0 : ℝ)
            else δ n / (Real.sin (Real.pi * (α n - α ℓ)) ^ 2 *
              Real.sin (Real.pi * (α n - α m)) ^ 2)) := by
    trans ∑ n : ι, ∑ ℓ : ι, ∑ m : ι,
        (if ℓ = n then (0 : ℝ) else h ℓ ^ 3 * h n * t ℓ / Real.sin (Real.pi * (α ℓ - α n)) ^ 2) *
        (if m = n then (0 : ℝ) else h m ^ 3 * h n * t m / Real.sin (Real.pi * (α m - α n)) ^ 2)
    · apply Finset.sum_congr rfl; intro n _
      rw [sq, Finset.sum_mul_sum]
    · rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext ℓ
        rw [Finset.sum_comm]
      -- Split each (ℓ, m) pair into ℓ = m vs ℓ ≠ m
      have hsplit_lm : ∀ ℓ : ι,
          (∑ m : ι, ∑ n : ι,
            (if ℓ = n then (0 : ℝ) else h ℓ ^ 3 * h n * t ℓ / Real.sin (Real.pi * (α ℓ - α n)) ^ 2) *
            (if m = n then (0 : ℝ) else h m ^ 3 * h n * t m / Real.sin (Real.pi * (α m - α n)) ^ 2)) =
          t ℓ ^ 2 * ((δ ℓ) ^ 3 * ∑ n ∈ Finset.univ.erase ℓ,
            δ n / Real.sin (Real.pi * (α ℓ - α n)) ^ 4) +
          ∑ m : ι, if ℓ = m then (0 : ℝ) else
            h ℓ ^ 3 * h m ^ 3 * t ℓ * t m *
              ∑ n : ι, (if n = ℓ ∨ n = m then (0 : ℝ)
                else δ n / (Real.sin (Real.pi * (α n - α ℓ)) ^ 2 *
                  Real.sin (Real.pi * (α n - α m)) ^ 2)) := by
        intro ℓ
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ)]
        congr 1
        · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ)]
          simp only [↓reduceIte, zero_mul, zero_add, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro n hn
          have hne : ℓ ≠ n := (Finset.ne_of_mem_erase hn).symm
          simp only [hne, ↓reduceIte]
          have h6 : (h ℓ ^ 3) ^ 2 = (δ ℓ) ^ 3 := by
            calc (h ℓ ^ 3) ^ 2 = (h ℓ ^ 2) ^ 3 := by ring
              _ = (δ ℓ) ^ 3 := by rw [hh_sq ℓ]
          have hn2 : h n ^ 2 = δ n := hh_sq n
          calc (h ℓ ^ 3 * h n * t ℓ / Real.sin (Real.pi * (α ℓ - α n)) ^ 2) *
                (h ℓ ^ 3 * h n * t ℓ / Real.sin (Real.pi * (α ℓ - α n)) ^ 2)
              = t ℓ ^ 2 * ((h ℓ ^ 3) ^ 2 * (h n ^ 2 / Real.sin (Real.pi * (α ℓ - α n)) ^ 4)) := by ring
            _ = t ℓ ^ 2 * ((δ ℓ) ^ 3 * (δ n / Real.sin (Real.pi * (α ℓ - α n)) ^ 4)) := by
                rw [h6, hn2]
        · symm
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ)]
          simp only [↓reduceIte, zero_add]
          apply Finset.sum_congr rfl; intro m hm
          have hlm : ℓ ≠ m := (Finset.ne_of_mem_erase hm).symm
          simp only [hlm, ↓reduceIte, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro n _
          by_cases hnl : n = ℓ
          · subst hnl; simp
          · by_cases hnm : n = m
            · subst hnm; simp
            · have hln : ℓ ≠ n := Ne.symm hnl
              have hmn : m ≠ n := Ne.symm hnm
              simp only [hnl, hnm, or_self, hln, hmn, ↓reduceIte]
              have hn2 : h n ^ 2 = δ n := hh_sq n
              have hs_l : Real.sin (Real.pi * (α ℓ - α n)) ^ 2 =
                  Real.sin (Real.pi * (α n - α ℓ)) ^ 2 := by
                rw [show Real.pi * (α ℓ - α n) = -(Real.pi * (α n - α ℓ)) by ring,
                  Real.sin_neg, neg_sq]
              have hs_m : Real.sin (Real.pi * (α m - α n)) ^ 2 =
                  Real.sin (Real.pi * (α n - α m)) ^ 2 := by
                rw [show Real.pi * (α m - α n) = -(Real.pi * (α n - α m)) by ring,
                  Real.sin_neg, neg_sq]
              rw [hs_l, hs_m, ← hn2]
              ring
      trans ∑ ℓ : ι, (t ℓ ^ 2 * ((δ ℓ) ^ 3 * ∑ n ∈ Finset.univ.erase ℓ,
            δ n / Real.sin (Real.pi * (α ℓ - α n)) ^ 4) +
          ∑ m : ι, if ℓ = m then (0 : ℝ) else
            h ℓ ^ 3 * h m ^ 3 * t ℓ * t m *
              ∑ n : ι, (if n = ℓ ∨ n = m then (0 : ℝ)
                else δ n / (Real.sin (Real.pi * (α n - α ℓ)) ^ 2 *
                  Real.sin (Real.pi * (α n - α m)) ^ 2)))
      · apply Finset.sum_congr rfl; intro ℓ _; exact hsplit_lm ℓ
      · exact Finset.sum_add_distrib
  rw [hexp] at hCS
  have hS_le : (∑ m : ι, t m ^ 2 * ((δ m) ^ 3 * ∑ n ∈ Finset.univ.erase m,
      δ n / Real.sin (Real.pi * (α m - α n)) ^ 4)) ≤ 67 / 432 := by
    calc (∑ m : ι, t m ^ 2 * ((δ m) ^ 3 * ∑ n ∈ Finset.univ.erase m,
            δ n / Real.sin (Real.pi * (α m - α n)) ^ 4))
        ≤ ∑ m : ι, t m ^ 2 * (67 / 432 : ℝ) := by
          apply Finset.sum_le_sum; intro m _
          exact mul_le_mul_of_nonneg_left (two_sided_sin_pow_four_le α δ hδ_pos hsep m) (sq_nonneg _)
      _ = (∑ m : ι, t m ^ 2) * (67 / 432 : ℝ) := by rw [← Finset.sum_mul]
      _ = 67 / 432 := by rw [ht_sq, one_mul]
  have hT_le : (∑ ℓ : ι, ∑ m : ι, if ℓ = m then (0 : ℝ) else
      h ℓ ^ 3 * h m ^ 3 * t ℓ * t m *
        ∑ n : ι, (if n = ℓ ∨ n = m then (0 : ℝ)
          else δ n / (Real.sin (Real.pi * (α n - α ℓ)) ^ 2 *
            Real.sin (Real.pi * (α n - α m)) ^ 2))) ≤ (67 / 27 : ℝ) * U := by
    have hinner : ∀ ℓ m : ι, ℓ ≠ m →
        (∑ n : ι, if n = ℓ ∨ n = m then (0 : ℝ)
          else δ n / (Real.sin (Real.pi * (α n - α ℓ)) ^ 2 *
            Real.sin (Real.pi * (α n - α m)) ^ 2)) ≤
        (2 / Real.sin (Real.pi * (α ℓ - α m)) ^ 2) * (67 / (108 * δ ℓ) + 67 / (108 * δ m)) := by
      intro ℓ m hlm
      have h1 : (∑ n : ι, if n = ℓ ∨ n = m then (0 : ℝ)
          else δ n / (Real.sin (Real.pi * (α n - α ℓ)) ^ 2 *
            Real.sin (Real.pi * (α n - α m)) ^ 2)) ≤
          (2 / Real.sin (Real.pi * (α ℓ - α m)) ^ 2) *
            ((∑ n ∈ Finset.univ.erase ℓ, δ n / Real.sin (Real.pi * (α ℓ - α n)) ^ 2) +
             (∑ n ∈ Finset.univ.erase m, δ n / Real.sin (Real.pi * (α m - α n)) ^ 2)) := by
        have hstep : (∑ n : ι, if n = ℓ ∨ n = m then (0 : ℝ)
            else δ n / (Real.sin (Real.pi * (α n - α ℓ)) ^ 2 *
              Real.sin (Real.pi * (α n - α m)) ^ 2)) ≤
            ∑ n : ι, if n = ℓ ∨ n = m then (0 : ℝ)
              else (2 / Real.sin (Real.pi * (α ℓ - α m)) ^ 2) *
                (δ n / Real.sin (Real.pi * (α ℓ - α n)) ^ 2 +
                 δ n / Real.sin (Real.pi * (α m - α n)) ^ 2) := by
          apply Finset.sum_le_sum; intro n _
          split_ifs with hcond
          · rfl
          · rw [not_or] at hcond
            have htri := inv_sin_sq_mul_sin_sq_le
              (sin_pi_diff_ne_zero α δ hδ_pos hsep hcond.1)
              (sin_pi_diff_ne_zero α δ hδ_pos hsep hcond.2)
              (sin_pi_diff_ne_zero α δ hδ_pos hsep hlm)
            have hm_dn := mul_le_mul_of_nonneg_left htri (le_of_lt (hδ_pos n))
            have hs_l : Real.sin (Real.pi * (α n - α ℓ)) ^ 2 =
                Real.sin (Real.pi * (α ℓ - α n)) ^ 2 := by
              rw [show Real.pi * (α n - α ℓ) = -(Real.pi * (α ℓ - α n)) by ring,
                Real.sin_neg, neg_sq]
            have hs_m : Real.sin (Real.pi * (α n - α m)) ^ 2 =
                Real.sin (Real.pi * (α m - α n)) ^ 2 := by
              rw [show Real.pi * (α n - α m) = -(Real.pi * (α m - α n)) by ring,
                Real.sin_neg, neg_sq]
            rw [hs_l, hs_m] at hm_dn ⊢
            calc δ n / (Real.sin (Real.pi * (α ℓ - α n)) ^ 2 *
                  Real.sin (Real.pi * (α m - α n)) ^ 2)
                = δ n * (1 / (Real.sin (Real.pi * (α ℓ - α n)) ^ 2 *
                    Real.sin (Real.pi * (α m - α n)) ^ 2)) := by ring
              _ ≤ δ n * ((2 / Real.sin (Real.pi * (α ℓ - α m)) ^ 2) *
                    (1 / Real.sin (Real.pi * (α ℓ - α n)) ^ 2 +
                     1 / Real.sin (Real.pi * (α m - α n)) ^ 2)) := hm_dn
              _ = (2 / Real.sin (Real.pi * (α ℓ - α m)) ^ 2) *
                    (δ n / Real.sin (Real.pi * (α ℓ - α n)) ^ 2 +
                     δ n / Real.sin (Real.pi * (α m - α n)) ^ 2) := by ring
        refine le_trans hstep ?_
        have hsubA : (∑ n : ι, if n = ℓ ∨ n = m then (0 : ℝ)
            else δ n / Real.sin (Real.pi * (α ℓ - α n)) ^ 2) ≤
            ∑ n ∈ Finset.univ.erase ℓ, δ n / Real.sin (Real.pi * (α ℓ - α n)) ^ 2 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ)]
          simp only [true_or, ↓reduceIte, zero_add]
          apply Finset.sum_le_sum; intro n _
          split_ifs
          · exact div_nonneg (le_of_lt (hδ_pos n)) (sq_nonneg _)
          · rfl
        have hsubB : (∑ n : ι, if n = ℓ ∨ n = m then (0 : ℝ)
            else δ n / Real.sin (Real.pi * (α m - α n)) ^ 2) ≤
            ∑ n ∈ Finset.univ.erase m, δ n / Real.sin (Real.pi * (α m - α n)) ^ 2 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
          simp only [or_true, ↓reduceIte, zero_add]
          apply Finset.sum_le_sum; intro n _
          split_ifs
          · exact div_nonneg (le_of_lt (hδ_pos n)) (sq_nonneg _)
          · rfl
        have hrew : (∑ n : ι, if n = ℓ ∨ n = m then (0 : ℝ)
            else (2 / Real.sin (Real.pi * (α ℓ - α m)) ^ 2) *
              (δ n / Real.sin (Real.pi * (α ℓ - α n)) ^ 2 +
               δ n / Real.sin (Real.pi * (α m - α n)) ^ 2)) =
            (2 / Real.sin (Real.pi * (α ℓ - α m)) ^ 2) *
              ((∑ n : ι, if n = ℓ ∨ n = m then (0 : ℝ)
                  else δ n / Real.sin (Real.pi * (α ℓ - α n)) ^ 2) +
               (∑ n : ι, if n = ℓ ∨ n = m then (0 : ℝ)
                  else δ n / Real.sin (Real.pi * (α m - α n)) ^ 2)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro n _
          split_ifs <;> ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left (add_le_add hsubA hsubB) (by positivity)
      refine le_trans h1 ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hb_l : ∑ n ∈ Finset.univ.erase ℓ, δ n / Real.sin (Real.pi * (α ℓ - α n)) ^ 2 ≤
          67 / (108 * δ ℓ) := by
        have := two_sided_sin_sq_le α δ hδ_pos hsep ℓ
        rw [le_div_iff₀ (by have := hδ_pos ℓ; positivity)]
        linarith
      have hb_m : ∑ n ∈ Finset.univ.erase m, δ n / Real.sin (Real.pi * (α m - α n)) ^ 2 ≤
          67 / (108 * δ m) := by
        have := two_sided_sin_sq_le α δ hδ_pos hsep m
        rw [le_div_iff₀ (by have := hδ_pos m; positivity)]
        linarith
      linarith
    have hsum_le : (∑ ℓ : ι, ∑ m : ι, if ℓ = m then (0 : ℝ) else
        h ℓ ^ 3 * h m ^ 3 * t ℓ * t m *
          ∑ n : ι, (if n = ℓ ∨ n = m then (0 : ℝ)
            else δ n / (Real.sin (Real.pi * (α n - α ℓ)) ^ 2 *
              Real.sin (Real.pi * (α n - α m)) ^ 2))) ≤
        (67 / 54 : ℝ) * (∑ ℓ : ι, ∑ m : ι, if ℓ = m then (0 : ℝ)
          else h ℓ * h m ^ 3 * t ℓ * t m / Real.sin (Real.pi * (α ℓ - α m)) ^ 2) +
        (67 / 54 : ℝ) * U := by
      rw [hU_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro ℓ _
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro m _
      split_ifs with hlm
      · norm_num
      · have hi := hinner ℓ m hlm
        have hcoef_nn : 0 ≤ h ℓ ^ 3 * h m ^ 3 * t ℓ * t m := by
          have := hh_nn ℓ; have := hh_nn m; have := ht_nn ℓ; have := ht_nn m; positivity
        have hm := mul_le_mul_of_nonneg_left hi hcoef_nn
        refine le_trans hm (le_of_eq ?_)
        have hdl : δ ℓ = h ℓ ^ 2 := (hh_sq ℓ).symm
        have hdm : δ m = h m ^ 2 := (hh_sq m).symm
        have hhl0 : h ℓ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hδ_pos ℓ))
        have hhm0 : h m ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hδ_pos m))
        rw [hdl, hdm]
        field_simp [hhl0, hhm0, sin_pi_diff_ne_zero α δ hδ_pos hsep hlm]
        ring
    have hsymm : (∑ ℓ : ι, ∑ m : ι, if ℓ = m then (0 : ℝ)
        else h ℓ * h m ^ 3 * t ℓ * t m / Real.sin (Real.pi * (α ℓ - α m)) ^ 2) = U := by
      rw [hU_def, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro m _
      apply Finset.sum_congr rfl; intro ℓ _
      by_cases hlm : ℓ = m
      · subst hlm; simp
      · have hml : m ≠ ℓ := Ne.symm hlm
        simp only [hlm, hml, ↓reduceIte]
        have hs : Real.sin (Real.pi * (α ℓ - α m)) ^ 2 =
            Real.sin (Real.pi * (α m - α ℓ)) ^ 2 := by
          rw [show Real.pi * (α ℓ - α m) = -(Real.pi * (α m - α ℓ)) by ring,
            Real.sin_neg, neg_sq]
        rw [hs]; ring
    linarith
  have hquad : U ^ 2 ≤ 67 / 432 + (67 / 27 : ℝ) * U := by linarith
  nlinarith [sq_nonneg (U - 67 / 54)]


lemma quad_nonneg_imp_coeff_zero {Λ B : ℝ} (hΛ : 0 < Λ)
    (h : ∀ t : ℝ, 0 ≤ Λ * t ^ 2 + 2 * B * t) : B = 0 := by
  have ht := h (-B / Λ)
  have hrew : Λ * (-B / Λ) ^ 2 + 2 * B * (-B / Λ) = -(B ^ 2 / Λ) := by
    field_simp [ne_of_gt hΛ]; ring
  rw [hrew] at ht
  have hB2_le : B ^ 2 / Λ ≤ 0 := by linarith
  have hB2_nn : 0 ≤ B ^ 2 / Λ := div_nonneg (sq_nonneg B) (le_of_lt hΛ)
  have hB2_eq : B ^ 2 / Λ = 0 := le_antisymm hB2_le hB2_nn
  have hB2 : B ^ 2 = 0 := (div_eq_zero_iff.mp hB2_eq).resolve_right (ne_of_gt hΛ)
  exact sq_eq_zero_iff.mp hB2

lemma abs_inner_two_le_sqrt_mul_sqrt (a b c d : ℝ) :
    |a * c + b * d| ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg (a * d - b * c)]

theorem skew_hilbert_torus_le_three {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α δ : ι → ℝ) (hδ_pos : ∀ r, 0 < δ r)
    (hsep : ∀ r s, r ≠ s → ∀ k : ℤ, δ r ≤ |α r - α s - (k : ℝ)|)
    (p q : ι → ℝ) :
    2 * (∑ r : ι, ∑ s : ι,
      (if r = s then (0 : ℝ)
       else Real.sqrt (δ r) * Real.sqrt (δ s) / Real.sin (Real.pi * (α r - α s))) *
        p r * q s) ≤
      (12 / 5 : ℝ) * ∑ r : ι, (p r ^ 2 + q r ^ 2) := by
  by_cases hempty : IsEmpty ι
  · have _ := hempty
    simp
  · rw [not_isEmpty_iff] at hempty
    obtain ⟨r₀⟩ := hempty
    let h : ι → ℝ := fun r => Real.sqrt (δ r)
    have hh_sq : ∀ r, h r ^ 2 = δ r := fun r => Real.sq_sqrt (le_of_lt (hδ_pos r))
    let A : ι → ι → ℝ := fun r s =>
      if r = s then 0 else h r * h s / Real.sin (Real.pi * (α r - α s))
    have hA_diag : ∀ r, A r r = 0 := fun r => by simp [A]
    have hA_skew : ∀ r s, A s r = -A r s := by
      intro r s
      by_cases hrs : r = s
      · subst hrs; simp [A]
      · have hsr : s ≠ r := Ne.symm hrs
        simp only [A, hrs, hsr, ↓reduceIte]
        have hs : Real.sin (Real.pi * (α s - α r)) = -Real.sin (Real.pi * (α r - α s)) := by
          rw [show Real.pi * (α s - α r) = -(Real.pi * (α r - α s)) by ring, Real.sin_neg]
        rw [hs, div_neg, mul_comm (h s) (h r)]
    let Φ : (ι → ℝ) × (ι → ℝ) → ℝ := fun x =>
      2 * ∑ r : ι, ∑ s : ι, A r s * x.1 r * x.2 s
    let Box : Set ((ι → ℝ) × (ι → ℝ)) :=
      (Set.univ.pi fun _ : ι => Set.Icc (-1 : ℝ) 1) ×ˢ
      (Set.univ.pi fun _ : ι => Set.Icc (-1 : ℝ) 1)
    let Sph : Set ((ι → ℝ) × (ι → ℝ)) :=
      Box ∩ {x | ∑ r : ι, (x.1 r ^ 2 + x.2 r ^ 2) = 1}
    have hBox_compact : IsCompact Box :=
      IsCompact.prod (isCompact_univ_pi fun _ => isCompact_Icc)
        (isCompact_univ_pi fun _ => isCompact_Icc)
    have hcont_norm : Continuous (fun x : (ι → ℝ) × (ι → ℝ) =>
        ∑ r : ι, (x.1 r ^ 2 + x.2 r ^ 2)) := by
      apply continuous_finsetSum; intro r _
      exact ((continuous_apply r).comp continuous_fst |>.pow 2).add
        ((continuous_apply r).comp continuous_snd |>.pow 2)
    have hSph_compact : IsCompact Sph :=
      hBox_compact.inter_right (isClosed_eq hcont_norm continuous_const)
    let x_base : (ι → ℝ) × (ι → ℝ) := (fun r => if r = r₀ then 1 else 0, fun _ => 0)
    have hx_base : x_base ∈ Sph := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro r _; simp only [x_base]; split_ifs <;> constructor <;> norm_num
      · intro r _; simp only [x_base]; constructor <;> norm_num
      · simp [x_base]
    have hcont_Φ : Continuous Φ := by
      apply continuous_const.mul
      apply continuous_finsetSum; intro r _
      apply continuous_finsetSum; intro s _
      exact (continuous_const.mul ((continuous_apply r).comp continuous_fst)).mul
        ((continuous_apply s).comp continuous_snd)
    obtain ⟨⟨p₀, q₀⟩, hpq_mem, hpq_max⟩ :=
      hSph_compact.exists_isMaxOn ⟨x_base, hx_base⟩ hcont_Φ.continuousOn
    set Λ : ℝ := Φ (p₀, q₀) with hΛ_def
    have hΛ_nn : 0 ≤ Λ := by
      have h0 : Φ x_base = 0 := by simp [Φ, x_base]
      have hle : Φ x_base ≤ Φ (p₀, q₀) := hpq_max hx_base
      linarith
    have hhom : ∀ u v : ι → ℝ, Φ (u, v) ≤ Λ * ∑ r : ι, (u r ^ 2 + v r ^ 2) := by
      intro u v
      set S_uv : ℝ := ∑ r : ι, (u r ^ 2 + v r ^ 2) with hSuv_def
      have hSuv_nn : 0 ≤ S_uv := Finset.sum_nonneg fun r _ => by positivity
      by_cases hS0 : S_uv = 0
      · have hu0 : ∀ r, u r = 0 := by
          intro r
          have hle : u r ^ 2 + v r ^ 2 ≤ S_uv :=
            Finset.single_le_sum (f := fun i => u i ^ 2 + v i ^ 2) (fun i _ => by positivity) (Finset.mem_univ r)
          nlinarith [sq_nonneg (u r), sq_nonneg (v r)]
        have hΦ0 : Φ (u, v) = 0 := by simp [Φ, hu0]
        rw [hΦ0, hS0, mul_zero]
      · have hSuv_pos : 0 < S_uv := lt_of_le_of_ne hSuv_nn (Ne.symm hS0)
        let ρ : ℝ := Real.sqrt S_uv
        have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hSuv_pos
        have hρ_sq : ρ ^ 2 = S_uv := Real.sq_sqrt (le_of_lt hSuv_pos)
        let u' : ι → ℝ := fun r => u r / ρ
        let v' : ι → ℝ := fun r => v r / ρ
        have huv_sph : (u', v') ∈ Sph := by
          have hsum1 : ∑ r : ι, (u' r ^ 2 + v' r ^ 2) = 1 := by
            have : ∑ r : ι, (u' r ^ 2 + v' r ^ 2) = S_uv / ρ ^ 2 := by
              have h1 : ∀ r : ι, u' r ^ 2 + v' r ^ 2 = (u r ^ 2 + v r ^ 2) * (ρ ^ 2)⁻¹ := by
                intro r; simp only [u', v']; ring
              simp_rw [h1, ← Finset.sum_mul, ← hSuv_def, div_eq_mul_inv]
            rw [this, hρ_sq, div_self (ne_of_gt hSuv_pos)]
          refine ⟨⟨?_, ?_⟩, hsum1⟩
          · intro r _
            have hle : u' r ^ 2 ≤ 1 := by
              have hsingle : u' r ^ 2 + v' r ^ 2 ≤ ∑ i : ι, (u' i ^ 2 + v' i ^ 2) :=
                Finset.single_le_sum (f := fun i => u' i ^ 2 + v' i ^ 2) (fun i _ => by positivity) (Finset.mem_univ r)
              nlinarith [sq_nonneg (v' r)]
            have habs : |u' r| ≤ 1 := by
              rw [← sq_le_one_iff_abs_le_one]; exact hle
            exact abs_le.mp habs
          · intro r _
            have hle : v' r ^ 2 ≤ 1 := by
              have hsingle : u' r ^ 2 + v' r ^ 2 ≤ ∑ i : ι, (u' i ^ 2 + v' i ^ 2) :=
                Finset.single_le_sum (f := fun i => u' i ^ 2 + v' i ^ 2) (fun i _ => by positivity) (Finset.mem_univ r)
              nlinarith [sq_nonneg (u' r)]
            have habs : |v' r| ≤ 1 := by
              rw [← sq_le_one_iff_abs_le_one]; exact hle
            exact abs_le.mp habs
        have hmax_uv : Φ (u', v') ≤ Λ := hpq_max huv_sph
        have hscale : Φ (u, v) = ρ ^ 2 * Φ (u', v') := by
          have hinner : ∑ r : ι, ∑ s : ι, A r s * u r * v s =
              ρ ^ 2 * ∑ r : ι, ∑ s : ι, A r s * u' r * v' s := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro r _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro s _
            simp only [u', v']
            field_simp [ne_of_gt hρ_pos]
          dsimp only [Φ]
          linarith
        rw [hscale, hρ_sq]
        nlinarith
    suffices hΛ_le : Λ ≤ 12 / 5 by
      have h1 := hhom p q
      have hsum_nn : 0 ≤ ∑ r : ι, (p r ^ 2 + q r ^ 2) :=
        Finset.sum_nonneg fun r _ => by positivity
      exact le_trans h1 (mul_le_mul_of_nonneg_right hΛ_le hsum_nn)
    by_cases hΛ0 : Λ = 0
    · linarith
    · have hΛ_pos : 0 < Λ := lt_of_le_of_ne hΛ_nn (Ne.symm hΛ0)
      have hnorm1 : ∑ r : ι, (p₀ r ^ 2 + q₀ r ^ 2) = 1 := hpq_mem.2
      -- Real Euler-Lagrange equations at maximizer (p₀, q₀)
      have heq_p : ∀ k : ι, ∑ s : ι, A k s * q₀ s = Λ * p₀ k := by
        intro k
        suffices hB : Λ * p₀ k - ∑ s : ι, A k s * q₀ s = 0 by linarith
        apply quad_nonneg_imp_coeff_zero hΛ_pos
        intro t
        let pt : ι → ℝ := fun r => p₀ r + if r = k then t else 0
        have hbound := hhom pt q₀
        have hnorm_pt : ∑ r : ι, (pt r ^ 2 + q₀ r ^ 2) = 1 + 2 * p₀ k * t + t ^ 2 := by
          have : ∑ r : ι, (pt r ^ 2 + q₀ r ^ 2) =
              (∑ r : ι, (p₀ r ^ 2 + q₀ r ^ 2)) +
              ∑ r : ι, (if r = k then 2 * p₀ k * t + t ^ 2 else 0) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro r _
            simp only [pt]
            split_ifs with hrk
            · subst hrk; ring
            · ring
          rw [this, hnorm1]; simp; ring
        have hΦ_pt : Φ (pt, q₀) = Λ + 2 * t * ∑ s : ι, A k s * q₀ s := by
          have : Φ (pt, q₀) = Φ (p₀, q₀) +
              2 * ∑ r : ι, if r = k then t * ∑ s : ι, A k s * q₀ s else 0 := by
            simp only [Φ, pt]
            rw [← mul_add, ← Finset.sum_add_distrib]
            congr 1
            apply Finset.sum_congr rfl; intro r _
            split_ifs with hrk
            · subst hrk
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro s _; ring
            · simp only [add_zero]
          rw [this, ← hΛ_def]; simp; ring
        rw [hnorm_pt, hΦ_pt] at hbound
        linarith
      have heq_q : ∀ k : ι, ∑ s : ι, A k s * p₀ s = -(Λ * q₀ k) := by
        intro k
        suffices hB : Λ * q₀ k + ∑ s : ι, A k s * p₀ s = 0 by linarith
        apply quad_nonneg_imp_coeff_zero hΛ_pos
        intro t
        let qt : ι → ℝ := fun s => q₀ s + if s = k then t else 0
        have hbound := hhom p₀ qt
        have hnorm_qt : ∑ r : ι, (p₀ r ^ 2 + qt r ^ 2) = 1 + 2 * q₀ k * t + t ^ 2 := by
          have : ∑ r : ι, (p₀ r ^ 2 + qt r ^ 2) =
              (∑ r : ι, (p₀ r ^ 2 + q₀ r ^ 2)) +
              ∑ r : ι, (if r = k then 2 * q₀ k * t + t ^ 2 else 0) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro r _
            simp only [qt]
            split_ifs with hrk
            · subst hrk; ring
            · ring
          rw [this, hnorm1]; simp; ring
        have hΦ_qt : Φ (p₀, qt) = Λ - 2 * t * ∑ r : ι, A k r * p₀ r := by
          have h1 : Φ (p₀, qt) = Φ (p₀, q₀) + 2 * t * ∑ r : ι, A r k * p₀ r := by
            simp only [Φ, qt]
            have : (∑ r : ι, ∑ s : ι, A r s * p₀ r * (q₀ s + if s = k then t else 0)) =
                (∑ r : ι, ∑ s : ι, A r s * p₀ r * q₀ s) +
                ∑ r : ι, A r k * p₀ r * t := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro r _
              have hinner : (∑ s : ι, A r s * p₀ r * (q₀ s + if s = k then t else 0)) =
                  (∑ s : ι, A r s * p₀ r * q₀ s) +
                  ∑ s : ι, if s = k then A r k * p₀ r * t else 0 := by
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl; intro s _
                split_ifs with hsk
                · subst hsk; ring
                · ring
              rw [hinner]; simp
            rw [this, mul_add]
            congr 1
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro r _; ring
          have hskew_sum : ∑ r : ι, A r k * p₀ r = - ∑ r : ι, A k r * p₀ r := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro r _
            rw [hA_skew k r]; ring
          rw [h1, hskew_sum]; ring
        rw [hnorm_qt, hΦ_qt] at hbound
        linarith
      -- Sum of squares identity: Λ² = ∑ n, ∑ ℓ, (p₀ n * p₀ ℓ + q₀ n * q₀ ℓ) * (∑ m, A m n * A m ℓ)
      have hΛ2_sum : Λ ^ 2 = ∑ n : ι, ∑ ℓ : ι,
          (p₀ n * p₀ ℓ + q₀ n * q₀ ℓ) * (∑ m : ι, A m n * A m ℓ) := by
        have h1 : Λ ^ 2 = ∑ m : ι, ((Λ * p₀ m) ^ 2 + (-(Λ * q₀ m)) ^ 2) := by
          calc Λ ^ 2 = Λ ^ 2 * 1 := by ring
            _ = Λ ^ 2 * ∑ m : ι, (p₀ m ^ 2 + q₀ m ^ 2) := by rw [hnorm1]
            _ = ∑ m : ι, ((Λ * p₀ m) ^ 2 + (-(Λ * q₀ m)) ^ 2) := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
        rw [h1]
        trans ∑ m : ι, ∑ n : ι, ∑ ℓ : ι,
            (p₀ n * p₀ ℓ + q₀ n * q₀ ℓ) * (A m n * A m ℓ)
        · apply Finset.sum_congr rfl; intro m _
          rw [← heq_p m, ← heq_q m, sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum,
            ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro n _
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro ℓ _; ring
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro n _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro ℓ _
          rw [Finset.mul_sum]
      -- Cotangent commutator formula for off-diagonal C(n, ℓ) = ∑ m, A m n * A m ℓ
      let g : ι → ℝ := fun r => ∑ m : ι,
        if m = r then 0
        else δ m * (Real.cos (Real.pi * (α r - α m)) / Real.sin (Real.pi * (α r - α m)))
      have hC_off : ∀ n ℓ : ι, n ≠ ℓ →
          (∑ m : ι, A m n * A m ℓ) =
            -(g n - g ℓ) * A n ℓ +
            h n * h ℓ * (δ n + δ ℓ) * Real.cos (Real.pi * (α n - α ℓ)) /
              Real.sin (Real.pi * (α n - α ℓ)) ^ 2 := by
        intro n ℓ hnl
        have hln : ℓ ≠ n := Ne.symm hnl
        -- Split m = n, m = ℓ, and m ∉ {n, ℓ}
        have hm_split : ∀ f_m : ι → ℝ,
            (∑ m : ι, f_m m) = f_m n + f_m ℓ + ∑ m ∈ (Finset.univ.erase n).erase ℓ, f_m m := by
          intro f_m
          rw [← Finset.add_sum_erase Finset.univ f_m (Finset.mem_univ n)]
          have hℓ_mem : ℓ ∈ Finset.univ.erase n := Finset.mem_erase.mpr ⟨hln, Finset.mem_univ ℓ⟩
          rw [← Finset.add_sum_erase (Finset.univ.erase n) f_m hℓ_mem, add_assoc]
        rw [hm_split (fun m => A m n * A m ℓ)]
        simp only [hA_diag, zero_mul, mul_zero, zero_add]
        have hgn_split : g n = δ ℓ * (Real.cos (Real.pi * (α n - α ℓ)) /
            Real.sin (Real.pi * (α n - α ℓ))) +
            ∑ m ∈ (Finset.univ.erase n).erase ℓ,
              δ m * (Real.cos (Real.pi * (α n - α m)) / Real.sin (Real.pi * (α n - α m))) := by
          dsimp only [g]
          rw [hm_split]
          simp only [↓reduceIte, hln, zero_add]
          congr 1
          apply Finset.sum_congr rfl; intro m hm
          have hmn : m ≠ n := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
          simp [hmn]
        have hgℓ_split : g ℓ = -δ n * (Real.cos (Real.pi * (α n - α ℓ)) /
            Real.sin (Real.pi * (α n - α ℓ))) +
            ∑ m ∈ (Finset.univ.erase n).erase ℓ,
              δ m * (Real.cos (Real.pi * (α ℓ - α m)) / Real.sin (Real.pi * (α ℓ - α m))) := by
          dsimp only [g]
          rw [hm_split]
          have hcos : Real.cos (Real.pi * (α ℓ - α n)) = Real.cos (Real.pi * (α n - α ℓ)) := by
            rw [show Real.pi * (α ℓ - α n) = -(Real.pi * (α n - α ℓ)) by ring, Real.cos_neg]
          have hsin : Real.sin (Real.pi * (α ℓ - α n)) = -Real.sin (Real.pi * (α n - α ℓ)) := by
            rw [show Real.pi * (α ℓ - α n) = -(Real.pi * (α n - α ℓ)) by ring, Real.sin_neg]
          simp only [hnl, ↓reduceIte, add_zero, hcos, hsin, div_neg]
          have hclean : (∑ m ∈ (Finset.univ.erase n).erase ℓ,
              if m = ℓ then (0 : ℝ)
              else δ m * (Real.cos (Real.pi * (α ℓ - α m)) / Real.sin (Real.pi * (α ℓ - α m)))) =
              ∑ m ∈ (Finset.univ.erase n).erase ℓ,
                δ m * (Real.cos (Real.pi * (α ℓ - α m)) / Real.sin (Real.pi * (α ℓ - α m))) := by
            apply Finset.sum_congr rfl; intro m hm
            have hmℓ : m ≠ ℓ := (Finset.mem_erase.mp hm).1
            simp [hmℓ]
          rw [hclean]; ring
        have hterm_m : ∀ m ∈ (Finset.univ.erase n).erase ℓ,
            A m n * A m ℓ = A n ℓ *
              (δ m * (Real.cos (Real.pi * (α ℓ - α m)) / Real.sin (Real.pi * (α ℓ - α m))) -
               δ m * (Real.cos (Real.pi * (α n - α m)) / Real.sin (Real.pi * (α n - α m)))) := by
          intro m hm
          have hmℓ : m ≠ ℓ := (Finset.mem_erase.mp hm).1
          have hmn : m ≠ n := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
          have hnm : n ≠ m := Ne.symm hmn
          have hℓm : ℓ ≠ m := Ne.symm hmℓ
          simp only [A, hmn, hmℓ, hnl, ↓reduceIte]
          have hm2 : h m ^ 2 = δ m := hh_sq m
          have hsinA : Real.sin (Real.pi * (α m - α n)) ≠ 0 :=
            sin_pi_diff_ne_zero α δ hδ_pos hsep hmn
          have hsinB : Real.sin (Real.pi * (α m - α ℓ)) ≠ 0 :=
            sin_pi_diff_ne_zero α δ hδ_pos hsep hmℓ
          have hBA_eq : Real.pi * (α m - α ℓ) - Real.pi * (α m - α n) =
              Real.pi * (α n - α ℓ) := by ring
          have hsinBA : Real.sin (Real.pi * (α m - α ℓ) - Real.pi * (α m - α n)) ≠ 0 := by
            rw [hBA_eq]; exact sin_pi_diff_ne_zero α δ hδ_pos hsep hnl
          have hcot := one_div_sin_mul_sin hsinA hsinB hsinBA
          rw [hBA_eq] at hcot
          have hcot_n : Real.cos (Real.pi * (α m - α n)) / Real.sin (Real.pi * (α m - α n)) =
              -(Real.cos (Real.pi * (α n - α m)) / Real.sin (Real.pi * (α n - α m))) := by
            rw [show Real.pi * (α m - α n) = -(Real.pi * (α n - α m)) by ring,
              Real.cos_neg, Real.sin_neg, div_neg]
          have hcot_ℓ : Real.cos (Real.pi * (α m - α ℓ)) / Real.sin (Real.pi * (α m - α ℓ)) =
              -(Real.cos (Real.pi * (α ℓ - α m)) / Real.sin (Real.pi * (α ℓ - α m))) := by
            rw [show Real.pi * (α m - α ℓ) = -(Real.pi * (α ℓ - α m)) by ring,
              Real.cos_neg, Real.sin_neg, div_neg]
          rw [hcot_n, hcot_ℓ] at hcot
          calc (h m * h n / Real.sin (Real.pi * (α m - α n))) *
                (h m * h ℓ / Real.sin (Real.pi * (α m - α ℓ)))
              = h n * h ℓ * (h m ^ 2) *
                  (1 / (Real.sin (Real.pi * (α m - α n)) *
                    Real.sin (Real.pi * (α m - α ℓ)))) := by ring
            _ = h n * h ℓ * δ m *
                  ((1 / Real.sin (Real.pi * (α n - α ℓ))) *
                    (-(Real.cos (Real.pi * (α n - α m)) / Real.sin (Real.pi * (α n - α m))) -
                     -(Real.cos (Real.pi * (α ℓ - α m)) / Real.sin (Real.pi * (α ℓ - α m))))) := by
                rw [hm2, hcot]
            _ = (h n * h ℓ / Real.sin (Real.pi * (α n - α ℓ))) *
                  (δ m * (Real.cos (Real.pi * (α ℓ - α m)) / Real.sin (Real.pi * (α ℓ - α m))) -
                   δ m * (Real.cos (Real.pi * (α n - α m)) / Real.sin (Real.pi * (α n - α m)))) := by
                ring
        rw [Finset.sum_congr rfl hterm_m, ← Finset.mul_sum, Finset.sum_sub_distrib]
        have hsub_sums :
            (∑ m ∈ (Finset.univ.erase n).erase ℓ,
              δ m * (Real.cos (Real.pi * (α ℓ - α m)) / Real.sin (Real.pi * (α ℓ - α m)))) -
            (∑ m ∈ (Finset.univ.erase n).erase ℓ,
              δ m * (Real.cos (Real.pi * (α n - α m)) / Real.sin (Real.pi * (α n - α m)))) =
            -(g n - g ℓ) + (δ n + δ ℓ) *
              (Real.cos (Real.pi * (α n - α ℓ)) / Real.sin (Real.pi * (α n - α ℓ))) := by
          linarith [hgn_split, hgℓ_split]
        rw [hsub_sums]
        have hAnl : A n ℓ = h n * h ℓ / Real.sin (Real.pi * (α n - α ℓ)) := by
          simp [A, hnl]
        conv_lhs => arg 1; rw [hAnl]
        conv_rhs => arg 1; arg 2; rw [hAnl]
        ring
      -- Verify the commutator sum over n ≠ ℓ vanishes identically!
      have hcomm_zero : (∑ n : ι, ∑ ℓ : ι,
          if n = ℓ then (0 : ℝ)
          else (p₀ n * p₀ ℓ + q₀ n * q₀ ℓ) * (-(g n - g ℓ) * A n ℓ)) = 0 := by
        have h1 : (∑ n : ι, ∑ ℓ : ι,
            if n = ℓ then (0 : ℝ)
            else (p₀ n * p₀ ℓ + q₀ n * q₀ ℓ) * (-(g n - g ℓ) * A n ℓ)) =
            -(∑ n : ι, g n * (p₀ n * (∑ ℓ : ι, A n ℓ * p₀ ℓ) +
                              q₀ n * (∑ ℓ : ι, A n ℓ * q₀ ℓ))) +
             (∑ ℓ : ι, g ℓ * (p₀ ℓ * (∑ n : ι, A n ℓ * p₀ n) +
                              q₀ ℓ * (∑ n : ι, A n ℓ * q₀ n))) := by
          have hA0 : ∀ n ℓ : ι,
              (if n = ℓ then (0 : ℝ)
               else (p₀ n * p₀ ℓ + q₀ n * q₀ ℓ) * (-(g n - g ℓ) * A n ℓ)) =
              -(g n * (p₀ n * (A n ℓ * p₀ ℓ) + q₀ n * (A n ℓ * q₀ ℓ))) +
               (g ℓ * (p₀ ℓ * (A n ℓ * p₀ n) + q₀ ℓ * (A n ℓ * q₀ n))) := by
            intro n ℓ
            by_cases hnl : n = ℓ
            · subst hnl; simp [hA_diag]
            · simp only [hnl, ↓reduceIte]; ring
          simp_rw [hA0, Finset.sum_add_distrib, Finset.sum_neg_distrib]
          congr 1
          · congr 1; apply Finset.sum_congr rfl; intro n _
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro ℓ _
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [h1]
        have hfirst : ∀ n : ι,
            p₀ n * (∑ ℓ : ι, A n ℓ * p₀ ℓ) + q₀ n * (∑ ℓ : ι, A n ℓ * q₀ ℓ) = 0 := by
          intro n; rw [heq_p n, heq_q n]; ring
        have hsecond : ∀ ℓ : ι,
            p₀ ℓ * (∑ n : ι, A n ℓ * p₀ n) + q₀ ℓ * (∑ n : ι, A n ℓ * q₀ n) = 0 := by
          intro ℓ
          have hs1 : ∑ n : ι, A n ℓ * p₀ n = - ∑ n : ι, A ℓ n * p₀ n := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro n _; rw [hA_skew ℓ n]; ring
          have hs2 : ∑ n : ι, A n ℓ * q₀ n = - ∑ n : ι, A ℓ n * q₀ n := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro n _; rw [hA_skew ℓ n]; ring
          rw [hs1, hs2, heq_p ℓ, heq_q ℓ]; ring
        simp [hfirst, hsecond]
      -- Bound diagonal + remaining off-diagonal by 5/6 + 2 * (17/5) ≤ 9
      let t : ι → ℝ := fun r => Real.sqrt (p₀ r ^ 2 + q₀ r ^ 2)
      have ht_nn : ∀ r, 0 ≤ t r := fun r => Real.sqrt_nonneg _
      have ht_sq : ∑ r : ι, t r ^ 2 = 1 := by
        have : ∀ r : ι, t r ^ 2 = p₀ r ^ 2 + q₀ r ^ 2 :=
          fun r => Real.sq_sqrt (by positivity)
        simp_rw [this]; exact hnorm1
      have hdiag_le : (∑ n : ι, (p₀ n ^ 2 + q₀ n ^ 2) * (∑ m : ι, A m n * A m n)) ≤ 67 / 108 := by
        have hC_diag : ∀ n : ι, (∑ m : ι, A m n * A m n) ≤ 67 / 108 := by
          intro n
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
          simp only [hA_diag, mul_zero, zero_add]
          have heq : ∑ m ∈ Finset.univ.erase n, A m n * A m n =
              δ n * ∑ m ∈ Finset.univ.erase n, δ m / Real.sin (Real.pi * (α n - α m)) ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro m hm
            have hmn : m ≠ n := Finset.ne_of_mem_erase hm
            simp only [A, hmn, ↓reduceIte]
            have hs : Real.sin (Real.pi * (α m - α n)) ^ 2 =
                Real.sin (Real.pi * (α n - α m)) ^ 2 := by
              rw [show Real.pi * (α m - α n) = -(Real.pi * (α n - α m)) by ring,
                Real.sin_neg, neg_sq]
            calc (h m * h n / Real.sin (Real.pi * (α m - α n))) *
                  (h m * h n / Real.sin (Real.pi * (α m - α n)))
                = h n ^ 2 * (h m ^ 2 / Real.sin (Real.pi * (α m - α n)) ^ 2) := by ring
              _ = δ n * (δ m / Real.sin (Real.pi * (α n - α m)) ^ 2) := by
                  rw [hh_sq n, hh_sq m, hs]
          rw [heq]
          exact two_sided_sin_sq_le α δ hδ_pos hsep n
        calc (∑ n : ι, (p₀ n ^ 2 + q₀ n ^ 2) * (∑ m : ι, A m n * A m n))
            ≤ ∑ n : ι, (p₀ n ^ 2 + q₀ n ^ 2) * (67 / 108 : ℝ) := by
              apply Finset.sum_le_sum; intro n _
              exact mul_le_mul_of_nonneg_left (hC_diag n) (by positivity)
          _ = (∑ n : ι, (p₀ n ^ 2 + q₀ n ^ 2)) * (67 / 108 : ℝ) := by rw [← Finset.sum_mul]
          _ = 67 / 108 := by rw [hnorm1, one_mul]
      have hoff_le : (∑ n : ι, ∑ ℓ : ι,
          if n = ℓ then (0 : ℝ)
          else (p₀ n * p₀ ℓ + q₀ n * q₀ ℓ) *
            (h n * h ℓ * (δ n + δ ℓ) * Real.cos (Real.pi * (α n - α ℓ)) /
              Real.sin (Real.pi * (α n - α ℓ)) ^ 2)) ≤
          2 * (∑ n : ι, ∑ ℓ : ι,
            if n = ℓ then (0 : ℝ)
            else h n ^ 3 * h ℓ * t n * t ℓ / Real.sin (Real.pi * (α n - α ℓ)) ^ 2) := by
        have hstep : (∑ n : ι, ∑ ℓ : ι,
            if n = ℓ then (0 : ℝ)
            else (p₀ n * p₀ ℓ + q₀ n * q₀ ℓ) *
              (h n * h ℓ * (δ n + δ ℓ) * Real.cos (Real.pi * (α n - α ℓ)) /
                Real.sin (Real.pi * (α n - α ℓ)) ^ 2)) ≤
            (∑ n : ι, ∑ ℓ : ι,
              if n = ℓ then (0 : ℝ)
              else h n ^ 3 * h ℓ * t n * t ℓ / Real.sin (Real.pi * (α n - α ℓ)) ^ 2) +
            (∑ n : ι, ∑ ℓ : ι,
              if n = ℓ then (0 : ℝ)
              else h n * h ℓ ^ 3 * t n * t ℓ / Real.sin (Real.pi * (α n - α ℓ)) ^ 2) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_le_sum; intro n _
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_le_sum; intro ℓ _
          split_ifs with hnl
          · norm_num
          · refine le_trans (le_abs_self _) ?_
            have habs_pq : |p₀ n * p₀ ℓ + q₀ n * q₀ ℓ| ≤ t n * t ℓ :=
              abs_inner_two_le_sqrt_mul_sqrt (p₀ n) (q₀ n) (p₀ ℓ) (q₀ ℓ)
            have habs_cos : |Real.cos (Real.pi * (α n - α ℓ))| ≤ 1 :=
              Real.abs_cos_le_one _
            have hpos_coef : 0 ≤ h n * h ℓ * (δ n + δ ℓ) /
                Real.sin (Real.pi * (α n - α ℓ)) ^ 2 := by
              have := Real.sqrt_nonneg (δ n); have := Real.sqrt_nonneg (δ ℓ)
              have := hδ_pos n; have := hδ_pos ℓ; positivity
            have hrw : |(p₀ n * p₀ ℓ + q₀ n * q₀ ℓ) *
                (h n * h ℓ * (δ n + δ ℓ) * Real.cos (Real.pi * (α n - α ℓ)) /
                  Real.sin (Real.pi * (α n - α ℓ)) ^ 2)| =
                |p₀ n * p₀ ℓ + q₀ n * q₀ ℓ| * |Real.cos (Real.pi * (α n - α ℓ))| *
                  (h n * h ℓ * (δ n + δ ℓ) / Real.sin (Real.pi * (α n - α ℓ)) ^ 2) := by
              have : (p₀ n * p₀ ℓ + q₀ n * q₀ ℓ) *
                  (h n * h ℓ * (δ n + δ ℓ) * Real.cos (Real.pi * (α n - α ℓ)) /
                    Real.sin (Real.pi * (α n - α ℓ)) ^ 2) =
                  (p₀ n * p₀ ℓ + q₀ n * q₀ ℓ) * Real.cos (Real.pi * (α n - α ℓ)) *
                    (h n * h ℓ * (δ n + δ ℓ) / Real.sin (Real.pi * (α n - α ℓ)) ^ 2) := by ring
              rw [this, abs_mul, abs_mul, abs_of_nonneg hpos_coef]
            rw [hrw]
            have hm1 : |p₀ n * p₀ ℓ + q₀ n * q₀ ℓ| * |Real.cos (Real.pi * (α n - α ℓ))| ≤
                t n * t ℓ := by
              calc |p₀ n * p₀ ℓ + q₀ n * q₀ ℓ| * |Real.cos (Real.pi * (α n - α ℓ))|
                  ≤ (t n * t ℓ) * 1 := mul_le_mul habs_pq habs_cos (abs_nonneg _)
                    (mul_nonneg (ht_nn n) (ht_nn ℓ))
                _ = t n * t ℓ := mul_one _
            have hm2 := mul_le_mul_of_nonneg_right hm1 hpos_coef
            refine le_trans hm2 (le_of_eq ?_)
            rw [← hh_sq n, ← hh_sq ℓ]
            ring
        have hsymm : (∑ n : ι, ∑ ℓ : ι,
            if n = ℓ then (0 : ℝ)
            else h n * h ℓ ^ 3 * t n * t ℓ / Real.sin (Real.pi * (α n - α ℓ)) ^ 2) =
            (∑ n : ι, ∑ ℓ : ι,
              if n = ℓ then (0 : ℝ)
              else h n ^ 3 * h ℓ * t n * t ℓ / Real.sin (Real.pi * (α n - α ℓ)) ^ 2) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro ℓ _
          apply Finset.sum_congr rfl; intro n _
          by_cases hnl : n = ℓ
          · subst hnl; simp
          · have hln : ℓ ≠ n := Ne.symm hnl
            simp only [hnl, hln, ↓reduceIte]
            have hs : Real.sin (Real.pi * (α n - α ℓ)) ^ 2 =
                Real.sin (Real.pi * (α ℓ - α n)) ^ 2 := by
              rw [show Real.pi * (α n - α ℓ) = -(Real.pi * (α ℓ - α n)) by ring,
                Real.sin_neg, neg_sq]
            rw [hs]; ring
        linarith
      -- Assemble Λ² ≤ 5/6 + 2 * (17/5) ≤ 9
      have hdecomp : Λ ^ 2 =
          (∑ n : ι, (p₀ n ^ 2 + q₀ n ^ 2) * (∑ m : ι, A m n * A m n)) +
          (∑ n : ι, ∑ ℓ : ι,
            if n = ℓ then (0 : ℝ)
            else (p₀ n * p₀ ℓ + q₀ n * q₀ ℓ) * (-(g n - g ℓ) * A n ℓ)) +
          (∑ n : ι, ∑ ℓ : ι,
            if n = ℓ then (0 : ℝ)
            else (p₀ n * p₀ ℓ + q₀ n * q₀ ℓ) *
              (h n * h ℓ * (δ n + δ ℓ) * Real.cos (Real.pi * (α n - α ℓ)) /
                Real.sin (Real.pi * (α n - α ℓ)) ^ 2)) := by
        rw [hΛ2_sum, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro n _
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
        have hrhs : (p₀ n ^ 2 + q₀ n ^ 2) * (∑ m : ι, A m n * A m n) +
            ((∑ ℓ : ι, if n = ℓ then (0 : ℝ)
                else (p₀ n * p₀ ℓ + q₀ n * q₀ ℓ) * (-(g n - g ℓ) * A n ℓ)) +
             (∑ ℓ : ι, if n = ℓ then (0 : ℝ)
                else (p₀ n * p₀ ℓ + q₀ n * q₀ ℓ) *
                  (h n * h ℓ * (δ n + δ ℓ) * Real.cos (Real.pi * (α n - α ℓ)) /
                    Real.sin (Real.pi * (α n - α ℓ)) ^ 2))) =
            (p₀ n * p₀ n + q₀ n * q₀ n) * (∑ m : ι, A m n * A m n) +
            ∑ ℓ ∈ Finset.univ.erase n,
              (p₀ n * p₀ ℓ + q₀ n * q₀ ℓ) * (∑ m : ι, A m n * A m ℓ) := by
          congr 1
          · ring
          · rw [← Finset.sum_add_distrib,
              ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
            simp only [↓reduceIte, add_zero, zero_add]
            apply Finset.sum_congr rfl; intro ℓ hℓ
            have hnl : n ≠ ℓ := (Finset.ne_of_mem_erase hℓ).symm
            simp only [hnl, ↓reduceIte]
            rw [hC_off n ℓ hnl]; ring
        linarith
      have hU_bound := self_bounding_U_le α δ hδ_pos hsep t ht_nn ht_sq
      have hΛ2_le : Λ ^ 2 ≤ (12 / 5 : ℝ) ^ 2 := by
        rw [hdecomp, hcomm_zero, add_zero]
        dsimp only [h] at hoff_le
        linarith
      nlinarith


/-! ### 5. Exponential phase `e(x)`, Dirichlet kernel identity, and Weighted Large Sieve -/

/-- Additive character `e(x) = exp(2π i x)` on `ℝ`. -/
def eChar (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

lemma eChar_add (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma eChar_neg (x : ℝ) : eChar (-x) = (starRingEnd ℂ) (eChar x) := by
  unfold eChar
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma norm_eChar (x : ℝ) : ‖eChar x‖ = 1 := by
  unfold eChar
  have : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [this]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

lemma eChar_zero : eChar 0 = 1 := by
  unfold eChar; simp

lemma eChar_half_sub_neg_half (t : ℝ) :
    eChar (t / 2) - eChar (-t / 2) = 2 * Complex.I * (Real.sin (Real.pi * t) : ℂ) := by
  unfold eChar
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((t / 2 : ℝ) : ℂ) =
      (((Real.pi * t : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((-t / 2 : ℝ) : ℂ) =
      (((-(Real.pi * t) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  ring

lemma dirichlet_shifted_sum_mul (M : ℤ) (N : ℕ) (β : ℝ) :
    (2 * Complex.I * (Real.sin (Real.pi * β) : ℂ)) *
        (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), eChar ((n : ℝ) * β)) =
      eChar (((M : ℝ) + ((N : ℝ) + 1) / 2) * β) *
        (2 * Complex.I * (Real.sin (Real.pi * (N : ℝ) * β) : ℂ)) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    have hIoc : Finset.Ioc M (M + ((N + 1 : ℕ) : ℤ)) =
        insert (M + (N : ℤ) + 1) (Finset.Ioc M (M + (N : ℤ))) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnotMem : M + (N : ℤ) + 1 ∉ Finset.Ioc M (M + (N : ℤ)) := by
      simp [Finset.mem_Ioc]
    rw [hIoc, Finset.sum_insert hnotMem, mul_add, ih]
    have hs1 : 2 * Complex.I * (Real.sin (Real.pi * β) : ℂ) =
        eChar (β / 2) - eChar (-β / 2) := (eChar_half_sub_neg_half β).symm
    have hsN : 2 * Complex.I * (Real.sin (Real.pi * (N : ℝ) * β) : ℂ) =
        eChar (((N : ℝ) * β) / 2) - eChar (-(((N : ℝ) * β) / 2)) := by
      rw [show Real.pi * (N : ℝ) * β = Real.pi * ((N : ℝ) * β) by ring]
      simpa [neg_div] using (eChar_half_sub_neg_half ((N : ℝ) * β)).symm
    have hsN1 : 2 * Complex.I * (Real.sin (Real.pi * ((N + 1 : ℕ) : ℝ) * β) : ℂ) =
        eChar (((((N + 1 : ℕ) : ℝ) * β) / 2)) - eChar (-((((N + 1 : ℕ) : ℝ) * β) / 2)) := by
      rw [show Real.pi * ((N + 1 : ℕ) : ℝ) * β = Real.pi * (((N + 1 : ℕ) : ℝ) * β) by ring]
      simpa [neg_div] using (eChar_half_sub_neg_half (((N + 1 : ℕ) : ℝ) * β)).symm
    rw [hs1, hsN, hsN1]
    simp only [mul_sub, sub_mul, ← eChar_add]
    have ha1 : (((M : ℝ) + ((N : ℝ) + 1) / 2) * β + -(N * β / 2)) = ((M : ℝ) + 1 / 2) * β := by
      ring
    have ha2 : (((M : ℝ) + ((N : ℝ) + 1) / 2) * β + (N * β / 2)) =
        ((M : ℝ) + (N : ℝ) + 1 / 2) * β := by ring
    have ha3 : (β / 2 + ((M + (N : ℤ) + 1 : ℤ) : ℝ) * β) =
        ((M : ℝ) + (N : ℝ) + 3 / 2) * β := by push_cast; ring
    have ha4 : (-β / 2 + ((M + (N : ℤ) + 1 : ℤ) : ℝ) * β) =
        ((M : ℝ) + (N : ℝ) + 1 / 2) * β := by push_cast; ring
    have ha5 : (((M : ℝ) + (((N + 1 : ℕ) : ℝ) + 1) / 2) * β + (((N + 1 : ℕ) : ℝ) * β / 2)) =
        ((M : ℝ) + (N : ℝ) + 3 / 2) * β := by push_cast; ring
    have ha6 : (((M : ℝ) + (((N + 1 : ℕ) : ℝ) + 1) / 2) * β + -(((N + 1 : ℕ) : ℝ) * β / 2)) =
        ((M : ℝ) + 1 / 2) * β := by push_cast; ring
    rw [ha1, ha2, ha3, ha4, ha5, ha6]
    ring

lemma dirichlet_shifted_sum (M : ℤ) (N : ℕ) {β : ℝ} (hsin : Real.sin (Real.pi * β) ≠ 0) :
    (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), eChar ((n : ℝ) * β)) =
      eChar (((M : ℝ) + ((N : ℝ) + 1) / 2) * β) *
        (((Real.sin (Real.pi * (N : ℝ) * β) / Real.sin (Real.pi * β) : ℝ) : ℂ)) := by
  have hmul := dirichlet_shifted_sum_mul M N β
  have hsc : (Real.sin (Real.pi * β) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hne : 2 * Complex.I * (Real.sin (Real.pi * β) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hsc
  apply mul_left_cancel₀ hne
  rw [hmul, Complex.ofReal_div]
  calc eChar (((M : ℝ) + ((N : ℝ) + 1) / 2) * β) *
        (2 * Complex.I * (Real.sin (Real.pi * (N : ℝ) * β) : ℂ))
      = (2 * Complex.I * (Real.sin (Real.pi * β) : ℂ)) *
        (eChar (((M : ℝ) + ((N : ℝ) + 1) / 2) * β) *
          ((Real.sin (Real.pi * (N : ℝ) * β) : ℂ) * ((Real.sin (Real.pi * β) : ℂ))⁻¹)) := by
        have hinv : (Real.sin (Real.pi * β) : ℂ) * ((Real.sin (Real.pi * β) : ℂ))⁻¹ = 1 :=
          mul_inv_cancel₀ hsc
        linear_combination (2 * Complex.I * eChar (((M : ℝ) + ((N : ℝ) + 1) / 2) * β) *
          (Real.sin (Real.pi * (N : ℝ) * β) : ℂ)) * hinv.symm
    _ = 2 * Complex.I * (Real.sin (Real.pi * β) : ℂ) *
        (eChar (((M : ℝ) + ((N : ℝ) + 1) / 2) * β) *
          ((Real.sin (Real.pi * (N : ℝ) * β) : ℂ) / (Real.sin (Real.pi * β) : ℂ))) := by
        rw [← div_eq_mul_inv]

theorem dual_weighted_large_sieve {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α δ : ι → ℝ) (hδ_pos : ∀ r, 0 < δ r)
    (hsep : ∀ r s, r ≠ s → ∀ k : ℤ, δ r ≤ |α r - α s - (k : ℝ)|)
    (M : ℤ) (N : ℕ) (w : ι → ℂ) :
    (∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
      ‖∑ r : ι, w r * eChar ((n : ℝ) * α r)‖ ^ 2) ≤
      ∑ r : ι, ((N : ℝ) + (12 / 5 : ℝ) / δ r) * ‖w r‖ ^ 2 := by
  let I := Finset.Ioc M (M + (N : ℤ))
  have hc : I.card = N := by
    simp only [I, Int.card_Ioc]
    omega
  have hexpand : (∑ n ∈ I, ‖∑ r : ι, w r * eChar ((n : ℝ) * α r)‖ ^ 2) =
      (N : ℝ) * (∑ r : ι, ‖w r‖ ^ 2) +
      ∑ r : ι, ∑ s : ι, if r = s then (0 : ℝ)
        else (w r * (starRingEnd ℂ) (w s) *
          (∑ n ∈ I, eChar ((n : ℝ) * (α r - α s)))).re := by
    have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * (starRingEnd ℂ) z).re := by
      intro z
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have h0 : (∑ n ∈ I, ‖∑ r : ι, w r * eChar ((n : ℝ) * α r)‖ ^ 2) =
        ∑ n ∈ I, ((∑ r : ι, w r * eChar ((n : ℝ) * α r)) *
          (starRingEnd ℂ) (∑ s : ι, w s * eChar ((n : ℝ) * α s))).re := by
      apply Finset.sum_congr rfl; intro n _; exact hnorm_sq _
    rw [h0]
    have h1 : (∑ n ∈ I, ((∑ r : ι, w r * eChar ((n : ℝ) * α r)) *
        (starRingEnd ℂ) (∑ s : ι, w s * eChar ((n : ℝ) * α s))).re) =
        ∑ r : ι, ∑ s : ι, (w r * (starRingEnd ℂ) (w s) *
          ∑ n ∈ I, eChar ((n : ℝ) * (α r - α s))).re := by
      trans (∑ n ∈ I, ∑ r : ι, ∑ s : ι,
          (w r * (starRingEnd ℂ) (w s) * eChar ((n : ℝ) * (α r - α s)))).re
      · rw [Complex.re_sum]
        apply Finset.sum_congr rfl; intro n _
        rw [map_sum, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl; intro r _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro s _
        rw [map_mul, ← eChar_neg, ← mul_assoc]
        have he : w r * eChar ((n : ℝ) * α r) * (starRingEnd ℂ) (w s) *
            eChar (-((n : ℝ) * α s)) =
            w r * (starRingEnd ℂ) (w s) * (eChar ((n : ℝ) * α r) * eChar (-((n : ℝ) * α s))) := by
          ring
        rw [he, ← eChar_add]
        congr 2; ring
      · rw [Finset.sum_comm]
        conv_lhs => arg 1; arg 2; ext r; rw [Finset.sum_comm]
        simp only [Complex.re_sum, ← Finset.mul_sum]
    rw [h1]
    have hsplit : ∀ r : ι,
        (∑ s : ι, (w r * (starRingEnd ℂ) (w s) *
          ∑ n ∈ I, eChar ((n : ℝ) * (α r - α s))).re) =
        (N : ℝ) * ‖w r‖ ^ 2 +
        ∑ s : ι, if r = s then (0 : ℝ)
          else (w r * (starRingEnd ℂ) (w s) *
            (∑ n ∈ I, eChar ((n : ℝ) * (α r - α s)))).re := by
      intro r
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
      congr 1
      · have he0 : ∑ n ∈ I, eChar ((n : ℝ) * (α r - α r)) = (N : ℂ) := by
          simp [eChar_zero, hc]
        rw [he0]
        rw [Complex.mul_conj, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
          Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        ring
      · symm
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
        simp only [↓reduceIte, zero_add]
        apply Finset.sum_congr rfl; intro s hs
        have hrs : r ≠ s := (Finset.ne_of_mem_erase hs).symm
        simp [hrs]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexpand]
  let z : ι → ℂ := fun r => w r * eChar (((M : ℝ) + ((N : ℝ) + 1) / 2) * α r)
  have hnorm_z : ∀ r : ι, (z r).re ^ 2 + (z r).im ^ 2 = ‖w r‖ ^ 2 := by
    intro r
    have h1 : (z r).re ^ 2 + (z r).im ^ 2 = ‖z r‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [h1]
    simp [z, norm_eChar]
  let ξ : ι → ℝ := fun r => (z r).re / Real.sqrt (δ r)
  let η : ι → ℝ := fun r => (z r).im / Real.sqrt (δ r)
  let sn : ι → ℝ := fun r => Real.sin (Real.pi * (N : ℝ) * α r)
  let cs : ι → ℝ := fun r => Real.cos (Real.pi * (N : ℝ) * α r)
  let A : ι → ι → ℝ := fun r s =>
    if r = s then 0 else Real.sqrt (δ r) * Real.sqrt (δ s) / Real.sin (Real.pi * (α r - α s))
  have hA_skew : ∀ r s, A s r = -A r s := by
    intro r s
    by_cases hrs : r = s
    · subst hrs; simp [A]
    · have hsr : s ≠ r := Ne.symm hrs
      simp only [A, hrs, hsr, ↓reduceIte]
      rw [show Real.pi * (α s - α r) = -(Real.pi * (α r - α s)) by ring,
        Real.sin_neg, div_neg, mul_comm (Real.sqrt (δ s)) (Real.sqrt (δ r))]
  have hoff_eq : (∑ r : ι, ∑ s : ι, if r = s then (0 : ℝ)
      else (w r * (starRingEnd ℂ) (w s) *
        (∑ n ∈ I, eChar ((n : ℝ) * (α r - α s)))).re) =
      2 * (∑ r : ι, ∑ s : ι, A r s * (ξ r * sn r) * (ξ s * cs s)) +
      2 * (∑ r : ι, ∑ s : ι, A r s * (η r * sn r) * (η s * cs s)) := by
    have hterm : ∀ r s : ι,
        (if r = s then (0 : ℝ)
         else (w r * (starRingEnd ℂ) (w s) *
           (∑ n ∈ I, eChar ((n : ℝ) * (α r - α s)))).re) =
        A r s * ((ξ r * sn r) * (ξ s * cs s) - (ξ r * cs r) * (ξ s * sn s)) +
        A r s * ((η r * sn r) * (η s * cs s) - (η r * cs r) * (η s * sn s)) := by
      intro r s
      by_cases hrs : r = s
      · subst hrs; simp [A]
      · simp only [hrs, ↓reduceIte, A]
        have hsin0 : Real.sin (Real.pi * (α r - α s)) ≠ 0 :=
          sin_pi_diff_ne_zero α δ hδ_pos hsep hrs
        rw [dirichlet_shifted_sum M N hsin0]
        have hphase : w r * (starRingEnd ℂ) (w s) *
            (eChar (((M : ℝ) + ((N : ℝ) + 1) / 2) * (α r - α s)) *
              (((Real.sin (Real.pi * (N : ℝ) * (α r - α s)) /
                Real.sin (Real.pi * (α r - α s)) : ℝ) : ℂ))) =
            (z r * (starRingEnd ℂ) (z s)) *
              (((Real.sin (Real.pi * (N : ℝ) * (α r - α s)) /
                Real.sin (Real.pi * (α r - α s)) : ℝ) : ℂ)) := by
          simp only [z, map_mul, ← eChar_neg]
          have hsplit_e : eChar (((M : ℝ) + ((N : ℝ) + 1) / 2) * (α r - α s)) =
              eChar (((M : ℝ) + ((N : ℝ) + 1) / 2) * α r) *
              eChar (-(((M : ℝ) + ((N : ℝ) + 1) / 2) * α s)) := by
            rw [← eChar_add]; congr 1; ring
          rw [hsplit_e]; ring
        rw [hphase]
        have hmul_re : ∀ (c : ℂ) (x : ℝ), (c * (x : ℂ)).re = c.re * x := by
          intro c x; simp [Complex.mul_re]
        rw [hmul_re]
        have hre_zz : (z r * (starRingEnd ℂ) (z s)).re =
            (z r).re * (z s).re + (z r).im * (z s).im := by
          simp [Complex.mul_re]
        have hs_diff : Real.sin (Real.pi * (N : ℝ) * (α r - α s)) =
            sn r * cs s - cs r * sn s := by
          dsimp only [sn, cs]
          rw [show Real.pi * (N : ℝ) * (α r - α s) =
            Real.pi * (N : ℝ) * α r - Real.pi * (N : ℝ) * α s by ring, Real.sin_sub]
        have hz_re : ∀ k, (z k).re = Real.sqrt (δ k) * ξ k := by
          intro k; dsimp only [ξ]
          field_simp [ne_of_gt (Real.sqrt_pos.mpr (hδ_pos k))]
        have hz_im : ∀ k, (z k).im = Real.sqrt (δ k) * η k := by
          intro k; dsimp only [η]
          field_simp [ne_of_gt (Real.sqrt_pos.mpr (hδ_pos k))]
        rw [hre_zz, hs_diff, hz_re r, hz_re s, hz_im r, hz_im s]
        ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hantisym : ∀ p q : ι → ℝ,
        (∑ r : ι, ∑ s : ι, A r s * (p r * q s - q r * p s)) =
        2 * ∑ r : ι, ∑ s : ι, A r s * p r * q s := by
      intro p q
      have h1 : (∑ r : ι, ∑ s : ι, A r s * (p r * q s - q r * p s)) =
          (∑ r : ι, ∑ s : ι, A r s * p r * q s) -
          (∑ r : ι, ∑ s : ι, A r s * q r * p s) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        congr 1 <;> (apply Finset.sum_congr rfl; intro r _; apply Finset.sum_congr rfl; intro s _; ring)
      have h2 : (∑ r : ι, ∑ s : ι, A r s * q r * p s) =
          -(∑ s : ι, ∑ r : ι, A s r * p s * q r) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro s _
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro r _
        rw [hA_skew r s]; ring
      linarith
    rw [hantisym (fun r => ξ r * sn r) (fun r => ξ r * cs r),
        hantisym (fun r => η r * sn r) (fun r => η r * cs r)]
  rw [hoff_eq]
  have hb1 := skew_hilbert_torus_le_three α δ hδ_pos hsep
    (fun r => ξ r * sn r) (fun r => ξ r * cs r)
  have hb2 := skew_hilbert_torus_le_three α δ hδ_pos hsep
    (fun r => η r * sn r) (fun r => η r * cs r)
  have hpyth : ∀ f : ι → ℝ,
      ∑ r : ι, ((f r * sn r) ^ 2 + (f r * cs r) ^ 2) = ∑ r : ι, f r ^ 2 := by
    intro f
    apply Finset.sum_congr rfl; intro r _
    calc (f r * sn r) ^ 2 + (f r * cs r) ^ 2
        = f r ^ 2 * (sn r ^ 2 + cs r ^ 2) := by ring
      _ = f r ^ 2 * 1 := by rw [Real.sin_sq_add_cos_sq]
      _ = f r ^ 2 := mul_one _
  rw [hpyth ξ] at hb1
  rw [hpyth η] at hb2
  have hsum_ξη : ∑ r : ι, ξ r ^ 2 + ∑ r : ι, η r ^ 2 =
      ∑ r : ι, ‖w r‖ ^ 2 / δ r := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _
    dsimp only [ξ, η]
    rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (le_of_lt (hδ_pos r)), hnorm_z r]
  have hcomb : (N : ℝ) * (∑ r : ι, ‖w r‖ ^ 2) + (12 / 5 : ℝ) * (∑ r : ι, ‖w r‖ ^ 2 / δ r) =
      ∑ r : ι, ((N : ℝ) + (12 / 5 : ℝ) / δ r) * ‖w r‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _; ring
  dsimp only [A] at hb1 hb2 ⊢
  linarith

/-- **Montgomery–Vaughan Weighted Large Sieve Inequality (`c = 12 / 5 = 2.4`)**:
For frequencies `α : ι → ℝ` with torus spacings `δ r > 0` (`δ r ≤ |α r - α s - k|` for `r ≠ s`
and `k ∈ ℤ`),
$$
  \sum_{r \in \iota} \frac{\left|\sum_{n \in (M, M + N]} a_n e(n \alpha_r)\right|^2}{N + (12 / 5) / \delta_r}
  \le \sum_{n \in (M, M + N]} |a_n|^2.
$$ -/
theorem weighted_large_sieve {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α δ : ι → ℝ) (hδ_pos : ∀ r, 0 < δ r)
    (hsep : ∀ r s, r ≠ s → ∀ k : ℤ, δ r ≤ |α r - α s - (k : ℝ)|)
    (M : ℤ) (N : ℕ) (a : ℤ → ℂ) :
    (∑ r : ι,
      ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), a n * eChar ((n : ℝ) * α r)‖ ^ 2 /
        ((N : ℝ) + (12 / 5 : ℝ) / δ r)) ≤
      ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), ‖a n‖ ^ 2 := by
  let I := Finset.Ioc M (M + (N : ℤ))
  let S : ι → ℂ := fun r => ∑ n ∈ I, a n * eChar ((n : ℝ) * α r)
  let D : ι → ℝ := fun r => (N : ℝ) + (12 / 5 : ℝ) / δ r
  have hD_pos : ∀ r, 0 < D r := by
    intro r; dsimp only [D]; have := hδ_pos r; positivity
  let v : ι → ℂ := fun r => (starRingEnd ℂ) (S r) / ((D r : ℝ) : ℂ)
  set LHS : ℝ := ∑ r : ι, ‖S r‖ ^ 2 / D r with hLHS_def
  have hLHS_nn : 0 ≤ LHS :=
    Finset.sum_nonneg fun r _ => div_nonneg (sq_nonneg _) (le_of_lt (hD_pos r))
  have hpair_eq : ((LHS : ℝ) : ℂ) = ∑ n ∈ I, a n * (∑ r : ι, v r * eChar ((n : ℝ) * α r)) := by
    have h1 : ((LHS : ℝ) : ℂ) = ∑ r : ι, v r * S r := by
      rw [hLHS_def]
      push_cast
      apply Finset.sum_congr rfl; intro r _
      dsimp only [v]
      rw [div_mul_eq_mul_div, mul_comm ((starRingEnd ℂ) (S r)) (S r),
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [h1]
    trans ∑ r : ι, ∑ n ∈ I, a n * (v r * eChar ((n : ℝ) * α r))
    · apply Finset.sum_congr rfl; intro r _
      dsimp only [S]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n _; ring
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro n _
      rw [Finset.mul_sum]
  have hnorm_LHS : LHS ≤ ∑ n ∈ I, ‖a n‖ * ‖∑ r : ι, v r * eChar ((n : ℝ) * α r)‖ := by
    have h1 : LHS = ‖((LHS : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hLHS_nn]
    rw [h1, hpair_eq]
    refine le_trans (norm_sum_le I _) ?_
    apply Finset.sum_le_sum; intro n _
    rw [norm_mul]
  have hCS : LHS ^ 2 ≤ (∑ n ∈ I, ‖a n‖ ^ 2) *
      (∑ n ∈ I, ‖∑ r : ι, v r * eChar ((n : ℝ) * α r)‖ ^ 2) := by
    have hsq := pow_le_pow_left₀ hLHS_nn hnorm_LHS 2
    exact le_trans hsq (Finset.sum_mul_sq_le_sq_mul_sq I
      (fun n => ‖a n‖) (fun n => ‖∑ r : ι, v r * eChar ((n : ℝ) * α r)‖))
  have hdual := dual_weighted_large_sieve α δ hδ_pos hsep M N v
  have hv_norm : ∑ r : ι, D r * ‖v r‖ ^ 2 = LHS := by
    rw [hLHS_def]
    apply Finset.sum_congr rfl; intro r _
    dsimp only [v]
    rw [norm_div, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt (hD_pos r)), div_pow]
    field_simp [ne_of_gt (hD_pos r)]
  dsimp only [I, D] at hCS hv_norm ⊢
  rw [hv_norm] at hdual
  have hA_nn : 0 ≤ ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), ‖a n‖ ^ 2 :=
    Finset.sum_nonneg fun n _ => sq_nonneg _
  have hquad : LHS ^ 2 ≤ (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), ‖a n‖ ^ 2) * LHS :=
    le_trans hCS (mul_le_mul_of_nonneg_left hdual hA_nn)
  by_cases hL0 : LHS = 0
  · rw [hL0]; exact hA_nn
  · have hL_pos : 0 < LHS := lt_of_le_of_ne hLHS_nn (Ne.symm hL0)
    nlinarith

end
end MontgomeryVaughan1973.v1.WeightedLargeSieve
