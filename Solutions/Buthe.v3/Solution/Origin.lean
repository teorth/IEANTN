/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Solution.Weight

noncomputable section
open Finset

namespace Cancel

/-- The sum through `n`, expressed in terms of the remainder `r = 1/s - n`. -/
private def partialWeight (s r : ℝ) : ℝ :=
  -1/8 + s/6 + s^3 * (r^2 * (1 - r)^2 / 4 - 1/24) +
    s^4 * (r/24 - 5*r^3/12 + 5*r^4/8 - r^5/4)

private theorem sum_w_eq {s : ℝ} (hs : 0 < s) (n : ℕ) (hn : n * s ≤ 1) :
    ∑ k ∈ Icc 1 n, w (k * s) = partialWeight s (1/s - n) := by
  induction n with
  | zero =>
    simp [partialWeight]
    field_simp
    ring
  | succ n ih =>
    have hn' : (n : ℝ) * s ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n.le_succ) hs.le).trans hn
    have hstep : (↑(n + 1) : ℝ) * s = 1 - (1/s - n - 1)*s := by
      rw [Nat.cast_succ]
      field_simp
      ring
    rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih hn', w, ite_eq_left hn, hstep,
      Nat.cast_succ, ← sub_sub]
    generalize 1/s - (n : ℝ) = r
    unfold partialWeight
    ring

theorem continuousWithinAt_W_zero : ContinuousWithinAt W (Set.Ici 0) 0 := by
  -- Compare the polynomial at `(s,r)` and `(0,r)` with the same fractional part.
  have hc : Continuous (fun p : ℝ × ℝ => partialWeight p.1 p.2) := by
    unfold partialWeight
    fun_prop
  have hu := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).uniformContinuousOn_of_continuous hc.continuousOn
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro s hs hd
  rcases (Set.mem_Ici.mp hs).eq_or_lt with rfl | hs
  · simpa using hε
  obtain ⟨hsδ, hs1⟩ := lt_min_iff.mp hd
  rw [Real.dist_eq, sub_zero, abs_of_pos hs] at hs1
  have hf := Nat.floor_le (show 0 ≤ 1/s by positivity)
  let r := 1/s - ⌊1/s⌋₊
  have hr : r ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hf, (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)).le⟩
  have h0 : W 0 = partialWeight 0 r := by simp [W, partialWeight]
  rw [h0, W, ite_eq_right hs.ne', sum_w_eq hs _ ((le_div_iff₀ hs).mp hf)]
  apply H (s, r) ⟨⟨hs.le, hs1.le⟩, hr⟩ (0, r) ⟨⟨le_rfl, zero_le_one⟩, hr⟩
  simpa [Prod.dist_eq, max_lt_iff, hδ] using hsδ

end Cancel
