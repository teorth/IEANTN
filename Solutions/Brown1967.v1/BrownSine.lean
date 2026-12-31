/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Sampling

/-! A uniform bound for the partial sums of `∑ sin(n y)/n`.
Split at the reciprocal of `|sin(y/2)|`, so there is no choice of a branch for `y`. -/

open Real Finset
namespace Brown1967.Sampling

private theorem term_le (y : ℝ) (n : ℕ) :
    |sin (n * y) / (n : ℝ)| ≤ 2 * |sin (y / 2)| := by
  have h : |sin (n * y)| ≤ 2 * |sin (y / 2)| * n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hy : |sin y| ≤ 2 * |sin (y / 2)| := by
        calc
          _ = |sin (2 * (y / 2))| := by rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
          _ ≤ _ := by
            rw [sin_two_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (2:ℝ) > 0)]
            exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
      rw [Nat.cast_succ, add_mul, one_mul, sin_add, mul_add, mul_one]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ih
      · rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans hy
  rcases n.eq_zero_or_pos with hn | hn
  · simp [hn]
  rw [abs_div, Nat.abs_cast]
  exact (div_le_iff₀ (by positivity)).mpr h

private theorem sine_partial (y : ℝ) (n : ℕ) :
    |sin (y / 2)| * |∑ i ∈ range n, sin (i * y)| ≤ 1 := by
  rw [← abs_mul]
  simp_rw [mul_comm (_ : ℝ) y]
  have h := sin_mul_sum_sin n y 0
  simp only [add_zero] at h
  rw [h, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (abs_sin_le_one _)

private theorem early (y : ℝ) (n : ℕ) :
    |∑ i ∈ range n, sin (i * y) / (i : ℝ)| ≤ 2 * |sin (y / 2)| * n := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => term_le y i)).trans ?_)
  simp [mul_comm]

/-- Partial summation. Subtract the boundary term before taking the induction step. -/
private theorem late (f : ℕ → ℝ) (c : ℝ) (hc : ∀ m, |∑ i ∈ range m, f i| ≤ c)
    {k : ℕ} (hk : 0 < k) (hck : c ≤ k) (h : |∑ i ∈ range k, f i / (i : ℝ)| ≤ 4)
    (m : ℕ) (hm : k ≤ m) :
    |(∑ i ∈ range m, f i / (i : ℝ)) - (∑ i ∈ range m, f i) / m| ≤ 6 - c / m := by
  induction m, hm using Nat.le_induction with
  | base =>
    have ht : c / k ≤ 1 := (div_le_one (by positivity : 0 < (k:ℝ))).mpr hck
    refine (abs_sub _ _).trans ?_
    rw [abs_div, Nat.abs_cast]
    linarith [div_le_div_of_nonneg_right (hc k) (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  | succ m hm ih =>
    have hm' : 0 < (m:ℝ) := by exact_mod_cast hk.trans_le hm
    have hd : 0 ≤ (m:ℝ)⁻¹ - ((m:ℝ) + 1)⁻¹ :=
      sub_nonneg.mpr (by gcongr; linarith)
    let S := ∑ i ∈ range m, f i
    let u := ∑ i ∈ range m, f i / (i:ℝ)
    rw [sum_range_succ, sum_range_succ, Nat.cast_succ]
    change |u + f m / m - (S + f m) / (m + 1 : ℝ)| ≤ _
    rw [show u + f m / m - (S + f m) / (m + 1 : ℝ) = u - S / m +
        (S + f m) * ((m:ℝ)⁻¹ - ((m:ℝ) + 1)⁻¹) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hd]
    have hs : |S + f m| ≤ c := by simpa only [sum_range_succ, S] using hc (m+1)
    exact (add_le_add ih (mul_le_mul_of_nonneg_right hs hd)).trans (by apply le_of_eq; ring)

theorem sine_bound : ∃ B : ℝ, ∀ y : ℝ, ∀ N : ℕ,
    |∑ n ∈ range (N+1), sin (n * y) / (n : ℝ)| ≤ B := by
  refine ⟨6, fun y N => ?_⟩
  let d := |sin (y / 2)|
  have hd : d ≤ 1 := abs_sin_le_one _
  rcases (abs_nonneg (sin (y / 2))).eq_or_lt with h0 | h0
  · exact (early y _).trans (by rw [← h0]; norm_num)
  let k := ⌊1 / d⌋₊ + 1
  have hk : 0 < k := Nat.succ_pos _
  have hc : 1 / d ≤ k := by simpa [k] using (Nat.lt_floor_add_one (1 / d)).le
  have hdk : d * k ≤ 2 := by
    have hd' : 0 < d := h0
    have h := Nat.floor_le (by positivity : 0 ≤ 1 / d)
    rw [le_div_iff₀ hd'] at h
    simp only [k, Nat.cast_add, Nat.cast_one]
    nlinarith
  have hs : ∀ n ≤ k, |∑ i ∈ range n, sin (i * y) / (i : ℝ)| ≤ 4 := by
    intro n hn
    refine (early y n).trans ?_
    change 2 * d * n ≤ 4
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by positivity : 0 ≤ 2*d)).trans
      (by linarith)
  rcases le_total (N+1) k with h | h
  · exact (hs _ h).trans (by norm_num)
  have hp : ∀ m, |∑ i ∈ range m, sin (i * y)| ≤ 1 / d := fun m =>
    (le_div_iff₀ h0).mpr (by rw [mul_comm]; exact sine_partial y m)
  have hb := late (fun i => sin (i * y)) _ hp hk hc (hs k le_rfl) _ h
  let S : ℝ := ∑ i ∈ range (N+1), sin (i * y)
  let u : ℝ := ∑ i ∈ range (N+1), sin (i * y) / i
  have ht : |S / ((N+1:ℕ):ℝ)| ≤ (1/d) / ((N+1:ℕ):ℝ) := by
    rw [abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (hp _) (by positivity)
  calc
    |u| = |u - S / ((N+1:ℕ):ℝ) + S / ((N+1:ℕ):ℝ)| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans ((add_le_add hb ht).trans (by linarith))

end Brown1967.Sampling
