module

public import LeanLab.HelfgottMajor.S16LargeNumeric
public import LeanLab.HelfgottMajor.S16EnvLow

/-!
The pointwise tangent estimate for the shifted Gaussian tail integral.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor
open Real S16LargeSide S16LargeNumeric

/-- LEAF. Class MEDIUM. Helfgott Part IV pages 436 to 439, Lemma 16.12 applied to
the envelope of display 16.34. The square root contributes to the rate when
the cutoff is below the switch in the amplitude. -/
theorem bookEnv_le_tangent (δ : ℝ) (hδ : δ ≠ 0) {T t : ℝ} (hT : 0 < T)
    (ht : T ≤ t) :
    bookEnv δ t ≤ bookEnv δ T * exp (-rateInv δ T * (t - T)) := by
  let p := (π * δ) ^ 2
  let d := 2 * π * |δ|
  let k := if T < (2 * π * δ) ^ 2 then 1 / (2 * T) else 0
  let a (u : ℝ) := (1 + 5.6 / u) * √(2 * π)
  let m (u : ℝ) := min 1 (√u / d)
  let g (u : ℝ) := BookE.E (u / p) * u
  have hp : 0 < p := sq_pos_of_ne_zero (mul_ne_zero pi_ne_zero hδ)
  have hd : 0 < d := by dsimp [d]; positivity
  have ht0 : 0 < t := hT.trans_le ht
  have ha : a t ≤ a T := by
    dsimp [a]
    exact mul_le_mul_of_nonneg_right
      (add_le_add_right (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 5.6) hT ht) 1)
      (sqrt_nonneg (2 * π))
  have ha0 : 0 ≤ a T := by dsimp [a]; positivity
  have hm0 (u : ℝ) : 0 ≤ m u :=
    le_min zero_le_one (div_nonneg (sqrt_nonneg _) hd.le)
  have hsquare : (2 * π * δ) ^ 2 = d ^ 2 := by simp [d, mul_pow, sq_abs]
  have hm : m t ≤ m T * exp (k * (t - T)) := by
    by_cases hswitch : T < (2 * π * δ) ^ 2
    · have hTsq : T ≤ d ^ 2 := by rw [← hsquare]; exact hswitch.le
      have hmin : m T = √T / d := by
        apply min_eq_right
        rw [div_le_one hd]
        exact (sqrt_le_iff.mpr ⟨hd.le, hTsq⟩)
      have hrel : t ≤ T * exp ((t - T) / T) := by
        have h := mul_le_mul_of_nonneg_left (add_one_le_exp ((t - T) / T)) hT.le
        have he : T * ((t - T) / T + 1) = t := by field_simp; ring
        rwa [he] at h
      have hs : √t ≤ √T * exp (((t - T) / T) / 2) := by
        rw [exp_half, ← sqrt_mul hT.le]
        exact sqrt_le_sqrt hrel
      have hk : k * (t - T) = ((t - T) / T) / 2 := by
        dsimp only [k]
        rw [ite_eq_left hswitch]
        ring
      calc
        m t ≤ √t / d := min_le_right _ _
        _ ≤ (√T * exp (((t - T) / T) / 2)) / d :=
          div_le_div_of_nonneg_right hs hd.le
        _ = m T * exp (k * (t - T)) := by rw [hk, hmin]; ring
    · have hTsq : d ^ 2 ≤ T := by rw [← hsquare]; exact le_of_not_gt hswitch
      have hmin : m T = 1 := by
        apply min_eq_left
        rw [le_div_iff₀ hd, one_mul]
        exact le_sqrt_of_sq_le hTsq
      simpa only [k, ite_eq_right hswitch, zero_mul, exp_zero, hmin, mul_one] using
        (min_le_left 1 (√t / d))
  have hg : (arccos (1 / BookE.ups (T / p)) / 2) * (t - T) ≤ g t - g T := by
    have h := S16EnvLow.rE_tangent (div_pos hT hp) (div_le_div_of_nonneg_right ht hp.le)
    have hscaled := mul_le_mul_of_nonneg_right h hp.le
    have hdiff : (arccos (1 / BookE.ups (T / p)) / 2) * (t / p - T / p) * p =
        (arccos (1 / BookE.ups (T / p)) / 2) * (t - T) := by
      rw [← sub_div]
      field_simp
    have hright : (t / p * BookE.E (t / p) - T / p * BookE.E (T / p)) * p =
        g t - g T := by
      dsimp [g]
      field_simp
      <;> ring
    rwa [hdiff, hright] at hscaled
  have he : exp (k * (t - T) + -g t) ≤ exp (-g T + -rateInv δ T * (t - T)) := by
    apply exp_le_exp.mpr
    change _ ≤ -g T + -(arccos (1 / BookE.ups (T / p)) / 2 - k) * (t - T)
    linarith only [hg]
  calc
    bookEnv δ t = a t * m t * exp (-g t) := by
      simp only [bookEnv, a, m, d, g, p, neg_mul, mul_assoc]
    _ ≤ (a T * (m T * exp (k * (t - T)))) * exp (-g t) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul ha hm (hm0 t) ha0) (exp_nonneg _)
    _ = (a T * m T) * exp (k * (t - T) + -g t) := by rw [exp_add]; ring
    _ ≤ (a T * m T) * exp (-g T + -rateInv δ T * (t - T)) :=
      mul_le_mul_of_nonneg_left he (mul_nonneg ha0 (hm0 T))
    _ = bookEnv δ T * exp (-rateInv δ T * (t - T)) := by
      rw [exp_add]
      simp only [bookEnv, a, m, d, g, p, neg_mul, mul_assoc]

end LeanLab.HelfgottMajor
