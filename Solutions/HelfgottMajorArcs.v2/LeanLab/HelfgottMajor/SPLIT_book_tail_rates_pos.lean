module

public import LeanLab.HelfgottMajor.S16EnvLow
public import LeanLab.HelfgottMajor.S16EnvProof
public import LeanLab.HelfgottMajor.S16LargeNumeric

/-!
The rate condition for the shifted Gaussian tail integral.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor
open Real S16LargeNumeric

/-- LEAF. Class MEDIUM. Helfgott Part IV page 438, proof of Lemma 16.14.
Both tangent rates are positive at the cutoff in P0014 Lemma 4.5 on page 40. -/
theorem book_tail_rates_pos (q : ℕ) [NeZero q] (δ T : ℝ) (hδ : δ ≠ 0)
    (hcut : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    0 < rateMain q δ T ∧ 0 < rateInv δ T := by
  have hT : 100 ≤ T := (le_max_right _ _).trans hcut
  have hT0 : 0 < T := by linarith
  have hTδ := (le_max_left _ _).trans hcut
  let p := (π * δ) ^ 2
  let r := T / p
  have hp : 0 < p := sq_pos_of_ne_zero (mul_ne_zero pi_ne_zero hδ)
  have hr : 0 < r := div_pos hT0 hp
  have hpsq : 128 * p ≤ T ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 4 * π ^ 2 * |δ|) hTδ 2
    have heq : (4 * π ^ 2 * |δ|) ^ 2 = 16 * π ^ 2 * p := by
      dsimp [p]
      rw [mul_pow, sq_abs]
      ring
    rw [heq] at h
    exact (mul_le_mul_of_nonneg_right (by nlinarith [pi_gt_three] : (128 : ℝ) ≤ 16 * π ^ 2)
      hp.le).trans h
  have hang : 4 / T ≤ arccos (1 / BookE.ups r) / 2 := by
    rcases le_or_gt r 4 with hsmall | hlarge
    · have hrT : 4 / T ≤ r / 32 := by
        rw [div_le_div_iff₀ hT0 (by norm_num : (0 : ℝ) < 32)]
        dsimp [r]
        rw [div_mul_eq_mul_div, le_div_iff₀ hp]
        nlinarith only [hpsq]
      linarith only [hrT, S16EnvLow.arccos_ups_lower hr hsmall]
    · have hmono : arccos (1 / BookE.ups 4) ≤ arccos (1 / BookE.ups r) :=
        arccos_le_arccos (one_div_le_one_div_of_le
          (zero_lt_one.trans (S16EnvProof.ups_gt_one (by norm_num : (0 : ℝ) < 4)))
          (S16EnvProof.ups_mono (by norm_num) hlarge.le))
      have hmin := S16EnvLow.arccos_ups_lower (by norm_num : (0 : ℝ) < 4) le_rfl
      have hnum : 4 / T ≤ (1 : ℝ) / 8 := by
        rw [div_le_iff₀ hT0]
        linarith
      linarith only [hmono, hmin, hnum]
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have harg : (3 : ℝ) ≤ (q : ℝ) * T / (2 * π) := by
    rw [le_div_iff₀ (by positivity)]
    have hqT := mul_le_mul_of_nonneg_right hq hT0.le
    nlinarith [pi_lt_four]
  have hlog : 1 ≤ log ((q : ℝ) * T / (2 * π)) := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos _) (exp_one_lt_three.le.trans harg)
  have hinv : 1 / (T * log ((q : ℝ) * T / (2 * π))) ≤ 1 / T := by
    apply one_div_le_one_div_of_le hT0
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog hT0.le
  have hsqrt : (if T < (2 * π * δ) ^ 2 then 1 / (2 * T) else 0) ≤ 1 / (2 * T) := by
    split_ifs
    · exact le_rfl
    · positivity
  have hhalf : (1 : ℝ) / (2 * T) = (1 / T) / 2 := by field_simp
  have hpos : 0 < 1 / T := by positivity
  change 4 / T ≤ arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2 at hang
  rw [show (4 : ℝ) / T = 4 * (1 / T) by ring] at hang
  rw [hhalf] at hsqrt
  unfold rateMain rateInv
  rw [hhalf]
  constructor <;> linarith only [hang, hinv, hsqrt, hpos]

end LeanLab.HelfgottMajor
