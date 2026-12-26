module

public import LeanLab.HelfgottMajor.SPLIT_book_error_le_log
public import LeanLab.HelfgottMajor.SPLIT_book_tail_ratio_mul_cutoff
public import LeanLab.HelfgottMajor.S16EnvProof
public import LeanLab.HelfgottMajor.S16EnvLow
public import LeanLab.HelfgottMajor.S16LargeNumeric

/-!
Bound the coefficient of the paired saddle integral and its cutoff term.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor
open Real S16LargeSide S16LargeCount S16LargeNumeric

private theorem book_tail_angle_lower {r : ℝ} (hr : 0 < r) :
    0.205 * min r 1 ≤ arccos (1 / BookE.ups r) / 2 := by
  have low (x : ℝ) (h0 : 0 < x) (h1 : x ≤ 1) :
      0.205 * x ≤ arccos (1 / BookE.ups x) / 2 := by
    let u := BookE.ups x
    let θ := arccos (1 / u)
    have hu := S16EnvProof.ups_gt_one h0
    change 1 < u at hu
    have hu0 : 0 < u := by linarith
    have hu2 : u ^ 2 ≤ 1.21 := by
      have hs : √(1 + x ^ 2) ≤ 1.42 := sqrt_le_iff.mpr
        ⟨by norm_num, by nlinarith only [pow_le_pow_left₀ h0.le h1 2]⟩
      have heq : u ^ 2 = (1 + √(1 + x ^ 2)) / 2 := by
        dsimp [u, BookE.ups]
        exact sq_sqrt (by positivity)
      linarith only [hs, heq]
    have hcos : cos θ = 1 / u :=
      cos_arccos (by linarith [show 0 ≤ 1 / u by positivity]) ((div_le_one hu0).mpr hu.le)
    obtain ⟨_, hsin, _⟩ := S16EnvLow.ang h0
    change x = 2 * sin θ / (cos θ) ^ 2 at hsin
    rw [hcos] at hsin
    have hsin' : sin θ = x / (2 * u ^ 2) := by
      field_simp at hsin ⊢
      linarith only [hsin]
    have hle : (0.41 : ℝ) * x ≤ sin θ := by
      rw [hsin', le_div_iff₀ (by positivity)]
      have h := mul_le_mul_of_nonneg_right hu2 h0.le
      nlinarith only [h, h0]
    exact (show (0.205 : ℝ) * x ≤ θ / 2 by
      linarith only [hle, Real.sin_le (arccos_nonneg (1 / u))])
  rcases le_or_gt r 1 with h | h
  · simpa only [min_eq_left h] using low r hr h
  · rw [min_eq_right h.le]
    have hups := S16EnvProof.ups_mono (by norm_num : (0 : ℝ) ≤ 1) h.le
    have hθ := arccos_le_arccos
      (one_div_le_one_div_of_le (zero_lt_one.trans (S16EnvProof.ups_gt_one (by norm_num))) hups)
    linarith only [hθ, low 1 (by norm_num) le_rfl]

/-- LEAF. Class MEDIUM. Helfgott Part IV page 431 and pages 437 to 439,
Lemmas 16.9 and 16.14. Bound the paired saddle coefficient after inserting
the density and endpoint, with the book count error. The bound uses the
smaller of one and the saddle ratio for the two corrected rates. -/
theorem book_tail_pair_prefactor (q : ℕ) [NeZero q] (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (7 / 12) * (bookEnv δ T *
      (log (q * T / (2 * π)) / (2 * π * rateMain q δ T) + 1 / (4 * T * rateInv δ T)) +
      2 * bookEnv δ T * ZeroCount1623.bookError q T) ≤
    6 * min 1 (√(T / (π * δ) ^ 2) / 2) * exp (-BookE.E (T / (π * δ) ^ 2) * T) *
      (log (q * T / (2 * π)) / min (T / (π * δ) ^ 2) 1) := by
  have h100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  let r := T / (π * δ) ^ 2
  let m := min r 1
  let L := log ((q : ℝ) * T / (2 * π))
  let R := rateMain q δ T
  let S := rateInv δ T
  have hr : 0 < r := by dsimp [r]; positivity
  have hm : 0 < m := lt_min hr one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  obtain ⟨hL, hB⟩ := book_error_le_log (q := q) h100
  change 2.7 ≤ L at hL
  change ZeroCount1623.bookError q T ≤ 1.52 * L at hB
  have hL0 : 0 < L := by linarith
  have hrT : 100 ≤ r * T :=
    (show (100 : ℝ) ≤ 16 * π ^ 2 by nlinarith [pi_gt_three]).trans
      (book_tail_ratio_mul_cutoff δ T hδ ((le_max_left _ _).trans hT))
  have hmT : 100 ≤ m * T := by
    rcases le_total r 1 with h | h
    · simpa only [m, min_eq_left h] using hrT
    · simpa only [m, min_eq_right h, one_mul] using h100
  have hi : 1 / T ≤ m / 100 := by
    rw [div_le_div_iff₀ hT0 (by norm_num)]
    simpa using hmT
  have hk : (if T < (2 * π * δ) ^ 2 then 1 / (2 * T) else 0) ≤ 0.005 * m := by
    split_ifs
    · rw [show (1 : ℝ) / (2 * T) = (1 / T) / 2 by ring]
      linarith only [hi]
    · positivity
  have hlogRate : 1 / (T * L) ≤ 0.004 * m := by
    have h : 1 / (T * L) ≤ (m / 100) / L := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right hi hL0.le
    have h' : (m / 100) / L ≤ 0.004 * m := by
      rw [div_le_iff₀ hL0]
      nlinarith only [mul_le_mul_of_nonneg_left hL hm.le, hm.le]
    exact h.trans h'
  have hangle := book_tail_angle_lower hr
  have hS : 0.2 * m ≤ S := by
    change _ ≤ arccos (1 / BookE.ups r) / 2 - _
    linarith only [hangle, hk]
  have hR : 0.196 * m ≤ R := by
    change _ ≤ arccos (1 / BookE.ups r) / 2 - _ - 1 / (T * L)
    linarith only [hangle, hk, hlogRate]
  have hS0 : 0 < S := (by positivity : 0 < 0.2 * m).trans_le hS
  have hR0 : 0 < R := (by positivity : 0 < 0.196 * m).trans_le hR
  have hmR : 1 / (2 * π * R) ≤ 0.813 / m := by
    rw [div_le_div_iff₀ (by positivity) hm]
    have h := mul_le_mul (show (6.28 : ℝ) ≤ 2 * π by linarith [pi_gt_d2])
      hR (by positivity) (by positivity)
    nlinarith only [h, hm]
  have hmain : L / (2 * π * R) ≤ 0.813 * (L / m) := by
    have h := mul_le_mul_of_nonneg_left hmR hL0.le
    linarith only [h, show L * (1 / (2 * π * R)) = L / (2 * π * R) by ring,
      show L * (0.813 / m) = 0.813 * (L / m) by ring]
  have hinverse : 1 / (4 * T * S) ≤ 0.005 * (L / m) := by
    have h := mul_le_mul (show (400 : ℝ) ≤ 4 * T by linarith) hS (by positivity) (by positivity)
    refine (one_div_le_one_div_of_le (by positivity : 0 < 80 * m)
      (by linarith only [h] : 80 * m ≤ 4 * T * S)).trans ?_
    rw [show (1 : ℝ) / (80 * m) = (1 / 80) / m by ring, ← mul_div_assoc,
      div_le_div_iff_of_pos_right hm]
    linarith only [hL]
  have herr : 2 * ZeroCount1623.bookError q T ≤ 3.04 * (L / m) := by
    have hLM : L ≤ L / m := (le_div_iff₀ hm).mpr (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hm1 hL0.le)
    linarith only [hB, hLM]
  have hsum : L / (2 * π * R) + 1 / (4 * T * S) + 2 * ZeroCount1623.bookError q T ≤
      3.858 * (L / m) := by
    linarith only [hmain, hinverse, herr]
  have hfac : 1 + 5.6 / T ≤ (1.056 : ℝ) := by
    have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 5.6)
      (by norm_num : (0 : ℝ) < 100) h100
    linarith
  have hroot : √(2 * π) ≤ (2.507 : ℝ) :=
    sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_lt_d4]⟩
  have hscale : √T / (2 * π * |δ|) = √r / 2 := by
    dsimp only [r]
    rw [sqrt_div hT0.le, sqrt_sq_eq_abs, abs_mul, abs_of_pos pi_pos]
    ring
  let W := min 1 (√r / 2)
  let Z := exp (-BookE.E r * T)
  have hW : 0 ≤ W := le_min zero_le_one (by positivity)
  have hZ : 0 ≤ Z := exp_nonneg _
  have hφ : bookEnv δ T ≤ (1.056 * 2.507) * W * Z := by
    unfold bookEnv
    rw [hscale]
    change (1 + 5.6 / T) * (√(2 * π) * W) * Z ≤ _
    calc
      _ ≤ 1.056 * (2.507 * W) * Z := by gcongr
      _ = _ := by ring
  have hφ0 := bookEnv_nonneg δ hT0
  change (7 / 12) * (bookEnv δ T * (L / (2 * π * R) + 1 / (4 * T * S)) +
    2 * bookEnv δ T * ZeroCount1623.bookError q T) ≤ 6 * W * Z * (L / m)
  calc
    _ = (7 / 12) * (bookEnv δ T *
        (L / (2 * π * R) + 1 / (4 * T * S) + 2 * ZeroCount1623.bookError q T)) := by ring
    _ ≤ (7 / 12) * (bookEnv δ T * (3.858 * (L / m))) := by gcongr
    _ ≤ (7 / 12) * (((1.056 * 2.507) * W * Z) * (3.858 * (L / m))) := by gcongr
    _ = ((7 / 12) * (1.056 * 2.507) * 3.858) * (W * Z * (L / m)) := by ring
    _ ≤ 6 * (W * Z * (L / m)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

end LeanLab.HelfgottMajor
