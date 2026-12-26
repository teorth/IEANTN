module

public import LeanLab.HelfgottMajor.SPLIT_bookE_hasDerivAt
public import LeanLab.HelfgottMajor.SPLIT_book_tail_pair_middle_exp
public import LeanLab.HelfgottMajor.SPLIT_book_tail_pair_prefactor
public import LeanLab.HelfgottMajor.SPLIT_book_tail_pair_integral_lower
public import LeanLab.HelfgottMajor.SPLIT_bookEnv_integral_le
public import LeanLab.HelfgottMajor.Decomp503a

/-!
The paired saddle integral with its endpoint fits the stated tail budget.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor
open Real MeasureTheory S16LargeSide

private theorem saddle_rate_exp_from_nineteen_tenths {r : ℝ} (hr : 1.9 ≤ r) :
    0.18 ≤ BookE.E r := by
  have hE := BookE.E_lower (r := 1.9) (rL := 1.9) (rU := 1.9)
    (sL := 2.147) (sU := 2.148) (XL := 0.7572) (uU := 1.255)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ha := BookE.arctan_ge_of_lt_one (X := 0.7572) (by norm_num) (by norm_num)
  simp only [BookE.P17] at ha
  norm_num at hE ha
  have hval : (0.18 : ℝ) ≤ BookE.E 1.9 := by linarith only [hE, ha, pi_gt_d6]
  apply hval.trans
  have hm : MonotoneOn BookE.E (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · intro x hx
      exact (bookE_hasDerivAt (Set.mem_Ioi.mp hx)).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      intro x hx
      exact (bookE_hasDerivAt (Set.mem_Ioi.mp hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro x hx
      rw [(bookE_hasDerivAt (Set.mem_Ioi.mp hx)).deriv]
      have hu := S16EnvProof.ups_gt_one (Set.mem_Ioi.mp hx)
      positivity
  exact hm (by norm_num) (by apply Set.mem_Ioi.mpr; linarith) hr

private theorem book_tail_pair_phase_budget {r T : ℝ} (hr : 0 < r) (hT : 100 ≤ T)
    (hz : 157 ≤ r * T) :
    6 * min 1 (√r / 2) / min r 1 ≤
      4.2 * exp ((BookE.E r / r - 0.1598 / r) * (r * T)) +
      (3.04 / r) * exp ((BookE.E r / r - 0.1065) * (r * T)) := by
  have hT0 : 0 < T := by linarith
  have hz0 : 0 ≤ r * T := by positivity
  let X := (BookE.E r / r - 0.1065) * (r * T)
  let Y := (BookE.E r / r - 0.1598 / r) * (r * T)
  change _ ≤ 4.2 * exp Y + (3.04 / r) * exp X
  have hx0 : 0 ≤ (3.04 / r) * exp X := by positivity
  have hy0 : 0 ≤ (4.2 : ℝ) * exp Y := by positivity
  have hmin : 6 * min 1 (√r / 2) ≤ 3 * √r := by
    linarith only [min_le_right (1 : ℝ) (√r / 2)]
  rcases le_or_gt r 1 with h1 | h1
  · have hD := Decomp503a.saddle_rate_lower r hr
    rw [ite_eq_right (by linarith : ¬ (1.5 : ℝ) ≤ r)] at hD
    have hx : 0 ≤ X := by
      dsimp [X]
      exact mul_nonneg (sub_nonneg.mpr ((le_div_iff₀ hr).mpr hD)) hz0
    have hS : √r ≤ 1 := sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    rw [min_eq_left h1]
    calc
      _ ≤ 3.04 / r := div_le_div_of_nonneg_right (by linarith only [hmin, hS]) hr.le
      _ ≤ (3.04 / r) * exp X := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_exp hx) (by positivity : 0 ≤ 3.04 / r)
      _ ≤ _ := le_add_of_nonneg_left hy0
  · rw [min_eq_right h1.le, div_one]
    rcases le_or_gt r 1.5 with h2 | h2
    · exact hmin.trans (book_tail_pair_middle_exp h1.le h2 hz)
    · have hre := Decomp503a.saddle_rate_lower r hr
      rw [ite_eq_left h2.le] at hre
      have hY : Y = (BookE.E r - 0.1598) * T := by
        dsimp [Y]
        field_simp [hr.ne']
      rw [hY]
      rcases le_or_gt r 1.9 with h3 | h3
      · have hS : √r ≤ 1.4 := sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
        have e := one_le_exp (mul_nonneg (sub_nonneg.mpr hre) hT0.le)
        have he := mul_le_mul_of_nonneg_left e (by norm_num : (0 : ℝ) ≤ 4.2)
        linarith only [hmin, hS, he, hx0]
      · have hE := saddle_rate_exp_from_nineteen_tenths h3.le
        have hZ : (2 : ℝ) ≤ (BookE.E r - 0.1598) * T := by
          have h := mul_le_mul (show (0.0202 : ℝ) ≤ BookE.E r - 0.1598 by linarith)
            hT (by norm_num) (by linarith)
          linarith only [h]
        have he := add_one_le_exp ((BookE.E r - 0.1598) * T)
        linarith only [he, hZ, min_le_left (1 : ℝ) (√r / 2), hx0]

/-- LEAF. Class MEDIUM. P0014 pages 41 and 42, displays 4.33 to 4.40,
with Helfgott Part IV pages 431 and 437 to 439, Lemmas 16.9 and 16.14.
Seven twelfths of the one sided book envelope integral and its cutoff
term fit in the full tail budget with the small side allowance reserved. -/
theorem book_tail_pair_budget (q : ℕ) [NeZero q] (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (7 / 12) * ((∫ t in Set.Ioi T, bookEnv δ t * TailIntegral123.countDensity q t) +
      2 * bookEnv δ T * ZeroCount1623.bookError q T) ≤
    4.226 * (TailIntegral123.expTailIntegral q T + TailIntegral123.gaussianTailIntegral q δ T) -
      S11TailSplit.smallBound q δ T := by
  have h100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hqT : T ≤ (q : ℝ) * T := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hq hT0.le
  let L := log ((q : ℝ) * T / (2 * π))
  have hL : 0 ≤ L := log_nonneg (by
    rw [le_div_iff₀ (by positivity), one_mul]
    linarith [pi_lt_four])
  let r := T / (π * δ) ^ 2
  have hr : 0 < r := div_pos hT0 (sq_pos_of_ne_zero (mul_ne_zero pi_ne_zero hδ))
  have hz : 157 ≤ r * T :=
    (show (157 : ℝ) ≤ 16 * π ^ 2 by nlinarith [pi_gt_d2, sq_nonneg (π - 3.14)]).trans
      (book_tail_ratio_mul_cutoff δ T hδ ((le_max_left _ _).trans hT))
  let W := min 1 (√r / 2)
  let Z := exp (-BookE.E r * T)
  let X := (BookE.E r / r - 0.1065) * (r * T)
  let Y := (BookE.E r / r - 0.1598 / r) * (r * T)
  have hm := book_tail_pair_phase_budget hr h100 hz
  change 6 * W / min r 1 ≤ 4.2 * exp Y + (3.04 / r) * exp X at hm
  have hX : exp X * Z = exp (-0.1065 * r * T) := by
    rw [← exp_add]
    congr 1
    dsimp [X]
    field_simp [hr.ne']
    ring
  have hY : exp Y * Z = exp (-0.1598 * T) := by
    rw [← exp_add]
    congr 1
    dsimp [Y]
    field_simp [hr.ne']
    ring
  have hnorm :
      6 * W * Z * (L / min r 1) ≤ 4.2 * exp (-0.1598 * T) * L +
        (3.04 / r) * exp (-0.1065 * r * T) * L := by
    calc
      _ = (6 * W / min r 1) * (Z * L) := by ring
      _ ≤ (4.2 * exp Y + (3.04 / r) * exp X) * (Z * L) :=
        mul_le_mul_of_nonneg_right hm (mul_nonneg (exp_nonneg _) hL)
      _ = 4.2 * (exp Y * Z) * L + (3.04 / r) * (exp X * Z) * L := by ring
      _ = _ := by rw [hX, hY]
  have hi := bookEnv_integral_le_765 q δ T hδ hT
  have hp := book_tail_pair_prefactor q δ T hδ hT
  have hpre := (mul_le_mul_of_nonneg_left (add_le_add hi
    (le_rfl : 2 * bookEnv δ T * ZeroCount1623.bookError q T ≤ _)) (by norm_num : (0 : ℝ) ≤ 7 / 12)).trans hp
  have hcomp := hnorm.trans (book_tail_pair_integral_lower q δ T hδ hT)
  have hs := S16SmallBound.smallBound_le_expTail q δ T hT
  change _ ≤ 6 * W * Z * (L / min r 1) at hpre
  linarith only [hpre, hcomp, hs]

end LeanLab.HelfgottMajor
