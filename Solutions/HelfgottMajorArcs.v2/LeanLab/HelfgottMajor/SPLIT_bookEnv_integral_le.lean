module

public import LeanLab.HelfgottMajor.SPLIT_book_tail_rates_pos
public import LeanLab.HelfgottMajor.SPLIT_bookEnv_le_tangent

/-!
The large side integral for the Gaussian Mellin tail.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor
open Real MeasureTheory Set S16LargeSide S16LargeCount S16LargeNumeric

/-- LEAF. Class MEDIUM. Helfgott Part IV pages 436 to 439, Lemmas 16.12 and 16.14.
Integrate the tangent majorants for the two density terms of P0014 display 4.35
on page 41. The rates use the right slope at the switch of display 16.34. -/
theorem bookEnv_integral_le_765 (q : ℕ) [NeZero q] (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∫ t in Ioi T, bookEnv δ t * TailIntegral123.countDensity q t) ≤
      bookEnv δ T * (log (q * T / (2 * π)) / (2 * π * rateMain q δ T) +
        1 / (4 * T * rateInv δ T)) := by
  have h100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have h4 : 4 * π * |δ| ≤ T := by
    exact (mul_le_mul_of_nonneg_right
      (by nlinarith [pi_gt_three] : 4 * π ≤ 4 * π ^ 2) (abs_nonneg δ)).trans
      ((le_max_left _ _).trans hT)
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  let L := log ((q : ℝ) * T / (2 * π))
  have hL : 0 < L := by
    apply log_pos
    rw [lt_div_iff₀ (by positivity)]
    have hqT := mul_le_mul_of_nonneg_right hq hT0.le
    nlinarith [pi_lt_four]
  let R := rateMain q δ T
  let S := rateInv δ T
  obtain ⟨hR, hS⟩ := book_tail_rates_pos q δ T hδ hT
  let E (r t : ℝ) := exp (-r * (t - T))
  have heq (r : ℝ) : E r = fun t => exp (r * T) * exp (-r * t) := by
    funext t
    dsimp [E]
    rw [← exp_add]
    congr 1
    ring
  have heInt (r : ℝ) (hr : 0 < r) : IntegrableOn (E r) (Ioi T) := by
    rw [heq]
    exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) T).const_mul _
  have heVal (r : ℝ) (hr : 0 < r) : (∫ t in Ioi T, E r t) = 1 / r := by
    rw [heq, integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hr), neg_div_neg_eq,
      ← mul_div_assoc, ← exp_add]
    rw [show r * T + -r * T = 0 by ring, exp_zero]
  let A := bookEnv δ T * (L / (2 * π))
  let B := bookEnv δ T * (1 / (4 * T))
  have hm : IntegrableOn (fun t => A * E R t + B * E S t) (Ioi T) :=
    ((heInt R hR).const_mul A).add ((heInt S hS).const_mul B)
  have henv : IntegrableOn (fun t => bookEnv δ t * TailIntegral123.countDensity q t) (Ioi T) :=
    S16EnvProof.bookEnv_integrable_S16 q δ T hδ (max_le h4 (by linarith))
  have hpoint (t : ℝ) (ht : t ∈ Ioi T) :
      bookEnv δ t * TailIntegral123.countDensity q t ≤ A * E R t + B * E S t := by
    have hTt : T < t := ht
    have ht0 : 0 < t := hT0.trans hTt
    have henvb : bookEnv δ t ≤ bookEnv δ T * E S t :=
      bookEnv_le_tangent δ hδ hT0 hTt.le
    have henvT0 := bookEnv_nonneg δ hT0
    have hL0 : 0 ≤ log ((q : ℝ) * t / (2 * π)) := by
      apply log_nonneg
      rw [le_div_iff₀ (by positivity)]
      have hqt := mul_le_mul_of_nonneg_right hq ht0.le
      nlinarith [pi_lt_four]
    have hLle : log ((q : ℝ) * t / (2 * π)) ≤ L * exp (1 / (T * L) * (t - T)) := by
      have hratio : (q : ℝ) * t / (2 * π) = ((q : ℝ) * T / (2 * π)) * (t / T) := by
        field_simp <;> ring
      rw [hratio, log_mul (by positivity) (by positivity)]
      change L + log (t / T) ≤ _
      have hlog := log_le_sub_one_of_pos (div_pos ht0 hT0)
      have hexp := mul_le_mul_of_nonneg_left (add_one_le_exp (1 / (T * L) * (t - T))) hL.le
      have hlinear : L * (1 / (T * L) * (t - T) + 1) = L + (t - T) / T := by
        field_simp <;> ring
      rw [hlinear] at hexp
      exact (by linarith only [hlog, show (t - T) / T = t / T - 1 by field_simp <;> ring] :
        L + log (t / T) ≤ L + (t - T) / T).trans hexp
    have hmain : bookEnv δ t * (log ((q : ℝ) * t / (2 * π)) / (2 * π)) ≤ A * E R t := by
      calc
        _ ≤ (bookEnv δ T * E S t) * (L * exp (1 / (T * L) * (t - T)) / (2 * π)) :=
          mul_le_mul henvb (div_le_div_of_nonneg_right hLle (by positivity))
            (div_nonneg hL0 (by positivity)) (mul_nonneg henvT0 (exp_nonneg _))
        _ = A * E R t := by
          dsimp [A, E, R, rateMain]
          rw [show log ((q : ℝ) * T / (2 * π)) = L from rfl,
            show -(rateInv δ T - 1 / (T * L)) * (t - T) =
              -S * (t - T) + 1 / (T * L) * (t - T) by dsimp [S]; ring, exp_add]
          ring
    have hinv : bookEnv δ t * (1 / (4 * t)) ≤ B * E S t := by
      calc
        _ ≤ (bookEnv δ T * E S t) * (1 / (4 * T)) :=
          mul_le_mul henvb (one_div_le_one_div_of_le (by positivity) (by linarith))
            (by positivity) (mul_nonneg henvT0 (exp_nonneg _))
        _ = B * E S t := by dsimp [B]; ring
    convert add_le_add hmain hinv using 1 <;> try with_reducible_and_instances rfl
    unfold TailIntegral123.countDensity
    ring
  calc
    _ ≤ ∫ t in Ioi T, A * E R t + B * E S t :=
      setIntegral_mono_on henv hm measurableSet_Ioi hpoint
    _ = A * (1 / R) + B * (1 / S) := by
      rw [integral_add ((heInt R hR).const_mul A) ((heInt S hS).const_mul B),
        integral_const_mul, integral_const_mul, heVal R hR, heVal S hS]
    _ = _ := by
      change (bookEnv δ T * (L / (2 * π))) * (1 / R) +
        (bookEnv δ T * (1 / (4 * T))) * (1 / S) =
        bookEnv δ T * (L / (2 * π * R) + 1 / (4 * T * S))
      field_simp [show R ≠ 0 from hR.ne', show S ≠ 0 from hS.ne', hT0.ne', pi_ne_zero]
      <;> ring

example : type_of% @S16LargeNumeric.bookEnv_integral_le = type_of% @bookEnv_integral_le_765 := rfl

end LeanLab.HelfgottMajor
