/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import Accumulator
import LogBounds
import IEANTN.Nodes.RosserSchoenfeld1962MertensConstant.v1.Conclusions
open Real Finset
open RosserSchoenfeld1962Theorem5.v1 (primeReciprocalSum)
open RosserSchoenfeld1962Theorem5Finite.v1 (upperMain)
open RosserSchoenfeld1962MertensConstant.v1 (seriesConstant)
namespace RSMiddle
noncomputable def lowerMain (x : ℝ) : ℝ := log (log x)-1/(2*log x^2)
lemma lowerMain_mono {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) : lowerMain x ≤ lowerMain y := by
  have hx0 : 0 < x := by linarith
  have hlx : 0 < log x := log_pos hx
  have hl := log_le_log hx0 hxy
  have hll := log_le_log hlx hl
  have hr : 1/(2*log y^2) ≤ 1/(2*log x^2) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  unfold lowerMain
  linarith
lemma reciprocal_mono {x y : ℝ} (hxy : x ≤ y) : primeReciprocalSum x ≤ primeReciprocalSum y := by
  unfold primeReciprocalSum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [mem_filter,mem_Iic] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_mono hxy),hp.2⟩
  · intro p _ _
    positivity
lemma lower_endpoint (a b s U UU : ℝ)
    (hs : s ≤ primeReciprocalSum a) (hb : 1 < b)
    (hlog : log b ≤ U) (hloglog : log U ≤ UU)
    (hcheck : UU+2617/10000-1/(2*U^2) < s) :
    lowerMain b+2617/10000 < primeReciprocalSum a := by
  have hl : 0 < log b := log_pos hb
  have hll := log_le_log hl hlog
  have hr : 1/(2*U^2) ≤ 1/(2*log b^2) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  unfold lowerMain
  linarith
lemma upper_endpoint (a b s L U LL : ℝ)
    (hs : primeReciprocalSum b ≤ s) (hL : 0 < L)
    (hlog : L ≤ log a ∧ log a ≤ U) (hloglog : LL ≤ log L)
    (hcheck : s < LL+2612/10000+1/(2*U^2)) :
    primeReciprocalSum b < upperMain a+2612/10000 := by
  have hlx : 0 < log a := hL.trans_le hlog.1
  have hll := log_le_log hL hlog.1
  have hrecip : 1/(2*U^2) ≤ 1/(2*log a^2) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [hlog.2]
  unfold upperMain
  linarith
lemma interval_bound {a b x : ℝ} (ha3 : 3 ≤ a) (ha : a ≤ x) (hb : x ≤ b)
    (hl : lowerMain b+2617/10000 < primeReciprocalSum a)
    (hu : primeReciprocalSum b < upperMain a+2612/10000) :
    lowerMain x+2617/10000 < primeReciprocalSum x ∧
    primeReciprocalSum x < upperMain x+2612/10000 := by
  have hx1 : 1 < x := by linarith
  have h1 := lowerMain_mono hx1 hb
  have h2 := reciprocal_mono ha
  have h3 := reciprocal_mono hb
  have h4 := RS1962Finite.upperMain_strictMonoOn.monotoneOn ha3 (ha3.trans ha) ha
  constructor <;> linarith
end RSMiddle
