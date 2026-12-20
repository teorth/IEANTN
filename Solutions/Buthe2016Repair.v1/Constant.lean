/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Window
import Before
import Interval
import PsiInitial
import Transfer

/-!
# The optimal multiplier for the repository count through 5000

At 97 the count jumps. Its value immediately to the left, not at 97, determines
the sharp multiplier. On the last bad cell we hold the count fixed even at the
right endpoint. Subtracting up to twice the usual allowance leaves a strictly
increasing function, so the limiting multiplier works with strict inequality.
-/

namespace Buthe2016Repair.v1
open Real IEANTN MeasureTheory Set ButheNumericsRiemannPi.v1.Dev
open scoped Topology

/-- The limiting error ratio as `x` approaches 97 from below. -/
noncomputable def sharpConstant : ℝ :=
  (li 97 - riemannPrimeCounting 96) / (√97 * log 97 / (8 * π))

private lemma allowance_pos {x : ℝ} (hx : 1 < x) : 0 < √x * log x / (8 * π) := by
  have hx0 := zero_lt_one.trans hx
  have hl := log_pos hx
  positivity

/-- One quadrature step beyond `st96` encloses the numerator and denominator. -/
theorem sharpConstant_enclosure : 1.078 < sharpConstant ∧ sharpConstant < 1.089 := by
  have h97 := iStep_preserves (by decide) (by decide) st96_valid
  rw [show iStep 96 st96 = ⟨4574710525, 4574711147, 29465980506, 29485308547,
    94044831348, 94045325359, 9848, 790944, true⟩ by decide +kernel] at h97
  obtain ⟨hl, hu, hl', hu', _⟩ := h97 rfl
  norm_num [SCALE] at hl hu hl' hu'
  have hs : 9.8488 ≤ √(97 : ℝ) := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have ht : √(97 : ℝ) ≤ 9.8489 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hlo : 9.8488 * 4.5747 / (8 * 3.1416) ≤ √97 * log 97 / (8 * π) := by
    gcongr <;> linarith [pi_lt_d4]
  have hhi : √97 * log 97 / (8 * π) ≤ 9.8489 * 4.5748 / (8 * 3.1415) := by
    gcongr <;> linarith [pi_gt_d4]
  have hpos := allowance_pos (show (1 : ℝ) < 97 by norm_num)
  rw [sharpConstant, count_at_96, lt_div_iff₀ hpos, div_lt_iff₀ hpos]
  constructor <;> linarith only [hlo, hhi, hl', hu']

theorem sharpConstant_bounds : 1.07 < sharpConstant ∧ sharpConstant < 1.1 :=
  ⟨lt_trans (by norm_num) sharpConstant_enclosure.1,
    lt_trans sharpConstant_enclosure.2 (by norm_num)⟩

theorem one_lt_sharpConstant : 1 < sharpConstant :=
  lt_trans (by norm_num) sharpConstant_bounds.1

/-- Monotonicity of the continuous error ratio with the pre-jump count frozen.
First compare to its endpoint value to cap every ratio by 2. Then use the
ratio at the left point of any pair as the multiplier for `scaledGap`. -/
theorem ratio_strictMono : StrictMonoOn
    (fun x : ℝ ↦ (li x - riemannPrimeCounting 96) / (√x * log x / (8 * π))) (Icc 96 97) := by
  have hz {x : ℝ} (hx : 96 ≤ x) :
      scaledGap ((li x - riemannPrimeCounting 96) / (√x * log x / (8 * π))) x = 0 := by
    rw [scaledGap, div_mul_cancel₀ _ (allowance_pos (by linarith)).ne', sub_self]
  have hC : sharpConstant ≤ 2 := by linarith [sharpConstant_bounds.2]
  intro x hx y hy hxy
  have hle : (li x - riemannPrimeCounting 96) / (√x * log x / (8 * π)) ≤ sharpConstant := by
    have hm := (scaledGap_strictMono hC).monotoneOn hx ⟨by norm_num, le_rfl⟩ hx.2
    rw [show scaledGap sharpConstant 97 = 0 from hz (by norm_num)] at hm
    exact (div_le_iff₀ (allowance_pos (by linarith [hx.1]))).mpr (sub_nonpos.mp hm)
  have hm := scaledGap_strictMono (hle.trans hC) hx hy hxy
  rw [hz hx.1] at hm
  exact (lt_div_iff₀ (allowance_pos (by linarith [hy.1]))).mpr (sub_pos.mp hm)

/-- The original multiplier works from the jump at 97 to the end of the finite check. -/
theorem finite_range (x : ℝ) (hx : 97 ≤ x) (hu : x ≤ 5000) :
    |riemannPrimeCounting x - li x| ≤ √x * log x / (8 * π) := by
  rcases le_total x 3000 with h | h
  · exact interval x hx h
  exact weaken h (transfer h fun _ ht ↦ Dev.psi_initial ht.1 (ht.2.trans hu))

/-- The sharp multiplier is never attained, including at the two endpoints. -/
theorem sharpConstant_strict (x : ℝ) (hx : 59 ≤ x) (hu : x ≤ 5000) :
    |riemannPrimeCounting x - li x| < sharpConstant * (√x * log x / (8 * π)) := by
  have hlt := lt_mul_of_one_lt_left (allowance_pos (show 1 < x by linarith)) one_lt_sharpConstant
  rcases lt_or_ge x 96 with h | h
  · exact (before x hx h.le).trans_lt hlt
  rcases le_or_gt 97 x with h' | h'
  · exact (finite_range x h' hu).trans_lt hlt
  obtain ⟨ξ, hl, hu', he, hf⟩ := crossing
  rcases le_or_gt x ξ with hξ | hξ
  · exact (le_of_not_gt (mt (hf x h h').mp hξ.not_gt)).trans_lt hlt
  have hpos : 0 < li ξ - riemannPrimeCounting 96 := by
    rw [← count_eq_96 hl.le (by linarith), he]
    exact allowance_pos (by linarith)
  rw [count_eq_96 h h', abs_sub_comm, abs_of_pos (hpos.trans_le
    (sub_le_sub (li_mono (by linarith) hξ.le) le_rfl))]
  exact (div_lt_iff₀ (allowance_pos (by linarith))).mp
    (ratio_strictMono ⟨h, h'.le⟩ ⟨by norm_num, le_rfl⟩ h')

/-- A bound on the half-open cell survives passage to the left limit at 97. -/
private theorem sharpConstant_le {c : ℝ}
    (h : ∀ x : ℝ, 59 < x → x ≤ 5000 →
      |riemannPrimeCounting x - li x| ≤ c * (√x * log x / (8 * π))) : sharpConstant ≤ c := by
  have hc : ContinuousAt (scaledGap c) 97 :=
    (scaledGap_deriv c ⟨by norm_num, le_rfl⟩).choose_spec.1.continuousAt
  rw [sharpConstant, div_le_iff₀ (allowance_pos (by norm_num))]
  apply sub_nonpos.mp
  refine le_of_tendsto (hc.continuousWithinAt (s := Iio 97)).tendsto ?_
  filter_upwards [Ico_mem_nhdsLT (show (96 : ℝ) < 97 by norm_num)] with x hx
  obtain ⟨hl, hu⟩ := hx
  have he := h x (by linarith) (by linarith)
  rw [count_eq_96 hl hu, abs_sub_comm] at he
  exact sub_nonpos.mpr ((le_abs_self _).trans he)

/-- The optimal constant for the unconditional interval in (7.1). -/
theorem best (c : ℝ) : (∀ x : ℝ, 59 < x → x ≤ 5000 →
    |riemannPrimeCounting x - li x| ≤ c * (√x * log x / (8 * π))) ↔
    (li 97 - riemannPrimeCounting 96) / (√97 * log 97 / (8 * π)) ≤ c := by
  refine ⟨sharpConstant_le, fun hc x hx hu ↦ ?_⟩
  exact (sharpConstant_strict x hx.le hu).le.trans
    (mul_le_mul_of_nonneg_right hc (allowance_pos (by linarith)).le)

/-- Including 59 does not change the least multiplier. -/
theorem best_closed (c : ℝ) : (∀ x : ℝ, 59 ≤ x → x ≤ 5000 →
    |riemannPrimeCounting x - li x| ≤ c * (√x * log x / (8 * π))) ↔ sharpConstant ≤ c := by
  refine ⟨fun h ↦ (best c).mp fun x hx ↦ h x hx.le, fun hc x hx hu ↦ ?_⟩
  exact (sharpConstant_strict x hx hu).le.trans
    (mul_le_mul_of_nonneg_right hc (allowance_pos (by linarith)).le)

/-- The least multiplier of the (7.1) allowance is the left limit of the error ratio
at 97. It works strictly everywhere, and including 59 does not change it. -/
lemma optimal_multiplier :
    let C := (li 97 - riemannPrimeCounting 96) / (√97 * log 97 / (8 * π))
    (1.078 < C ∧ C < 1.089) ∧
    (∀ x : ℝ, 59 ≤ x → x ≤ 5000 →
      |riemannPrimeCounting x - li x| < C * (√x * log x / (8 * π))) ∧
    (∀ c : ℝ, (∀ x : ℝ, 59 < x → x ≤ 5000 →
      |riemannPrimeCounting x - li x| ≤ c * (√x * log x / (8 * π))) ↔ C ≤ c) ∧
    (∀ c : ℝ, (∀ x : ℝ, 59 ≤ x → x ≤ 5000 →
      |riemannPrimeCounting x - li x| ≤ c * (√x * log x / (8 * π))) ↔ C ≤ c) :=
  ⟨sharpConstant_enclosure, sharpConstant_strict, best, best_closed⟩

end Buthe2016Repair.v1
