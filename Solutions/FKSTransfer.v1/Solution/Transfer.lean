/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Solution.Zeros
import Solution.Low
import Solution.Cloud
import IEANTN.Nodes.FKSInputs.v1.Conclusions

/-! Common Perron reduction for either a finite or an asymptotic near-strip estimate. -/
noncomputable section
namespace FKSTransfer.v1.Saddle
open Real Finset IEANTN FKSInputs.v1

/-- Recover the positive Perron summand from the normalized score. -/
lemma restore (L : ℝ) {z : ℂ} (hi : 0 < z.im) :
    exp ((5.5666305 * L ^ 2) * (z.re - 1)) / z.im * (zetaOrder z : ℝ) =
      exp (-2 * L) * (exp (Cloud.score L z.re (log z.im)) * (zetaOrder z : ℝ)) := by
  unfold Cloud.score
  rw [← mul_assoc, ← exp_add, show -2 * L + (2 * L + 5.5666305 * L ^ 2 * (z.re - 1) - log z.im) =
    5.5666305 * L ^ 2 * (z.re - 1) - log z.im by ring, exp_sub, exp_log hi]

/-- Undoubled contribution of the zeros to the right of 0.99. -/
def NearEstimate (L B : ℝ) : Prop :=
  ∀ S : Finset ℂ,
    (∀ z ∈ S, z ∈ zeros Set.univ (exp (4 * L)) ∧ 1 < z.im ∧ z.re < 1 ∧
      z.re ≤ 1 - 1 / (5.5666305 * log z.im)) →
    (∀ z ∈ S, 0.99 < z.re) →
    (∑ z ∈ S, exp ((5.5666305 * L ^ 2) * (z.re - 1)) / z.im * (zetaOrder z : ℝ)) ≤
      exp (-2 * L) * (B * L ^ 3)

/-- Only the near estimate needs density. The low strip and truncation cost at
most `3 / L ^ 3` in the coefficient after pairing conjugates. -/
theorem transfer_of_near (hp : perron) (hm : MT.v1.zero_free_region_sharpened)
    (hs : ZetaZeroes.v1.zeroes_off_axis_in_strip) (h0 : LowZeroes.v1.no_zeroes_below_first_ordinate)
    (hn : ZeroCountOpen.v1.rvm_error_bound_open) {x L B A : ℝ} (hx : exp 200000 ≤ x)
    (hscale : L = √(log x / 5.5666305)) (hL : 180 ≤ L) (hnear : NearEstimate L B)
    (hbudget : 2 * B + 3 / L ^ 3 ≤ A) : Eψ x ≤ admissibleBound A (3 / 2) 2 5.5666305 x := by
  have hx' := (exp_pos _).trans_le hx
  have hlog := (le_log_iff_exp_le hx').mpr hx
  have hdiv : 0 ≤ log x / 5.5666305 := div_nonneg (by linarith) (by norm_num)
  have he : log x = 5.5666305 * L ^ 2 := by rw [hscale, sq_sqrt hdiv]; ring
  let T := exp (4 * L)
  obtain ⟨hl, hu, herr⟩ := truncation hL
  rw [← he, exp_log hx'] at hu
  have h := hp x T hx (by rw [he]; exact hl) hu
  let hf := finite hs Set.univ T
  rw [sum_eq hf, he] at h
  let S := hf.toFinset
  have mem (z) (hz : z ∈ S) := hf.mem_toFinset.mp hz
  have free (z) (hz : z ∈ S) := zfr h0 hm (mem z hz)
  have a := low (S := S.filter fun z ↦ z.re ≤ 0.99) hL (fun z hz ↦ by
    obtain ⟨hz', hre⟩ := mem_filter.mp hz
    exact ⟨(free z hz').1.le, order_nonneg (mem z hz').2.1.1, hre⟩)
    (count hs (fun z hz ↦ mem z (mem_filter.mp hz).1)) hn
  have b := hnear (S.filter fun z ↦ ¬ z.re ≤ 0.99) (fun z hz ↦ by
    have hz' := (mem_filter.mp hz).1
    exact ⟨mem z hz', free z hz'⟩) (fun z hz ↦ lt_of_not_ge (mem_filter.mp hz).2)
  have hv : (log x / 5.5666305) ^ ((3 : ℝ) / 2) = L ^ 3 := by
    rw [hscale, sqrt_eq_rpow, ← Real.rpow_mul_natCast hdiv]; norm_num
  have hl₀ : 0 < L := by linarith
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)] at hbudget
  have hb := mul_le_mul_of_nonneg_right hbudget (exp_pos (-2 * L)).le
  unfold admissibleBound
  rw [hv, ← sqrt_eq_rpow, ← hscale]
  apply h.trans
  rw [← Finset.sum_filter_add_sum_filter_not S (fun z : ℂ ↦ z.re ≤ 0.99)]
  dsimp only [T]
  linarith only [a, b, herr, hb]

end FKSTransfer.v1.Saddle
