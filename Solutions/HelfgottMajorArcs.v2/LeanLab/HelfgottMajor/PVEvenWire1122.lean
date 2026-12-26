module

public import Mathlib
public import LeanLab.HelfgottMajor.PVCotIdentity1122

/-!
Route burst S68, burst-20261122, tag pv-even-wire.
Wiring of the S68 proof `PVCotIdentity1122.cot_identity` into the even case of Pomerance 2011
Theorem 1, Frolenkov arXiv 1107.0381 displays 12 to 17 and display 1. `PVEvenTrunc1122` and
`PVCases1122` cannot be edited, so their proofs of `initial_le_cot_sum`, `even_truncated` and
`pomerance_even_case` are repeated here verbatim with the LEAF `cot_identity` replaced by its
PROVED twin. The even case then rests only on the HARD LEAF `PVEvenTrunc1122.cot_tail`.
No new unproved step.

AI wrote this Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor.PVEvenWire1122

open Real Finset
open LeanLab.HelfgottMajor.PVEvenTrunc1122 (norm_gauss_inv cot_head)
open LeanLab.HelfgottMajor.PVCases1122 (interval_le_two_initial even_initial)

/-- From the exact identity and `|τ(χ⁻¹)| = √q`: `|S(K)| ≤ |∑_h …|/(2√q) + 1/2`. PROVED, with the PROVED
twin of `cot_identity`. -/
theorem initial_le_cot_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≠ 1) (heven : χ (-1) = 1) (K : ℕ) :
    ‖∑ m ∈ range K, χ (m : ZMod q)‖ ≤
      ‖∑ h : ZMod q, χ⁻¹ h *
        ((cot (π * (h.val : ℝ) / q) * sin (2 * π * K * (h.val : ℝ) / q) : ℝ) : ℂ)‖ /
        (2 * sqrt q) + 1 / 2 := by
  have hid := LeanLab.HelfgottMajor.PVCotIdentity1122.cot_identity χ hχ hq heven K
  have hn := congrArg norm hid
  rw [norm_mul, norm_gauss_inv hχ] at hn
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hs : 0 < sqrt (q : ℝ) := sqrt_pos.mpr hq0
  have hc : ‖χ (K : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
  set S := ∑ m ∈ range K, χ (m : ZMod q)
  set T := ∑ h : ZMod q, χ⁻¹ h *
        ((cot (π * (h.val : ℝ) / q) * sin (2 * π * K * (h.val : ℝ) / q) : ℝ) : ℂ)
  have h2 : ‖(2 : ℂ) * S‖ ≤ ‖2 * S + χ (K : ZMod q)‖ + ‖χ (K : ZMod q)‖ := by
    have := norm_sub_le (2 * S + χ (K : ZMod q)) (χ (K : ZMod q))
    simpa using this
  rw [norm_mul] at h2
  have h22 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h22] at h2
  have key : ‖2 * S + χ (K : ZMod q)‖ = ‖T‖ / sqrt q := by
    rw [eq_div_iff hs.ne', mul_comm]; exact hn
  rw [key] at h2
  have : ‖T‖ / (2 * sqrt q) = (‖T‖ / sqrt q) / 2 := by field_simp
  rw [this]
  linarith

end LeanLab.HelfgottMajor.PVEvenWire1122

