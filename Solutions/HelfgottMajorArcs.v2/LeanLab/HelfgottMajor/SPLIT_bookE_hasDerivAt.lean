module

public import LeanLab.HelfgottMajor.S16EnvProof

/-!
The derivative of the saddle exponent used in the tail comparison.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor
open Real Filter Set
open scoped Topology

/-- LEAF. Class MEDIUM. Helfgott Part IV pages 380 and 438,
display 15.2 and the proof of Lemma 16.14. The derivative of the saddle
exponent is the reciprocal of four times the square of upsilon times
one plus upsilon. -/
theorem bookE_hasDerivAt {r : ℝ} (hr : 0 < r) :
    HasDerivAt BookE.E (1 / (4 * BookE.ups r ^ 2 * (BookE.ups r + 1))) r := by
  let u := BookE.ups r
  let s := √(u ^ 2 - 1)
  let w := √(1 + r ^ 2)
  have hu1 : 1 < u := S16EnvProof.ups_gt_one hr
  have hu0 : 0 < u := by linarith
  have hu2 : u ^ 2 = (1 + w) / 2 := by
    dsimp [u, w, BookE.ups]
    exact sq_sqrt (by positivity)
  have hw2 : w ^ 2 = 1 + r ^ 2 := sq_sqrt (by positivity)
  have huw : w = 2 * u ^ 2 - 1 := by linarith only [hu2]
  have hs : 0 < u ^ 2 - 1 := by nlinarith only [hu1, sq_nonneg (u - 1)]
  have hs0 : 0 < s := sqrt_pos.mpr hs
  have hs2 : s ^ 2 = u ^ 2 - 1 := sq_sqrt hs.le
  have hr2 : r ^ 2 = 4 * u ^ 2 * (u ^ 2 - 1) := by
    calc
      _ = w ^ 2 - 1 := by linarith only [hw2]
      _ = _ := by rw [huw]; ring
  have hrs : 2 * u * s = r := (sq_eq_sq₀ (by positivity) hr.le).mp (by
    calc
      (2 * u * s) ^ 2 = 4 * u ^ 2 * s ^ 2 := by ring
      _ = r ^ 2 := by rw [hs2, hr2])
  have hdiff : DifferentiableAt ℝ BookE.ups r := by
    unfold BookE.ups
    have h : DifferentiableAt ℝ (fun x : ℝ => 1 + x ^ 2) r := by fun_prop
    exact (((h.sqrt (by positivity)).const_add 1).div_const 2).sqrt (by positivity)
  let d := deriv BookE.ups r
  have hu : HasDerivAt BookE.ups d r := hdiff.hasDerivAt
  have hS : HasDerivAt (fun x => √(BookE.ups x ^ 2 - 1)) ((2 * u * d) / (2 * s)) r := by
    simpa [u, s] using ((hu.pow 2).sub_const 1).sqrt hs.ne'
  have hAng : HasDerivAt (fun x => arctan √(BookE.ups x ^ 2 - 1) / 2) (d / r) r := by
    have h := ((hasDerivAt_arctan s).comp r hS).div_const 2
    have heq : 1 / (1 + s ^ 2) * (2 * u * d / (2 * s)) / 2 = d / r := by
      rw [show 1 + s ^ 2 = u ^ 2 by linarith only [hs2], ← hrs]
      field_simp
    rw [heq] at h
    exact h
  have hMain := hAng.sub ((hu.sub_const 1).div (hasDerivAt_id' r) hr.ne')
  have hd : d / r - (d * r - (u - 1) * 1) / r ^ 2 =
      1 / (4 * u ^ 2 * (u + 1)) := by
    calc
      _ = (u - 1) / r ^ 2 := by field_simp; ring
      _ = _ := by
        rw [hr2, show u ^ 2 - 1 = (u - 1) * (u + 1) by ring]
        field_simp [show u ≠ 1 by linarith]
        exact div_self (sub_ne_zero.mpr (show u ≠ 1 by linarith))
  have hEq : (fun x => arctan √(BookE.ups x ^ 2 - 1) / 2 - (BookE.ups x - 1) / x)
      =ᶠ[𝓝 r] BookE.E := by
    filter_upwards [eventually_gt_nhds hr] with x hx
    unfold BookE.E
    rw [BookE.arccos_inv (S16EnvProof.ups_gt_one hx).le]
  rw [hd] at hMain
  exact hMain.congr_of_eventuallyEq hEq.symm

end LeanLab.HelfgottMajor
