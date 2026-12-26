module

public import LeanLab.HelfgottMajor.Residue123

/-!
The finite critical line premise gives the disk required by Landau's lemma.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor

/-- LEAF. Class EASY. P0014 pages 35 and 36, Lemma 4.2 and display 4.17.
The finite critical line premise excludes zeros on the open Landau disk. -/
theorem residue_open_disk_nonvanishing_of_critical_line {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q ≠ 1)
    (hzeros : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ 5 / 8 → s.re = 1 / 2) :
    ∀ z ∈ Metric.ball (9 / 8 : ℂ) (5 / 8), DirichletCharacter.LFunction χ z ≠ 0 := by
  intro z hz hzero
  rw [Metric.mem_ball, Complex.dist_eq] at hz
  have hre := (Complex.abs_re_le_norm (z - 9 / 8)).trans_lt hz
  have him := (Complex.abs_im_le_norm (z - 9 / 8)).trans_lt hz
  have ere : (z - 9 / 8 : ℂ).re = z.re - 9 / 8 := by simp
  have eim : (z - 9 / 8 : ℂ).im = z.im := by simp
  rw [ere] at hre
  rw [eim] at him
  have hr : (1 : ℝ) / 2 < z.re := by linarith only [(abs_lt.mp hre).1]
  by_cases hz1 : 1 ≤ z.re
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ
      (Or.inl (Residue123.ne_one_of_isPrimitive χ hχ hq)) hz1 hzero
  · have hs := hzeros z hzero (by linarith only [hr]) (lt_of_not_ge hz1) him.le
    linarith only [hr, hs]

end LeanLab.HelfgottMajor
