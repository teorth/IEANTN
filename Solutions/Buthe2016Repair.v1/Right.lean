/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import IEANTN.Nodes.Buthe2016.v1.Conclusions
import Mathlib.NumberTheory.LSeries.ZetaZeros

namespace Buthe2016Repair.v1

open IEANTN Real Filter Topology

/-- A verification through `T` extends a little further, even if there is a zero at
height `T` on the critical line. Adapted from Terence Tao's `isCompact_strip_band` and
`exists_ordinate_free_height` in `Solutions/ZetaZeroes.v1/Zeros.lean`. Here we enclose
only the relevant zeros in a closed ball and take a height below their first ordinate
above `T`, since a single zero-free horizontal line would not suffice. -/
private theorem extend_height {T : ℝ} (hT : RiemannHypothesisUpTo T) (hpos : 0 < T) :
    ∃ U : ℝ, T < U ∧ RiemannHypothesisUpTo U := by
  let S := zetaZeroesIn (Set.Ioo (1 / 2) 1) (Set.Ioc T (T + 1))
  have hfin : S.Finite := by
    refine (isCompact_closedBall (0 : ℂ) (T + 2)).inter_riemannZetaZeros_finite.subset ?_
    rintro z ⟨⟨hre, hre'⟩, ⟨him, him'⟩, hz⟩
    refine ⟨?_, hz⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    rw [abs_of_pos (by linarith : 0 < z.re), abs_of_pos (hpos.trans him)]
    linarith
  -- Include the upper endpoint so there is a least height even if the band is empty.
  obtain ⟨m, hm, hmin⟩ := ((hfin.image Complex.im).insert (T + 1)).isCompact.exists_isLeast
    ⟨_, Set.mem_insert _ _⟩
  have hTm : T < m := by
    rcases hm with rfl | ⟨z, hz, rfl⟩
    · exact lt_add_one T
    · exact hz.2.1.1
  obtain ⟨U, hTU, hUm⟩ := exists_between hTm
  refine ⟨U, hTU, ⟨?_⟩⟩
  rintro ⟨z, hre, ⟨h0, hU⟩, hz⟩
  rcases le_or_gt z.im T with h | h
  · exact hT.false ⟨z, hre, ⟨h0, h⟩, hz⟩
  have htop := hUm.le.trans (hmin (Set.mem_insert _ _))
  have hzS : z ∈ S := ⟨hre, ⟨h, hU.trans htop⟩, hz⟩
  exact (hU.trans_lt hUm).not_ge (hmin (Set.mem_insert_of_mem _ ⟨z, hzS, rfl⟩))

/-- Pass the strengthened estimate to every point, including the right endpoint of the
verified range. The height can be increased slightly before approaching `x` from above. -/
theorem right_limit
    (h : ∀ T : ℝ, RiemannHypothesisUpTo T → ∀ y : ℝ, 5000 ≤ y →
      (∀ n : ℕ, y ≠ (n : ℝ)) → Buthe2016.v1.withinRange T y →
      |y - Chebyshev.psi y| ≤ √y * log y * (log y - 3) / (8 * π))
    (T : ℝ) (hT : RiemannHypothesisUpTo T) (x : ℝ) (hx : 5000 ≤ x)
    (hr : Buthe2016.v1.withinRange T x) :
    |x - Chebyshev.psi x| ≤ √x * log x * (log x - 3) / (8 * π) := by
  have hx0 : 0 < x := by linarith
  have hl : 0 < log x := log_pos (by linarith)
  unfold Buthe2016.v1.withinRange at hr
  obtain ⟨U, hTU, hU⟩ := extend_height hT (lt_of_lt_of_le (by positivity) hr)
  have hc : ContinuousAt (fun y : ℝ ↦ 4.92 * √(y / log y)) x := by
    fun_prop (disch := positivity)
  have he : ∀ᶠ y in 𝓝[>] x, 4.92 * √(y / log y) < U :=
    hc.continuousWithinAt.tendsto.eventually_lt_const (hr.trans_lt hTU)
  have ha : ContinuousAt (fun y : ℝ ↦ |y - Chebyshev.psi x|) x := by fun_prop
  have hb : ContinuousAt (fun y : ℝ ↦ √y * log y * (log y - 3) / (8 * π)) x := by
    fun_prop (disch := positivity)
  refine le_of_tendsto_of_tendsto (b := 𝓝[>] x) ha.continuousWithinAt.tendsto
    hb.continuousWithinAt.tendsto ?_
  filter_upwards [Ioo_mem_nhdsGT (Nat.lt_floor_add_one x), he] with y hy hyU
  -- On this open interval the floor is fixed and no natural number occurs.
  have hxy : x < y := hy.1
  have hf : ⌊y⌋₊ = ⌊x⌋₊ := (Nat.floor_eq_iff (hx0.trans hxy).le).mpr
    ⟨(Nat.floor_le hx0.le).trans hxy.le, hy.2⟩
  have hpsi : Chebyshev.psi y = Chebyshev.psi x := by
    rw [Chebyshev.psi_eq_psi_coe_floor y, Chebyshev.psi_eq_psi_coe_floor x, hf]
  rw [← hpsi]
  refine h U hU y (hx.trans hxy.le) ?_ hyU.le
  rintro n rfl
  rw [Nat.floor_natCast] at hf
  rw [hf] at hxy
  exact (Nat.floor_le hx0.le).not_gt hxy

end Buthe2016Repair.v1
